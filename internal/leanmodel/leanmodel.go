//go:build leanmodel

// Package leanmodel runs the Lean model of the analyzer, proof/Main.lean,
// for the differential tests that hold the Go code to it.
//
// The tests that use it build with the leanmodel tag, and need
// MOLINT_LEAN_MODEL set to the built molintmodel binary. Under the tag a
// missing binary fails the test: a differential test that skips proves
// nothing.
package leanmodel

import (
	"bufio"
	_ "embed"
	"encoding/json"
	"os"
	"os/exec"
	"strings"
	"testing"
)

// RuntimeSource is rt/rt.go, the runtime that the oracle's generated programs
// run on. The tests copy it into a module of their own.
//
//go:embed rt/rt.go
var RuntimeSource string

// Ask sends each request to the Lean model and returns its answers, in
// order. A request is a JSON object with "fn" naming the model's function.
func Ask(t *testing.T, requests []map[string]any) []json.RawMessage {
	t.Helper()
	bin := os.Getenv("MOLINT_LEAN_MODEL")
	if bin == "" {
		t.Fatal("MOLINT_LEAN_MODEL is not set: build the model with `lake build` in proof/ and set it to proof/.lake/build/bin/molintmodel")
	}
	var in strings.Builder
	for _, r := range requests {
		line, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		in.Write(line)
		in.WriteByte('\n')
	}
	cmd := exec.Command(bin)
	cmd.Stdin = strings.NewReader(in.String())
	cmd.Stderr = os.Stderr
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("the Lean model failed: %v", err)
	}
	var answers []json.RawMessage
	sc := bufio.NewScanner(strings.NewReader(string(out)))
	sc.Buffer(nil, 1<<24)
	for sc.Scan() {
		line := json.RawMessage(append([]byte(nil), sc.Bytes()...))
		var failed struct {
			Error *string `json:"error"`
		}
		if json.Unmarshal(line, &failed) == nil && failed.Error != nil {
			t.Fatalf("the Lean model refused a request: %s", *failed.Error)
		}
		answers = append(answers, line)
	}
	if len(answers) != len(requests) {
		t.Fatalf("the Lean model answered %d of %d requests", len(answers), len(requests))
	}

	return answers
}
