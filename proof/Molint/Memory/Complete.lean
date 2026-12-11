import Molint.Memory.CompleteSearch
import Molint.Memory.CompleteChain

/-!
# The memory rule is complete

`Prog.reports_complete`: on a program that passes `Prog.wf`, a run that returns a nil pointer that
the rule reports, with the bad constant as the second result, is reported. With
`Prog.reports_sound`, the rule reports exactly when some run returns the pair
(`Prog.reports_iff`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- **Completeness.** A run that returns the pair is reported. -/
theorem Prog.reports_complete {prog : Prog} (hwf : prog.wf = true) {path : List Visit}
    (h : prog.Returns path) : prog.reports = true := by
  obtain ⟨hv, hh, hr, hg⟩ := h
  have hf := prog.wf_facts hwf
  have hinv : Inv prog (here path)
      { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS := by
    rw [hh]
    exact ⟨hf.retLt, hf.retU.1, hf.retS, hf.retCoh, hf.retU.2, fun h => by simp at h⟩
  have hu := hinv.inUniv
  exact pairGo_complete hf hu.1 hu.2 (reaches_of_run hf path _ _ hv hinv hr hg)

/-- **Exactly.** On a program that passes `Prog.wf`, the rule reports when some run returns the
pair, and only then. -/
theorem Prog.reports_iff {prog : Prog} (hwf : prog.wf = true) :
    prog.reports = true ↔ ∃ path, prog.Returns path :=
  ⟨fun h => Prog.reports_sound hwf h, fun ⟨_, h⟩ => Prog.reports_complete hwf h⟩

end Molint.Memory
