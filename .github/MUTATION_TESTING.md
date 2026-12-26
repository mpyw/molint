# Mutation testing

Two tools put bugs into the code and see whether a test notices.

| | [mutpatch](https://github.com/mpyw/mutpatch) | [gomutants](https://github.com/gomutants/gomutants) |
| --- | --- | --- |
| Bugs | Written by hand, one patch each in `mutants/` | Made by the tool, such as `<` for `<=` |
| Says | The checks still catch the bugs that matter | Where a test may be missing |
| In a pull request | Every bug. **One that is not caught fails** | The changed lines. Survivors are notes on the diff |
| All code | On each push | Each week, or when somebody starts the workflow |

## A bug that gomutants shows

1. Read the change. If nothing can see it, leave it.
2. If a test should notice, add that test.
3. If the rule behind it matters, write the bug as a patch in `mutants/` too. A later change of the tests alone cannot lose it then.

A patch stays even if gomutants makes the same change. In a pull request gomutants looks at changed lines only, so it does not see that a test got weaker.

## Run gomutants

```sh
go run github.com/gomutants/gomutants@v0.8.0 --integration --changed-since origin/main ./...
```

It runs no test behind a build tag. A survivor may still be caught by one of those.
