# Contributing

StatClaim needs statistical methods, Lean proofs, language/editor improvements,
and clear examples. Small documentation fixes are welcome. For a new method,
open an issue describing the model, null, assumptions and intended guarantee
before building it. See [adding modules](docs/adding-modules.md).

The easiest way in is a [cited method](docs/cited-methods.md#adding-a-cited-method):
a test whose guarantee is published but not yet proved in Lean. It is one data
entry in `src/statclaim/methods/`, needs no knowledge of the compiler or Lean,
and gets its constructor, contract checks, editor support and reports for free.
A new kind of endpoint is one more entry. Changing an entry needs a new version.

Priority areas also include [sample-size/power planning and Bayesian adaptive
designs](docs/study-planning.md). Help define planning support alongside new
methods, with explicit assumptions and a clear distinction between proof,
numerical bounds and simulation results.

## Develop

Use Codespaces from the README, or install uv, elan and Node.js 22+:

```sh
make setup
npm --prefix extensions/vscode ci --ignore-scripts
make check
make editor-check
make catalogue-check repository-check
```

`make python-check` is the fast loop. `make check` also checks Lean and real
certificate replay. Editor integration tests open VS Code; Linux needs Xvfb.
Optional hooks run the same lint before each commit: `uvx pre-commit install`.
See [development](docs/development.md) for details.

## Submit

1. Branch from `main`; keep changes focused.
2. Add meaningful tests, including rejected or unsupported inputs for new methods.
   A new test meets the [checklist](docs/cited-methods.md#when-a-new-test-is-complete).
3. Update the catalog, examples and relevant short docs. For new mathematical
   results or substantial capabilities, update the [research index](docs/research.md).
   After changing a lesson,
   run `python scripts/tutorial.py sync`; `make tutorial-check` reruns the lessons
   and checks the outputs the page shows.
4. Open a PR explaining the problem, behavior and checks run.

Never commit secrets, generated certificates, environments, agent instructions
or memory notes. Use explicit file paths when staging. Commit messages must not
include co-author or contributor trailers. Contributions use the MIT license.

Proof changes need review of the statement and assumptions as well as passing
Lean. Maintainers merge after required CI and review; authors should disclose
which checks they could not run. Be respectful; see [community rules](CODE_OF_CONDUCT.md).
