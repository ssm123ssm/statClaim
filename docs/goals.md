# Live specification goals

Studio and VS Code share a read-only goal view over the `.stat` compiler.
Every specification has an implicit **Design** compatibility goal. Each
`verify`, `calculate` and `simulate` adds a separate request.

The whole-design summary always checks the complete file. The main view follows
the declaration at the cursor and its earlier dependencies. An unrelated error
later in the file does not make this local compatibility goal fail. Later uses
are labelled **Used later**, and other requests sit in a collapsed whole-file
overview. They are not inputs available to an earlier declaration.

The turnstile `⊢` introduces a design or verification goal. Calculations use `→`;
simulation estimates use `≈`. A calculation or simulation never discharges a
proof goal. A design can satisfy its compatibility contracts while a requested
statistical bound remains unresolved or is refuted.

## What the view shows

The main view shows typed inputs and the goal. **Details** holds assumptions,
coverage, the full statement and evidence. **Context** holds fields, earlier
declarations and later uses. A request replaces the local compatibility goal
while selected. Calculations and simulations show their DSL expression.

- The selected declaration's type, public fields, known values and dependencies.
- The whole design's known compatibility, sampling and composition obligations,
  even when no explicit verification is requested.
- The requested guarantees, calculation tasks and simulation settings.
- Assumptions, cited premises, limits of Lean coverage and contract explanations.
- Matching explicit execution results, numerical output and certificate paths.

**Static OK** means no known static blocker; it is not a proof.
**Checked in Lean** concerns translated declarations under the
listed assumptions. It does not certify that those assumptions hold in the real
study or that the research question is scientifically appropriate. Each explicit
request retains its own evidence grade and status.

Inspection never invokes calculations, simulations or Lean. Use **Run checks**
in Studio or **StatClaim: Verify Current File** in VS Code to execute. A file
containing only declarations can run its implicit design goal too. Without Lean,
live inspection remains available and Studio identifies checks needing Lean.

## Studio

Goals stays below the Problems/Results/Code/Help area, so Code and Goals can be
read together. Select a block or move the code cursor to inspect its context.
Click **Pin** to follow a request or a declaration's compatibility goal while
editing its inputs. Pinned goals stay above the current cursor context.
**Unpin** restores cursor following. Click **Source**, a dependency or an
obligation to navigate. Collapse Goals with its heading; drag the divider to
resize it, or focus the divider and use the up/down arrow keys.

## VS Code

Run **StatClaim: Show Goals** to open the panel beside the source. It follows
the cursor and retains the source while the panel has focus. Use its pin buttons
or **StatClaim: Pin Current Goal** / **StatClaim: Unpin Goal**. The existing
Claims view remains a file-wide evidence overview.

After edits, old execution results appear only under **Previous run · stale**.
They cannot establish current goals. Pins follow named requests across
upstream edits; a removed or temporarily invalid pinned request is identified as
unavailable. Closing a VS Code source clears its execution state. Restarting its
language server invalidates previous evidence.

## Try it

1. Open `examples/goal_view.stat`. It contains one verification, one calculation
   and one simulation. In Studio select **Examples → goal view** and open Code.
2. Place the cursor on `analysis`: its compatibility is the main goal, while
   requests appear in the collapsed overview. Select `bound_check` and pin its
   verification goal. Change its analysis's alpha from `1/20` to `1/100`.
   The goal changes immediately; no proof runs while typing.
3. Replace `fixed(model=responders)` with `adaptive(model=responders)`.
   Design shows the sampling obligation. Restore `fixed`.
4. Run checks. Inspect the distinct verification, calculation and simulation
   results. Edit a number or comment and confirm the old evidence becomes stale.
5. In a scratch copy, remove all three operation declarations. Run again:
   whole-design validity remains checkable without an explicit request.
6. Add `let broken = missing` at the end, then select the earlier `analysis`.
   Its local compatibility stays clear; the whole-design summary shows the error.

## Implementation and checks

`goal_inspection.py` supplies versioned, source-hashed inspection and execution
data. The custom read-only LSP request is `statclaim/goals`, with
`textDocument` and an optional UTF-16 `position`. Studio includes the same goals
in `/api/compile` and also exposes `/api/goals`. Both clients use the same renderer.
Cursor movement in VS Code reuses the current document's compiled inspection.
Local goals are static views of declarations, not prefix-only execution or
certificates. Explicit runs and evidence freshness still concern the full source.

```sh
uv run --locked pytest tests/test_goals.py tests/test_lsp.py tests/test_studio.py
npm --prefix studio test
npm --prefix extensions/vscode run check
npm --prefix extensions/vscode run test:unit
npm --prefix extensions/vscode test
```

The VS Code integration test launches an isolated host and checks the rendered
webview, cursor changes, pinning, real Lean execution, edits during execution,
server restarts and a design-only run. Shared DOM tests cover stale and mismatched
evidence, source navigation, safe text rendering and the Studio interactions.
