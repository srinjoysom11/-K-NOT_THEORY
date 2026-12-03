# Product

<!-- impeccable:product-schema 1 -->

## Platform

web

## Users
Two audiences, served equally (confirmed by the owner):
- **Volunteers** who have forked the repository and installed the PanDMONium App. They come back to see
  what their fork is computing right now, how their runs went, and the credit they have earned.
- **Visitors** deciding whether to lend their GitHub Actions minutes. The live view is the proof that the
  search is real and running; the three join steps must be easy to find.

## Product Purpose
PanDMONium spreads an exhaustive computer search in knot theory (the minimal number of unit steps a
lattice polygon needs to tie a given knot) over volunteers' forks on GitHub's free runners. The page
`/compute/` shows, live, what each fork's runs are doing: which campaign (length N), which work units and
parts, at which stage, for how long, and what has been recorded in the public ledger. Success: a
volunteer can see at a glance that their fork is working and on what; a visitor understands what is being
computed and how to join in three steps.

## Positioning
The results are mathematical proof material: each part is a slice of a search whose completeness is a
Lean theorem, and each result returns signed by GitHub (artifact attestation) from an unchanged workflow
and a pinned binary. Volunteers lend CI minutes, not their own machine.

## Operating Context
- Static page on GitHub Pages (`/compute/`), no build step, plain HTML/CSS/ES modules.
- Data: the controller's `GET /status` (Cloudflare Worker, cached 15 s) and the campaign's `status.json`
  on the `vol/ledger` branch. Free plans: poll `/status` at most every 15 s and only while the tab is
  visible; animate between polls in the browser.
- Search vocabulary: campaign, length N, work unit (wu), part (R of M), stage (sent, setup, compute,
  check, saved), fork, assignment, nodes, ledger, attestation.
- Campaigns for several lengths (n = 44, 46, 48) may run at the same time.

## Capabilities and Constraints
- GitHub does not report how far a part is: any progress shown inside a part is an estimate from
  elapsed time against finished parts, and must say so.
- Fork states the page must explain: active, needs Actions enabled, needs sync, has own commits,
  paused by its owner, suspended, not yet joined.
- Badge: `<controller>/badge/<user>.svg`.
- `web/tests/e2e.cjs` (Playwright) drives the page with fixtures; ids it relies on may change with it.

## Brand Commitments
- Name: PanDMONium (DMON = Dynamic Midwalk Obligation Neutralizer, from the 5_2 paper).
- Writing: plain, simplified technical English, short sentences, no marketing (repository CLAUDE.md).
- The companion paper site lives at `research/exact/site/`.

## Evidence on Hand
- Real data only from `/status` and `status.json`; nothing deployed yet, so tests use fixtures.
- No testimonials, volunteer counts or speed claims may be invented.

## Product Principles
1. Show the machine at work, truthfully: every number comes from the ledger or the controller, and every
   estimate is labelled.
2. Cheap by construction: one request per 15 s per visible tab; the browser does the motion.
3. A volunteer finds their own fork first.
4. Joining is three steps and always one scroll away.

## Accessibility & Inclusion
Works on a phone; respects reduced motion; colour is never the only carrier of a state.
