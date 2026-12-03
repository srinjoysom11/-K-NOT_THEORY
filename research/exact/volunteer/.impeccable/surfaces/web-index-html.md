---
version: 1
slug: "web-index-html"
primary_target: "web/index.html"
related_targets: []
---

# Surface: /compute/ (web/index.html)

Mode: operate. Audience: volunteers watching their fork, and visitors deciding to join (equal weight).
Task: see which forks are computing, on what (campaign, work units, parts), at which stage, for how long; find your own fork; join in three steps.
Constraints: static page; /status every 15 s only while visible; status.json every 3 min; all motion client side; estimates labelled.

## Direction contract
THESIS: The search is a stage race and the page is its live timing. It refuses the category dashboard of KPI tiles and a card per run; runs are riders on one shared course and rows in a timing sheet.
OWN-WORLD: Asphalt band (#1b1f22) for the race situation, road-marking yellow (#f4c400) as the committed course colour, warm light grey ground (#eeece6) for the timing sheets, fork colours as team colours. Barlow (highway-sign grotesque) for text, Barlow Condensed with tabular figures for every clock and number. Thin rules, dense rows, no cards.
STORY: The visitor sees at once how many forks are on course and where each is; reads the timing sheet for what each run is tackling; finds their own fork by typing a name; sees the classification; joins in three steps.
FIRST VIEWPORT: Top bar (wordmark, live status, links Your fork / Join / Paper). Under it the asphalt race-situation strip: one horizontal course with five gates (Sent, Setup, Compute, Check, Saved), each live run a rider disc in its team colour placed by stage and estimated progress, with four timing numbers under it. Below, the live timing sheet starts; the Your fork panel sits to its right. Primary action: the username field, then Join.
FORM: Live timing graphics of a cycling stage race (candidate 7 of 7 on my list); seed:97ffd7d5944ef75a. Signature move: the race-situation course strip; riders glide to new positions on each poll (exponential ease-out); a finished time check flashes yellow once.
FINISH: unreviewed and undocumented is unfinished; this build ends with the finish review, the verdict, DESIGN.md, and every shipping raster carrying its provenance
