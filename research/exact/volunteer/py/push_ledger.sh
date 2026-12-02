#!/usr/bin/env bash
# Commit what changed under PATH in the ledger checkout DIR and push it to BRANCH.
#
#   push_ledger.sh DIR BRANCH MESSAGE PATH [-- REGEN-COMMAND...]
#
# Several vol-collect runs can push at the same time, so a push can be refused. Then this script
# fetches the new tip of BRANCH and puts our one commit on top of it again. The ndjson files of the
# ledger only ever get new lines at the end, so they are merged by union: both sides keep their lines.
# state.json and status.json cannot be merged that way, so REGEN-COMMAND (the transition) runs again
# on the merged ledger and its output replaces them in the same commit.
#
# Exit status: 0 if the commit is on BRANCH (or there was nothing to commit); 1 if the push never
# succeeded. The caller must let the job fail then, so that nobody is told "accepted" for nothing.
set -euo pipefail
dir=$1; branch=$2; msg=$3; path=$4; shift 4
[ "${1:-}" = "--" ] && shift
tries=${PUSH_TRIES:-6}
pause() { sleep "${PUSH_PAUSE:-$(( (RANDOM % 4) + 1 ))}"; }   # a random wait, so that two collects do not collide again
cd "$dir"
# Union merge for the ndjson files, set here so that the ledger branch does not need a .gitattributes.
printf '*.ndjson merge=union\n' >> "$(git rev-parse --git-path info/attributes)"

git add -A -- "$path"
if git diff --cached --quiet; then
  echo "nothing to commit"
  exit 0
fi
git commit -q -m "$msg"

for i in $(seq 1 "$tries"); do
  if git push -q origin "HEAD:$branch"; then
    echo "pushed (attempt $i)"
    exit 0
  fi
  echo "push refused (attempt $i of $tries)"
  if [ "$i" -ge "$tries" ]; then break; fi
  git fetch -q --depth 1 origin "$branch"
  # Replay only our commit. --onto with HEAD~1 needs no merge base, so it also works in a shallow clone.
  if ! git rebase -q -X theirs --onto "origin/$branch" HEAD~1; then
    git rebase --abort || true
    pause
    continue
  fi
  if [ "$(git rev-parse HEAD)" = "$(git rev-parse "origin/$branch")" ]; then
    echo "our commit is already part of $branch"
    exit 0
  fi
  if [ "$#" -gt 0 ]; then
    "$@"
    git add -A -- "$path"
    git commit -q --amend --no-edit
  fi
  pause
done
echo "error: the ledger push did not succeed after $tries attempts" >&2
exit 1
