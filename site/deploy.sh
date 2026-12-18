#!/bin/sh
# Publishes the site to the gh-pages branch of origin, which GitHub Pages
# serves at https://bachdavi.github.io/mica/ (Settings > Pages: deploy from
# the branch gh-pages, folder / (root)).
#
# Builds what the site needs from this checkout (`zig build site`: mica.wasm,
# the reference, the cheat sheet, the examples), then the site with the Zine that
# highlights Mica (ZINE overrides its path), and pushes it as the branch's
# only commit: old builds of mica.wasm do not pile up in the history.
set -eu

site=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$site")
zine=${ZINE:-$HOME/Projects/zine-mica/zine/zig-out/bin/zine}
remote=$(git -C "$root" remote get-url origin)
source=$(git -C "$root" rev-parse --short HEAD)
if [ -n "$(git -C "$root" status --porcelain)" ]; then source="$source with uncommitted changes"; fi

(cd "$root" && zig build site)

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$site" && "$zine" release --output "$out/public")

cd "$out/public"
git init -q -b gh-pages
git add -A
git -c user.name="$(git -C "$root" config user.name)" -c user.email="$(git -C "$root" config user.email)" \
    commit -q -m "Site from $source"
git push -f "$remote" gh-pages
echo "Pushed the site from $source to gh-pages of $remote."
