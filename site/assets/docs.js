const contents = document.querySelector(".toc details");
const compact = matchMedia("(max-width: 52rem)");
function layout() {
  contents.open = !compact.matches;
}
layout();
compact.addEventListener("change", layout);
contents.addEventListener("click", (event) => {
  if (compact.matches && event.target.closest("a")) contents.open = false;
});

for (const heading of document.querySelectorAll(".reference :is(h2,h3,h4,h5,h6)[id]")) {
  const link = document.createElement("a");
  link.className = "permalink";
  link.href = `#${heading.id}`;
  link.setAttribute("aria-label", `Link to ${heading.textContent}`);
  link.textContent = "§";
  heading.append(link);
}
