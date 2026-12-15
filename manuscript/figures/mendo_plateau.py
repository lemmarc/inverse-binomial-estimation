"""Plot the r=2, q=a=b=1 Mendo estimator using the exact finite excess sum."""

from math import ceil, fsum, log
from pathlib import Path

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt

MEDIAN = log(2.0)
PLATEAU = 1.0 - MEDIAN


def risk(probability):
    """Evaluate the symmetric absolute relative risk at an interior p."""
    return PLATEAU + 2.0 * fsum(
        (MEDIAN - j * probability) * probability * (1.0 - probability) ** (j - 1)
        for j in range(1, ceil(MEDIAN / probability))
    )


def main():
    probabilities = sorted([MEDIAN] + [index / 1000 for index in range(1, 1000)])
    fig, ax = plt.subplots(figsize=(5.5, 3.05), layout="constrained")
    ax.axhline(MEDIAN, linestyle="--", color="#555555", linewidth=0.9)
    ax.axvline(MEDIAN, linestyle=":", color="#555555", linewidth=1.0)
    ax.plot(probabilities, [risk(p) for p in probabilities], color="#16548d", linewidth=2)
    ax.scatter([0], [MEDIAN], facecolor="white", edgecolor="#16548d", zorder=4)
    ax.scatter([MEDIAN], [PLATEAU], color="#16548d", s=13, zorder=4)
    ax.text(0.97, MEDIAN + 0.012, r"Supremum $\log 2$", ha="right", fontsize=10)
    ax.text(0.97, PLATEAU + 0.018, r"Plateau $1-\log 2$", ha="right", fontsize=10)
    ax.set(
        xlim=(-0.02, 1.02),
        ylim=(0.27, 0.75),
        xticks=[0, 0.2, 0.4, MEDIAN, 1],
        xticklabels=["0", "0.2", "0.4", r"$\log 2$", "1"],
        xlabel=r"Success probability $p$",
        ylabel=r"Normalized absolute risk",
    )
    ax.spines[["top", "right"]].set_visible(False)
    fig.savefig(
        Path(__file__).with_name("mendo-plateau.pdf"),
        metadata={
            "Title": "Risk and plateau for the symmetric r=2 rule",
            "Author": None,
            "Creator": "Lemmarc figure program",
            "CreationDate": None,
            "ModDate": None,
        },
    )
    plt.close(fig)


if __name__ == "__main__":
    main()
