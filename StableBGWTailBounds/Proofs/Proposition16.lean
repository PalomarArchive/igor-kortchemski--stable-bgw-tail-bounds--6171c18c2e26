/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.Proposition16Aux

/-!
# Proof of Proposition 16

Finite forest codings are identified with stopped random walks by their code-word atoms.
-/

public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Proposition 16 (`prop:RW`): for each of the three orders, the coding path of a forest of `j`
trees has the law of the stopped walk `(W_0, …, W_{ζ_j})`, where `ζ_j` is almost surely finite, and
the total progeny has the law of `ζ_j`. -/
theorem proposition16_proof (hc : IsCritical μ) (h1 : μ 1 ≠ 1) {j : ℕ} (hj : 1 ≤ j) :
    (∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) ∧
      (∀ o : VertexOrder,
        (forestLaw μ j).map (forestCodingPath o) = (stepsLaw μ).map (stoppedPath j)) ∧
      (forestLaw μ j).map (fun F => (forestSize F : ℕ∞)) = (stepsLaw μ).map (hittingTime j) := by
  let _ : IsProbabilityMeasure (bgwLaw μ) :=
    proposition16_isProbabilityMeasure_bgwLaw_ofCritical μ hc h1
  have hfin := proposition16_ae_hittingTime_ne_top μ hj
  exact ⟨hfin, fun o => proposition16_forestPathLaw μ o hj hfin,
    proposition16_forestSizeLaw μ hj hfin⟩

end StableBGWTailBounds
