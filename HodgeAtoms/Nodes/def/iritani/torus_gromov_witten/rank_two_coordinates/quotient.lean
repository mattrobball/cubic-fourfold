module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.def.iritani.torus_borel_cohomology.pullback.api
import Mathlib.Topology.Homeomorph.Lemmas

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A continuous surjection from `TorusVectors ι s × A` to a Hausdorff space `Z` that is invariant
under the diagonal `(ℂˣ)^ι`-action and whose fibers are exactly the orbits induces a homeomorphism
from `Z` to the finite torus Borel approximation `torusBorelApproximation ι A s`. -/
theorem exists_torusBorelHomeo_of_quotient (ι : Type) (s : ℕ)
    {A : Type} {Z : Type*} [TopologicalSpace A]
    [MulAction (ι → ℂˣ) A] [ContinuousSMul (ι → ℂˣ) A]
    [TopologicalSpace Z] [T2Space Z]
    [CompactSpace (torusBorelApproximation ι A s)]
    (f_raw : TorusVectors ι s × A → Z)
    (h_cont : Continuous f_raw)
    (h_wd : ∀ (t : ι → ℂˣ) (u : TorusVectors ι s) (a : A),
      f_raw (t • u, t • a) = f_raw (u, a))
    (h_inj : ∀ (u₁ : TorusVectors ι s) (a₁ : A)
      (u₂ : TorusVectors ι s) (a₂ : A),
      f_raw (u₁, a₁) = f_raw (u₂, a₂) →
        ∃ t : ι → ℂˣ, t • u₂ = u₁ ∧ t • a₂ = a₁)
    (h_surj : ∀ z : Z, ∃ p, f_raw p = z) :
    ∃ e : Z ≃ₜ torusBorelApproximation ι A s,
      ∀ (u : TorusVectors ι s) (a : A),
        e (f_raw (u, a)) = TauCeti.BalancedProduct.mk (ι → ℂˣ) u a := by
  have _ : ContinuousSMul (ι → ℂˣ) (TorusVectors ι s) :=
    torusBorelContinuousSMul_torusVectors ι s
  let f : torusBorelApproximation ι A s → Z :=
    Quotient.lift f_raw (fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h => by
      obtain ⟨t, ht1, ht2⟩ :=
        (TauCeti.BalancedProduct.mk_eq_mk_iff).mp (Quotient.sound h)
      rw [← ht1, ← ht2]
      exact h_wd t u₂ a₂)
  have hf_cont : Continuous f :=
    (isOpenQuotientMap_balancedProductMk (G := ι → ℂˣ)
      (E := TorusVectors ι s) (A := A)).isQuotientMap.continuous_iff.mpr
      h_cont
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ hx => ?_, fun z => ?_⟩
    · exact Quotient.inductionOn₂ x₁ x₂
        (fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ hx =>
          (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr
            (h_inj u₁ a₁ u₂ a₂ hx)) hx
    · obtain ⟨⟨u, a⟩, hza⟩ := h_surj z
      exact ⟨TauCeti.BalancedProduct.mk (ι → ℂˣ) u a, hza⟩
  let e : Z ≃ₜ torusBorelApproximation ι A s :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
      hf_cont).symm
  refine ⟨e, fun u a => ?_⟩
  apply e.symm.injective
  rw [e.symm_apply_apply]
  rfl

end HodgeAtoms
