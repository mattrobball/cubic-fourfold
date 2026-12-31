module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The dimension of sections over a field is the rank of any vector bundle
representing the ordinary direct image to the field. -/
theorem finrank_H0_of_pushforward_fixedRank (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.Modules) {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r)
    (e : E.obj.obj ≅ (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj M) :
    Module.finrank K (Scheme.Modules.Cohomology M 0) = r := by
  classical
  let S := Spec (.of K)
  let P := (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj M
  have hbij : Function.Bijective (fun c : K => (Scheme.ΓSpecIso (.of K)).inv c) :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv
  have : Nontrivial Γ(S, ⊤) := hbij.1.nontrivial
  have : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨x⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum K)) : Nonempty S)
  obtain ⟨U, _, hx, _, ⟨b⟩⟩ := E.exists_isAffineOpen_basis_sections
    (x := x) (W := ⊤) trivial
  have hu : U = ⊤ := eq_top_iff.mpr fun y _ => (Subsingleton.elim x y) ▸ hx
  subst U
  let j : Γ(M, ⊤) ≃+ Γ(P, ⊤) := AddEquiv.refl _
  have h := lift_rank_eq_of_equiv_equiv (fun c : K => (Scheme.ΓSpecIso (.of K)).inv c)
    j hbij (fun c t => by
      rw [Scheme.Modules.base_smul_globalSections K X M c t,
        Scheme.Modules.baseRingToGlobalSections_apply]
      rfl)
  have h' := congrArg Cardinal.toNat h
  simp only [Cardinal.toNat_lift] at h'
  rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
  calc
    Module.finrank K Γ(M, ⊤) = Module.finrank Γ(S, ⊤) Γ(P, ⊤) := h'
    _ = Module.finrank Γ(S, ⊤) Γ(E.obj.obj, ⊤) :=
      ((Scheme.Modules.sectionsFunctor (X := S) ⊤).mapIso e).toLinearEquiv.finrank_eq.symm
    _ = r := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin r)

end HodgeAtoms.Stack
