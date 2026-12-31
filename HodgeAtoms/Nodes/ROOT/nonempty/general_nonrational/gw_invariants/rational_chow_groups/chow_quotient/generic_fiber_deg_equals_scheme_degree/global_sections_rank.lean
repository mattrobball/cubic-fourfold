module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.finite_of_finite_sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Rank multiplication also holds for a possibly non-quasi-compact locally quasi-finite
scheme over a field. The finite case uses TauCeti's rank multiplication; in the infinite
case schematic dominance embeds the global sections of the base in those of the source. -/
@[blueprint "finite_flat_global_sections_rank_locally_quasi_finite"]
theorem finiteFlat_globalSections_rank
    {K : Type u} [Field K] {X Y : Scheme.{u}} [IsReduced Y]
    (f : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of K))
    (p : X ⟶ Spec (CommRingCat.of K)) (hcomp : f ≫ g = p)
    [IsFinite f] [Flat f] [IsDominant f] [LocallyQuasiFinite g]
    {n : ℕ} (hf : ∀ y, f.finrank y = n) :
    (let : Algebra K Γ(X, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop).hom.toAlgebra;
      Module.finrank K Γ(X, ⊤)) =
    n * (let : Algebra K Γ(Y, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom.toAlgebra;
      Module.finrank K Γ(Y, ⊤)) := by
  let : Algebra K Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop).hom.toAlgebra
  let : Algebra K Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom.toAlgebra
  by_cases hfinite : Module.Finite K Γ(Y, ⊤)
  · let := hfinite
    let : IsFinite g := isFinite_of_locallyQuasiFinite_of_finite_sections g rfl
    let : IsFinite p := hcomp ▸ (inferInstance : IsFinite (f ≫ g))
    let z : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
    rw [← p.finrank_eq_finrank_of_field rfl z,
      ← g.finrank_eq_finrank_of_field rfl z, ← hcomp]
    exact f.finrank_comp g hf z
  · have : IsSchemeTheoreticallyDominant f := .of_isDominant f
    let φ : Γ(Y, ⊤) →ₐ[K] Γ(X, ⊤) :=
      { f.appTop.hom with
        commutes' := by
          intro a
          change (f.appTop.hom.comp
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom) a = _
          rw [← CommRingCat.hom_comp, Category.assoc, ← Scheme.Hom.comp_appTop, hcomp]
          rfl }
    have hinj : Function.Injective φ := by
      exact f.app_injective ⊤
    have hsource : ¬ Module.Finite K Γ(X, ⊤) := by
      intro h
      let := h
      exact hfinite (Module.Finite.of_injective φ.toLinearMap hinj)
    rw [Module.finrank_of_not_finite hsource, Module.finrank_of_not_finite hfinite, mul_zero]

end HodgeAtoms
