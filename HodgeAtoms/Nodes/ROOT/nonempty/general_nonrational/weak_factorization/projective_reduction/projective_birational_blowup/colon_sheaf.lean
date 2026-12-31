module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.colon_ideal
public import Hironaka.Scheme.Modules.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Hironaka.Scheme.Modules.Sections

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The ideals of two linear maps that agree up to a constant are compatible with the restriction to
an affine open subset that is a localization. -/
theorem map_colonIdeal_restrict {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
    [E.IsQuasicoherent] (U W : X.affineOpens) [Nonempty U.1] [Nonempty W.1] (h : W.1 ≤ U.1)
    (hE : Module.Finite Γ(X, U) Γ(E, U)) (f : Γ(X, U))
    (hf : letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra; IsLocalization.Away f Γ(X, W))
    (l : Γ(E, U) →ₗ[Γ(X, U)] X.functionField) (l' : Γ(E, W) →ₗ[Γ(X, W)] X.functionField)
    {c : X.functionField} (hc : c ≠ 0) (hl : ∀ m, l' (E.restrictionMap h m) = c * l m) :
    (colonIdeal l).map (X.presheaf.map (homOfLE h).op).hom = colonIdeal l' := by
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsScalarTower Γ(X, U) Γ(X, W) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => (X.presheaf.germ_res_apply (homOfLE h) _ _ r).symm
  rw [← colonIdeal_congr (l' := c • l) hc fun m => rfl]
  exact map_colonIdeal f (c • l) l' (E.restrictionMap h)
    (Scheme.Modules.span_range_restrictionMap_eq_top E W.2 U.2 h) hl

/-- Linear maps from the sections of `E` over the affine open subsets to the function field that
agree under restriction up to nonzero constants define an ideal sheaf. -/
theorem exists_colonIdealSheaf {X : Scheme.{u}} [IsIntegral X] (E : X.Modules) [E.IsQuasicoherent]
    (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E, U))
    (l : ∀ (U : X.affineOpens) [Nonempty U.1], Γ(E, U) →ₗ[Γ(X, U)] X.functionField)
    (hl : ∀ (U V : X.affineOpens) [Nonempty U.1] [Nonempty V.1] (h : U.1 ≤ V.1),
      ∃ c : X.functionField, c ≠ 0 ∧ ∀ m, l U (E.restrictionMap h m) = c * l V m) :
    ∃ I : X.IdealSheafData, ∀ (U : X.affineOpens) [Nonempty U.1], I.ideal U = colonIdeal (l U) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : ∀ U : X.affineOpens, Ideal Γ(X, U),
      ∀ (U : X.affineOpens) [Nonempty U.1], J U = colonIdeal (l U) :=
    ⟨fun U => if h : Nonempty U.1 then colonIdeal (l U) else ⊤, fun U hU => dite_eq_left hU⟩
  refine ⟨{ ideal := J, map_ideal_basicOpen := fun U f => ?_ }, hJ⟩
  by_cases h : Nonempty (X.basicOpen f)
  · have hU : Nonempty U.1 := h.map fun x => ⟨x.1, X.basicOpen_le f x.2⟩
    have hW : Nonempty (X.affineBasicOpen f).1 := h
    obtain ⟨c, hc, hcl⟩ := hl (X.affineBasicOpen f) U (X.basicOpen_le f)
    rw [hJ U, hJ (X.affineBasicOpen f)]
    exact map_colonIdeal_restrict E U (X.affineBasicOpen f) (X.basicOpen_le f) (hE U) f
      (U.2.isLocalization_basicOpen f) (l U) (l (X.affineBasicOpen f)) hc hcl
  · have hb : X.basicOpen f = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩)
    have : Subsingleton Γ(X, X.basicOpen f) := by rw [hb]; infer_instance
    refine Ideal.ext fun x => ?_
    rw [this.elim x 0]
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩

end HodgeAtoms
