module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.def.chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.equivariant

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open TauCeti.SplitTorus

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "U" => Grp.X (groupScheme ℂ (ULift (Fin 1)))
local notation "V" => Grp.X (groupScheme ℂ (ULift (Fin 2)))

set_option backward.isDefEq.respectTransparency false in
/-- The rank two split torus is a product over the ground field. -/
theorem torusPairPullback :
    ∃ p q : (V).left ⟶ (U).left, p ≫ (U).hom = (V).hom ∧ IsPullback p q (U).hom (U).hom := by
  classical
  let a (i : Fin 2) : (ULift.{0} (Fin 1) → ℤ) →ₗ[ℤ] (ULift.{0} (Fin 2) → ℤ) :=
    (LinearMap.single (R := ℤ) (φ := fun _ : ULift.{0} (Fin 2) => ℤ) ⟨i⟩).comp
      (LinearMap.proj ⟨0⟩)
  let b (i : Fin 2) : (ULift.{0} (Fin 2) → ℤ) →ₗ[ℤ] (ULift.{0} (Fin 1) → ℤ) :=
    { toFun := fun x _ => x ⟨i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p (i : Fin 2) := (ofLinearMap ℂ (a i)).hom.hom
  let j (i : Fin 2) := (ofLinearMap ℂ (b i)).hom.hom
  let e₁ := schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 1))
  let e₂ := schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 2))
  have hp (x : (S).asOver (S) ⟶ V) (i : Fin 2) :
      e₁ (x ≫ p i) ⟨0⟩ = e₂ x ⟨i⟩ := by
    dsimp only [e₁, p, e₂]
    rw [schemePointsMulEquiv_ofLinearMap, Finsupp.linearEquivFunOnFinite_single]
    have h : a i (Pi.single ⟨0⟩ 1) = Pi.single ⟨i⟩ 1 := by simp [a]
    rw [h, Finsupp.linearEquivFunOnFinite_symm_single, Finsupp.prod_single_index (by simp)]
    simp
  have hj (x : (S).asOver (S) ⟶ U) (i k : Fin 2) :
      e₂ (x ≫ j i) ⟨k⟩ = if i = k then e₁ x ⟨0⟩ else 1 := by
    dsimp only [e₁, j, e₂]
    rw [schemePointsMulEquiv_ofLinearMap, Finsupp.linearEquivFunOnFinite_single,
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_unique]
    by_cases h : i = k
    · subst k
      simp [b]
      rfl
    · simp [b,h]
  let f := lift (p 0) (p 1)
  let g : U ⊗ U ⟶ V := (fst U U ≫ j 0) * (snd U U ≫ j 1)
  have hg (x : (S).asOver (S) ⟶ U ⊗ U) (k : Fin 2) :
      e₂ (x ≫ g) ⟨k⟩ = if k = 0 then e₁ (x ≫ fst U U) ⟨0⟩ else e₁ (x ≫ snd U U) ⟨0⟩ := by
    dsimp only [g]
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, map_mul, Pi.mul_apply, hj, hj]
    fin_cases k <;> simp
  have : Smooth (U).hom := splitTorus_smooth 1
  have : Smooth (V).hom := splitTorus_smooth 2
  have : IsAffineHom (U).hom := splitTorus_isAffineHom 1
  have : IsAffineHom (V).hom := splitTorus_isAffineHom 2
  have : Smooth (U ⊗ U).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : AlgebraicGeometry.IsReduced (U ⊗ U).left := (U ⊗ U).hom.isReduced_of_smooth
  have : AlgebraicGeometry.IsReduced (V).left := (V).hom.isReduced_of_smooth
  have hfg : f ≫ g = 𝟙 _ := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro x
    apply (cancel_epi ClosedPointAction.baseIso.hom).mp
    rw [← Category.assoc, ← Category.assoc]
    apply e₂.injective
    funext ⟨k⟩
    rw [← Category.assoc, hg, Category.comp_id]
    fin_cases k <;> simp [f] <;> rw [← Category.assoc, hp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp only [f, Category.assoc, lift_fst, lift_snd, Category.id_comp]
    all_goals
      apply Stacks.Varieties.overHom_ext_of_points
      intro x
      apply (cancel_epi ClosedPointAction.baseIso.hom).mp
      rw [← Category.assoc, ← Category.assoc]
      apply e₁.injective
      funext z
      rw [Subsingleton.elim z (⟨0⟩ : ULift.{0} (Fin 1)), ← Category.assoc, hp, hg]
      simp
  refine ⟨(p 0).left,(p 1).left,(p 0).w,IsPullback.of_iso_pullback ⟨by rw [Over.w,Over.w]⟩
    ((Over.forget S).mapIso (show V ≅ U ⊗ U from ⟨f,g,hfg,hgf⟩)) ?_ ?_⟩
  · exact congrArg Over.Hom.left (lift_fst (p 0) (p 1))
  · exact congrArg Over.Hom.left (lift_snd (p 0) (p 1))

end HodgeAtoms.Stack
