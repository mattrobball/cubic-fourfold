module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Extend a slice comparison to the explicit absolute map with the
prescribed gluing formula for every arrow out of a slice object. -/
theorem postcompComparisonCell {S : Scheme.{0}}
    {F B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {j : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (hj : IsSliceInclusion.{1, 0, 0, 1} B j)
    {r p₀ : F ⟶ B} (e : r ≅ p₀) (p : sliceExtension F ⟶ sliceExtension B)
    (ip : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ j) :
    ∃ ψ : p ≅ sliceExtensionMap r, ∀ (W : Scheme.{0}) (k : W ⟶ S),
      let t := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      let R := ((sliceExtensionMap r).app ⟨op W⟩).toFunctor
      let I := (i.app t).toFunctor
      let J := (j.app t).toFunctor
      ∀ x : F.obj t, ∃ h : R.obj (I.obj x) = J.obj ((r.app t).toFunctor.obj x),
        ∀ {b : B.obj t} (m : (p₀.app t).toFunctor.obj x ⟶ b),
          (ip.hom.as.app t).toNatTrans.app x ≫ J.map m =
            (ψ.hom.as.app ⟨op W⟩).toNatTrans.app (I.obj x) ≫ eqToHom h ≫
              J.map ((e.hom.as.app t).toNatTrans.app x ≫ m) := by
  let d := sliceExtensionMap_comp_inclusion hi hj r
  let η := ip ≪≫ whiskerRightIso e.symm j ≪≫ (eqToIso d).symm
  refine ⟨strongTransIsoOfSliceRestriction hi η, ?_⟩
  intro W k t R I J x
  let A := (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)
  have app (a b : F ⟶ A) (h : a = b) :
      ((eqToIso h).inv.as.app t).toNatTrans.app x =
        eqToHom (congrArg (fun v : F ⟶ A => (v.app t).toFunctor.obj x) h.symm) := by
    subst b
    rfl
  let h := congrArg (fun v : F ⟶ A => (v.app t).toFunctor.obj x) d
  refine ⟨h, ?_⟩
  intro b m
  have hv : ((strongTransIsoOfSliceRestriction hi η).hom.as.app ⟨op W⟩).toNatTrans.app (I.obj x) =
      (ip.hom.as.app t).toNatTrans.app x ≫ J.map ((e.inv.as.app t).toNatTrans.app x) ≫
        eqToHom h.symm := by
    refine (strongTransIsoOfSliceRestriction_hom_app hi η W k x).trans ?_
    change _ ≫ _ ≫ ((eqToIso d).inv.as.app t).toNatTrans.app x = _
    rw [app _ _ d]
    rfl
  have he : (e.inv.as.app t).toNatTrans.app x ≫ (e.hom.as.app t).toNatTrans.app x =
      𝟙 ((p₀.app t).toFunctor.obj x) :=
    congrArg (fun v => (v.as.app t).toNatTrans.app x) e.inv_hom_id
  rw [hv, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← J.map_comp, ← Category.assoc, he]
  erw [Category.id_comp]

end HodgeAtoms.Stack
