module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.twoterm_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square
public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack.CotangentLocal

universe w
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- Comparison with termwise pullback of a two-term complex respects a square of
ringed topoi and a map of arrows on its other side. -/
theorem ringedSquare_double_transition
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (n : ℤ) {a : Arrow (SheafOfModules.{w} (ringCatSheaf R))}
    {b : Arrow (SheafOfModules.{w} (ringCatSheaf R'))}
    (c : (modulePullback R R' h).mapArrow.obj a ⟶ b)
    (z : (modulePullback S S' g).mapArrow.obj ((modulePullback R S f).mapArrow.obj a) ⟶
      (modulePullback R' S' f').mapArrow.obj b)
    (hl : ((modulePullbackCompIso f g).inv.app a.left ≫ (modulePullbackTwoIso e).hom.app a.left ≫
        (modulePullbackCompIso h f').hom.app a.left) ≫ (modulePullback R' S' f').map c.left = z.left)
    (hr : ((modulePullbackCompIso f g).inv.app a.right ≫ (modulePullbackTwoIso e).hom.app a.right ≫
        (modulePullbackCompIso h f').hom.app a.right) ≫ (modulePullback R' S' f').map c.right = z.right) :
    let X := (cochainDoubleFunctor _ n).obj a
    let Y := (cochainDoubleFunctor _ n).obj b
    let a' := (modulePullback R S f).mapArrow.obj a
    let r := (cochainDoubleFunctorMapComplexIso (modulePullback R S f) n).symm.app a
    let m := (cochainDoubleFunctorMapComplexIso (modulePullback R R' h) n).inv.app a ≫
      (cochainDoubleFunctor _ n).map c
    let l := (cochainDoubleFunctorMapComplexIso (modulePullback S S' g) n).inv.app a' ≫
      (cochainDoubleFunctor _ n).map z
    let j := (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).inv.app b
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj X) ≫
      (ringedToposTotalLeftPullback S S' g).map
        ((ringedToposPullbackCochainComparison R S f).app X ≫ DerivedCategory.Q.map r.hom) ≫
      ((ringedToposPullbackCochainComparison S S' g).app ((cochainDoubleFunctor _ n).obj a') ≫
        DerivedCategory.Q.map l) =
    (ringedToposTotalLeftPullback R' S' f').map
      ((ringedToposPullbackCochainComparison R R' h).app X ≫ DerivedCategory.Q.map m) ≫
      ((ringedToposPullbackCochainComparison R' S' f').app Y ≫ DerivedCategory.Q.map j) := by
  intro X Y a' r m l j
  let σ := (modulePullbackCompIso h f').symm ≪≫
    (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
      modulePullbackCompIso f g
  let G := (modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)
  let V := (modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)
  have hs := cochainDouble_square (s := modulePullback R S f) (v' := modulePullback S S' g)
    (v := modulePullback R R' h) (G := modulePullback R' S' f') σ.inv n (𝟙 a') c z (𝟙 _)
    (by rw [Arrow.id_left, CategoryTheory.Functor.map_id, Category.id_comp, Arrow.id_left, Category.comp_id]
        simpa only [σ, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using hl)
    (by rw [Arrow.id_right, CategoryTheory.Functor.map_id, Category.id_comp, Arrow.id_right, Category.comp_id]
        simpa only [σ, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using hr)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hs
  have key : (mapCochainSquare σ.hom).app X ≫ (mapCochainSquare σ.inv).app X = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rw [HomologicalComplex.comp_f, mapCochainSquare_app_f, mapCochainSquare_app_f,
      HomologicalComplex.id_f]
    exact σ.hom_inv_id_app _
  have hw : ((mapCochainSquare σ.hom).app X ≫ G.map r.hom) ≫ l = V.map m ≫ j := by
    have ha : G.map r.inv ≫ (mapCochainSquare σ.inv).app X ≫ V.map m =
        l ≫ (cochainDoubleFunctorMapComplexIso (modulePullback R' S' f') n).hom.app b := hs
    erw [← Category.comp_id l, ← Iso.hom_inv_id_app (cochainDoubleFunctorMapComplexIso
      (modulePullback R' S' f') n) b, ← Category.assoc l, ← ha]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% key, j]
  have he := ringedToposDerivedPullbackSquareIso_cochain_iso f f' h g e X _ r
  dsimp only at he
  have hn := (ringedToposPullbackCochainComparison R' S' f').naturality m
  simp only [CategoryTheory.Functor.comp_map] at hn
  erw [← Category.assoc, ← Category.assoc, ← he, Category.assoc, Category.assoc,
    ← DerivedCategory.Q.map_comp, hw, DerivedCategory.Q.map_comp (V.map m) j,
    (ringedToposTotalLeftPullback R' S' f').map_comp _ (DerivedCategory.Q.map m)]
  rw [Category.assoc]
  erw [
    reassoc_of% hn]

end HodgeAtoms.Stack.CotangentLocal
