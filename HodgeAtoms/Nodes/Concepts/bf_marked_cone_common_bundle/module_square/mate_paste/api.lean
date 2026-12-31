module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.single_pasting.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_exists
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))]

open HomologicalComplex
/-- The mate of the flat conormal identification gives both the
ordinary counit equation on sections and its derived consequence. -/
theorem markedMatePasting
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    [(modulePullback R R' h).IsEquivalence] [(modulePullback S S' g).IsEquivalence]
    (n : ℤ) (N : SheafOfModules.{u+1} (ringCatSheaf S)) (N' : SheafOfModules.{u+1} (ringCatSheaf S'))
    (t : (modulePullback S S' g).obj N ≅ N') :
    let M := (moduleDirectImage f).obj N
    let M' := (moduleDirectImage f').obj N'
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app N
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N'
    let u := (modulePullbackDirectImageCounit R S f).app N
    let v := (modulePullbackDirectImageCounit R' S' f').app N'
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{u+1} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let θ := ringedToposDerivedPullbackSquareIso f f' h g e
    let F := modulePullback R S f
    let G := modulePullback S S' g
    let H := modulePullback R R' h
    let I := modulePullback R' S' f'
    let L := ringedToposTotalLeftPullback R S f
    let V := ringedToposTotalLeftPullback S S' g
    let U := ringedToposTotalLeftPullback R R' h
    let W := ringedToposTotalLeftPullback R' S' f'
    let sF := derivedSingleCochainComparison F L (ringedToposPullbackCochainComparison R S f) n
    let sG := derivedSingleCochainComparison G V (ringedToposPullbackCochainComparison S S' g) n
    let sH := derivedSingleCochainComparison H U (ringedToposPullbackCochainComparison R R' h) n
    let sI := derivedSingleCochainComparison I W (ringedToposPullbackCochainComparison R' S' f') n
    let A := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf R)) n
    let B := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf S)) n
    let A' := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf R')) n
    let B' := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf S')) n
    ∃ r : H.obj M ≅ M',
      σ.inv.app M ≫ I.map r.hom ≫ ε' = G.map ε ≫ t.hom ∧
    ∀ {X : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))}
      {X' : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))}
      (x : X ⟶ A.obj M) (x' : X' ⟶ A'.obj M') (p : U.obj X ⟶ X'),
      U.map x ≫ sH M ≫ A'.map r.hom = p ≫ x' →
      V.map (L.map x ≫ sF M ≫ B.map u) ≫ sG N ≫ B'.map t.hom =
        (θ.inv.app X ≫ W.map p) ≫ W.map x' ≫ sI M' ≫ B'.map v := by
  intro M M' ε ε' u v σ θ F G H I L V U W sF sG sH sI A B A' B'
  obtain ⟨r,hr⟩ := markedMateExists f f' h g e N N' t
  have hc : σ.inv.app M ≫ I.map r.hom ≫ ε' = G.map ε ≫ t.hom := by
    simp only [σ, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc]
    simp only [Category.assoc] at hr
    exact hr
  refine ⟨r,hc,fun x x' p hx => ?_⟩
  apply markedSinglePasting f f' h g e n M x x' p r.hom t.hom u v hx
  change σ.hom.app M ≫ G.map ε ≫ t.hom = I.map r.hom ≫ ε'
  rw [← hc, σ.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
