module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

theorem seidelChartPath {M U D V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hD : IsDeligneMumford D) (hV : IsDeligneMumford V)
    (π : St U ⟶ St M) {r : St D ⟶ St U} {l : St V ⟶ St D}
    {f : St V ⟶ St U} (α : f ≅ l ≫ r) (K : DerivedCategory (DifferentialStackModules M)) :
    let p := Bicategory.whiskerRightIso α π ≪≫ Bicategory.associator l r π
    let a := dmEtaleDerivedTwoMorphism hU hV α ≪≫ dmDerivedPullbackCompIso r l hU hD hV
    (dmEtaleDerivedTwoMorphism hM hV p).hom.app K ≫
      (dmDerivedPullbackCompIso (r ≫ π) l hM hD hV).hom.app K ≫
      (dmStackDerivedPullback l hD hV).map ((dmDerivedPullbackCompIso π r hM hU hD).hom.app K) =
    (dmDerivedPullbackCompIso π f hM hU hV).hom.app K ≫
      a.hom.app ((dmStackDerivedPullback π hM hU).obj K) := by
  intro p a
  dsimp only [p,a,Iso.trans_hom,NatTrans.comp_app]
  rw [dmEtaleDerivedTwoMorphism_trans_app, Category.assoc,
    dmDerivedPullbackCompIso_assoc_app hM hU hD hV π r l K,
    ← Category.assoc, dmDerivedPullbackCompIso_whiskerRight_app hM hU hV π α K,
    Category.assoc]

theorem seidelChartPaste {M U X D V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hV : IsDeligneMumford V)
    {π : St U ⟶ St M} {g : St X ⟶ St M}
    {r : St D ⟶ St U} {s : St D ⟶ St X} {l : St V ⟶ St D}
    {f : St V ⟶ St U} {t : St V ⟶ St X}
    (α : f ≅ l ≫ r) (β : t ≅ l ≫ s) (c : r ≫ π ≅ s ≫ g)
    (δ : f ≫ π ≅ t ≫ g)
    (hδ : δ ≪≫ (Bicategory.whiskerRightIso β g ≪≫ Bicategory.associator l s g) =
      (Bicategory.whiskerRightIso α π ≪≫ Bicategory.associator l r π) ≪≫ Bicategory.whiskerLeftIso l c)
    (K : DerivedCategory (DifferentialStackModules M)) :
    let a := dmEtaleDerivedTwoMorphism hU hV α ≪≫ dmDerivedPullbackCompIso r l hU hD hV
    let b := dmEtaleDerivedTwoMorphism hX hV β ≪≫ dmDerivedPullbackCompIso s l hX hD hV
    let bc := (dmDerivedPullbackCompIso π r hM hU hD).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hD c ≪≫ dmDerivedPullbackCompIso g s hM hX hD
    let e := (dmDerivedPullbackCompIso π f hM hU hV).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hV δ ≪≫ dmDerivedPullbackCompIso g t hM hX hV
    e.hom.app K ≫ b.hom.app ((dmStackDerivedPullback g hM hX).obj K) =
      a.hom.app ((dmStackDerivedPullback π hM hU).obj K) ≫
        (dmStackDerivedPullback l hD hV).map (bc.hom.app K) := by
  intro a b bc e
  have hc := congrArg (fun j => (dmEtaleDerivedTwoMorphism hM hV j).hom.app K) hδ
  rw [dmEtaleDerivedTwoMorphism_trans_app hM hV δ, dmEtaleDerivedTwoMorphism_trans_app hM hV _ (Bicategory.whiskerLeftIso l c)] at hc
  dsimp only [e,bc,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app]
  rw [Category.assoc, Category.assoc,
    ← seidelChartPath hM hX hD hV g β K, reassoc_of% hc,
    reassoc_of% dmDerivedPullbackCompIso_whiskerLeft_app hM hD hV l c K,
    ← Iso.inv_hom_id_app_assoc (dmDerivedPullbackCompIso π f hM hU hV) K (a.hom.app _ ≫ _),
    ← Category.assoc ((dmDerivedPullbackCompIso π f hM hU hV).hom.app K),
    ← seidelChartPath hM hU hD hV π α K]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]

theorem seidelChartCanonical {M U X V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    {π : St U ⟶ St M} {g : St X ⟶ St M} {f : St V ⟶ St U} {t : St V ⟶ St X}
    (sq : IsTwoCartesian f t π g) :
    let D := twoFibreProductStack π g
    let hD := dmStackFibreProduct_isDeligneMumford π g hU hM hX
    let r : St D ⟶ St U := TauCeti.Stack.twoFiberProduct.fst π g
    let s : St D ⟶ St X := TauCeti.Stack.twoFiberProduct.snd π g
    let L := dmStackDerivedPullback π hM hU
    let G := dmStackDerivedPullback g hM hX
    let R := dmStackDerivedPullback r hU hD
    let F := dmStackDerivedPullback s hX hD
    let P := dmStackDerivedPullback f hU hV
    let T := dmStackDerivedPullback t hX hV
    let bc := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hX hD g s).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hD (twoFibreProductComm π g)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hD π r
    ∃ δ : f ≫ π ≅ t ≫ g,
      let e := (dmDerivedPullbackCompIso π f hM hU hV).symm ≪≫
        dmEtaleDerivedTwoMorphism hM hV δ ≪≫ dmDerivedPullbackCompIso g t hM hX hV
      ∀ {A : DerivedCategory (DifferentialStackModules U)} {E : DerivedCategory (DifferentialStackModules M)}
        (k : A ⟶ L.obj E) (B : DerivedCategory (DifferentialStackModules X)),
        Function.Bijective (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) →
        Function.Bijective (fun x : G.obj E ⟶ B => (P.map k ≫ e.hom.app E) ≫ T.map x) := by
  intro D hD r s L G R F P T bc
  obtain ⟨l, hl, ⟨α⟩, ⟨β⟩⟩ := seidelCurveEquivalence hM hU hX hV sq
  let H := dmStackDerivedPullback l hD hV
  let _ : H.IsEquivalence := hl
  let a : P ≅ R ⋙ H := dmEtaleDerivedTwoMorphism hU hV α.symm ≪≫ dmDerivedPullbackCompIso r l hU hD hV
  let b : T ≅ F ⋙ H := dmEtaleDerivedTwoMorphism hX hV β.symm ≪≫ dmDerivedPullbackCompIso s l hX hD hV
  let c : r ≫ π ≅ s ≫ g := twoFibreProductComm π g
  let δ := ((Bicategory.whiskerRightIso α.symm π ≪≫ Bicategory.associator l r π) ≪≫
    Bicategory.whiskerLeftIso l c) ≪≫
    (Bicategory.whiskerRightIso β.symm g ≪≫ Bicategory.associator l s g).symm
  refine ⟨δ, ?_⟩
  intro e A E k B h
  have hp := seidelChartPaste hM hU hX hD hV α.symm β.symm c δ
    (by simp [δ,r,s]) E
  have hc := @dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
  have key : e.hom.app E ≫ b.hom.app (G.obj E) =
      a.hom.app (L.obj E) ≫ H.map (bc.inv.app E) := by
    dsimp only [bc]
    rw [hc hM hX hD g s, hc hM hU hD π r]
    dsimp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
    rw [Category.assoc ((dmDerivedPullbackCompIso π r hM hU hD).inv.app E)]
    exact hp
  have he : e.hom.app E = a.hom.app (L.obj E) ≫ H.map (bc.inv.app E) ≫ b.inv.app (G.obj E) := by
    rw [← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [he]
  simpa only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Iso.symm_inv, Functor.associator_hom_app,
    Category.comp_id, Category.id_comp, Category.assoc] using
    seidelCurveTests L G R F H P T a b bc k B h
end HodgeAtoms
