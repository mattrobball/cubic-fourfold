module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.target
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- An equivalence of the apex transports a test bijection to the chart. -/
theorem seidelCurveTests
    {C D X Z V : Type*} [Category* C] [Category* D] [Category* X] [Category* Z] [Category* V]
    (L : C ⥤ D) (G : C ⥤ X) (R : D ⥤ Z) (F : X ⥤ Z)
    (H : Z ⥤ V) [H.IsEquivalence] (P : D ⥤ V) (T : X ⥤ V)
    (a : P ≅ R ⋙ H) (b : T ≅ F ⋙ H) (bc : G ⋙ F ≅ L ⋙ R) :
    let e := Functor.isoWhiskerLeft G b ≪≫ (Functor.associator G F H).symm ≪≫
      Functor.isoWhiskerRight bc H ≪≫ Functor.associator L R H ≪≫ Functor.isoWhiskerLeft L a.symm
    ∀ {A : D} {E : C} (k : A ⟶ L.obj E) (B : X),
      Function.Bijective (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) →
      Function.Bijective (fun x : G.obj E ⟶ B => (P.map k ≫ e.inv.app E) ≫ T.map x) := by
  intro e A E k B h
  let m := Iso.homCongr (a.app A).symm (b.app B).symm
  have hm : ∀ x, m x = a.hom.app A ≫ x ≫ b.inv.app B := fun x => rfl
  have hh := (Functor.FullyFaithful.ofFullyFaithful H).map_bijective (R.obj A) (F.obj B)
  suffices (fun x : G.obj E ⟶ B => (P.map k ≫ e.inv.app E) ≫ T.map x) =
      m ∘ H.map ∘ (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) by
    rw [this]
    exact m.bijective.comp (hh.comp h)
  funext x
  have ha : P.map k ≫ a.hom.app _ = a.hom.app _ ≫ H.map (R.map k) := a.hom.naturality k
  have hb : H.map (F.map x) ≫ b.inv.app _ = b.inv.app _ ≫ T.map x := b.inv.naturality x
  simp only [Function.comp_apply, hm, H.map_comp, Category.assoc, hb]
  simp [e, ← Category.assoc, ha]

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- The two projections of a curve chart are the projections of a derived pullback equivalence. -/
theorem seidelCurveEquivalence {M U X V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    {π : St U ⟶ St M} {g : St X ⟶ St M} {f : St V ⟶ St U} {t : St V ⟶ St X}
    (sq : IsTwoCartesian f t π g) :
    let D := twoFibreProductStack π g
    let hD := dmStackFibreProduct_isDeligneMumford π g hU hM hX
    let r : St D ⟶ St U := TauCeti.Stack.twoFiberProduct.fst π g
    let s : St D ⟶ St X := TauCeti.Stack.twoFiberProduct.snd π g
    ∃ (l : St V ⟶ St D) (_ : (dmStackDerivedPullback l hD hV).IsEquivalence),
      Nonempty (l ≫ r ≅ f) ∧ Nonempty (l ≫ s ≅ t) := by
  intro D hD r s
  obtain ⟨c, hc⟩ := sq.exists_lift_isEquivalence
  let l : St V ⟶ St D := TauCeti.Stack.twoFiberProduct.lift π g f t c
  letI : ∀ x, (l.app x).toFunctor.IsEquivalence := fun x => hc x.as
  refine ⟨l, ?_, ⟨twoFibreProductLift_fstIso π g f t c⟩, ⟨twoFibreProductLift_sndIso π g f t c⟩⟩
  exact dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence
    (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence l) hD hV

/-- The same change of base works for every object and every test on the curve chart. -/
theorem seidelChartTests {M U X V : StackInGroupoids.{0}}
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
    ∀ (bc : G ⋙ F ≅ L ⋙ R), ∃ e : G ⋙ T ≅ L ⋙ P,
      ∀ {A : DerivedCategory (DifferentialStackModules U)} {E : DerivedCategory (DifferentialStackModules M)}
        (k : A ⟶ L.obj E) (B : DerivedCategory (DifferentialStackModules X)),
        Function.Bijective (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) →
        Function.Bijective (fun x : G.obj E ⟶ B => (P.map k ≫ e.inv.app E) ≫ T.map x) := by
  intro D hD r s L G R F P T bc
  obtain ⟨l, hl, ⟨α⟩, ⟨β⟩⟩ := seidelCurveEquivalence hM hU hX hV sq
  let H := dmStackDerivedPullback l hD hV
  letI : H.IsEquivalence := hl
  let a : P ≅ R ⋙ H := dmEtaleDerivedTwoMorphism hU hV α.symm ≪≫ dmDerivedPullbackCompIso r l hU hD hV
  let b : T ≅ F ⋙ H := dmEtaleDerivedTwoMorphism hX hV β.symm ≪≫ dmDerivedPullbackCompIso s l hX hD hV
  exact ⟨_, seidelCurveTests L G R F H P T a b bc⟩
end HodgeAtoms
