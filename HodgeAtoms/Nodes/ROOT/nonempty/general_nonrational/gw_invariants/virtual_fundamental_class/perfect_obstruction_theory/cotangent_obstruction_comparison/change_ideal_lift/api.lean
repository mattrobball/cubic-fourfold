module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.pushout.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.lift_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_lift.comparison.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "Modules" X => DifferentialStackModules X

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private theorem schemeOverStackUnitor_eq {S : Scheme.{u}} {moduli : StackOver S}
    {T : Over S} (g : StackOver.Hom (schemeOverStack T) moduli)
    (s : StackInGroupoids.Hom (schemeStack T.left) (schemeStack T.left))
    (hs : s = Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) :
    let g₀ : StackInGroupoids.Hom (schemeStack T.left) moduli.X := g.left
    let α : Cell(schemeStack T.left, moduli.X; s.vcomp g.left, g.left) :=
      eqToIso (congrArg (fun k => k.vcomp g.left) hs) ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g.left
    let β : Cell(schemeStack T.left, moduli.X; s.vcomp g₀, g₀) :=
      eqToIso (congrArg (fun k => k.vcomp g₀) hs) ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₀
    α.hom = β.hom := by
  subst s
  rfl

private theorem stableMapChangeIdealLiftCompat_iff
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁')
    :
    (∃ c', stableMapChangeIdealLiftCompat y p q b F hM hU TY models witnesses
      t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b c') ↔
  let hb₀ : Cell(schemeStack T₁', schemeStack S;
      ((schemeStackMap a').vcomp t₂.h').vcomp b, schemeStackMap b₁') :=
    Pseudofunctor.StrongTrans.associator (schemeStackMap a') t₂.h' b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a') t₂.hb' ≪≫
      algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map a') (AlgSpace.ofScheme.map t₂.b') ≪≫
      eqToIso (congrArg algebraicSpaceStackMap
        ((Functor.map_comp AlgSpace.ofScheme a' t₂.b').symm.trans
          (congrArg AlgSpace.ofScheme.map ha'b)))
  let γ₀ : Cell(schemeStack t₂.T.left, B;
      t₂.g.left.vcomp p, (schemeStackMap i₁).vcomp ((schemeStackMap a').vcomp t₂.h')) :=
    t₂.γ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (eqToIso (congrArg schemeStackMap ha'.symm) ≪≫
          eqToIso (congrArg algebraicSpaceStackMap (Functor.map_comp AlgSpace.ofScheme i₁ a')) ≪≫
          (algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map i₁)
            (AlgSpace.ofScheme.map a')).symm)
        t₂.h' ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i₁) (schemeStackMap a') t₂.h'

  let t₁ : SquareZeroLiftingTest p b :=
    { t₂ with
        T' := T₁'
        affineT' := ‹IsAffine T₁'›
        i := i₁
        hi := hi₁
        b' := b₁'
        hbT := hb₁
        h' := (schemeStackMap a').vcomp t₂.h'
        hb' := hb₀
        γ := γ₀ }
  ∃ c' : (witnesses t₁).X' ⟶ (witnesses t₂).X',
  let w₂ := witnesses t₂
  let w₁ := witnesses t₁
  let ha : 𝟙 t₂.T.left ≫ t₂.i = i₁ ≫ a' := (Category.id_comp t₂.i).trans ha'.symm
  let ρ₀ := squareZeroLiftClassesPullback ha p t₂.g.left t₂.h' t₂.γ
  let gu := (schemeStackMap (𝟙 t₂.T.left)).vcomp t₂.g.left
  let γu := squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ
  let ptId : (gu.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))) ≅
      (t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))) :=
    (t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun u : t₂.T.left ⟶ t₂.T.left => ULift.up (Discrete.mk u))
        (Category.comp_id (𝟙 t₂.T.left))))
  ∃ sq' : IsPullback c' w₁.π' w₂.π' (AlgSpace.ofScheme.map a'),
    w₁.j ≫ c' = w₂.j ∧
    isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack t₁.T').toSchPseudofunctor) (G := B.toSchPseudofunctor)) t₁.h')
      w₁.π' w₂.π' w₁.r' w₂.r' w₁.eπ' w₂.eπ' c' sq'.w ∧
    ∃ eDiag :
      (⟨(gu.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))),
        (t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))),
        squareZeroFibreComparison i₁ p gu t₁.h' γu⟩ :
        CategoricalPullback (p.app ⟨op t₂.T.left⟩).toFunctor
          (B.toSchPseudofunctor.map i₁.op.toLoc).toFunctor) ≅
      ⟨(t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))),
        (t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))),
        squareZeroFibreComparison i₁ p t₂.g.left t₁.h' t₁.γ⟩,
    eDiag.hom.fst = ptId.hom ∧ eDiag.hom.snd = 𝟙 _ ∧
    ∀ ℓ : isomorphismClasses.obj (squareZeroLiftCategory t₂.i p
        ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
        ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
        (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ)),
      let ρℓ := liftClassesChangeDiagram
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i₁ p)) eDiag (ρ₀ ℓ)
      (w₁.evaluate ρℓ).val = c' ≫ (w₂.evaluate ℓ).val := by
  exact Iff.rfl

/-- Under the gamma and evaluation laws, pushout of the ideal preserves
the lift bijection via the canonical change of lifting diagram. -/
theorem exists_pushoutLiftCompat
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁')
    (hGamma : ∀ t : SquareZeroLiftingTest p b,
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ
        (witnesses t).j (models t.T t.g).π (witnesses t).π' (witnesses t).sq
        (models t.T t.g).r (witnesses t).r' (models t.T t.g).eπ
        (witnesses t).eπ' (witnesses t).eC)
    (hEval : ∀ t : SquareZeroLiftingTest p b,
      stableMapEvaluateFormula y p q b F hM hU TY t (models t.T t.g) (witnesses t)) :
    ∃ c', stableMapChangeIdealLiftCompat y p q b F hM hU TY models witnesses
      t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b c' := by
  apply (stableMapChangeIdealLiftCompat_iff y p q b F hM hU TY models witnesses t₂
    i₁ hi₁ b₁' hb₁ a' ha' ha'b).mpr
  intro hb₀ γ₀ t₁
  refine pushoutLiftCompat_of_curve y p q b F hM hU TY models witnesses t₂ i₁ hi₁ b₁' hb₁
    a' ha' hb₀ γ₀ hEval hGamma
    ?_
  have h := squareZeroLiftingCellPullback_pushout t₂.i i₁ a' ha' p t₂.g.left t₂.h' t₂.γ
  refine Eq.trans ?_ (Eq.trans h ?_)
  · exact congrArg₂ (fun f g => f ≫ g)
      (congrArg (fun k => Bicategory.whiskerRight (B := SchPseudofunctor.{u}) k p)
        (schemeOverStackUnitor_eq t₂.g (schemeStackMap (𝟙 t₂.T.left)) schemeStackMap_id_eq)) rfl
  · rfl

end HodgeAtoms.Stack
