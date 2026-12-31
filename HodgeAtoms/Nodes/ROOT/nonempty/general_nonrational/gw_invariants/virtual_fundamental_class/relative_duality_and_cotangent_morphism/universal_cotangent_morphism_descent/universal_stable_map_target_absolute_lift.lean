module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- Lifting the scheme stack of `Y` to the large categories and restricting it to schemes over `ℂ`
gives the codomain of the universal target morphism. -/
theorem comp_catULift_eq_universalTargetCodomain (Y : SmoothProjectiveComplexVariety) :
    (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        ((schemeStack Y.scheme).toSchPseudofunctor.comp catULift.{1}) =
      universalTargetCodomain Y := by
  have hComp (P : SchPseudofunctor.{0}) :
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (P.comp catULift.{1}) =
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P).comp catULift.{1} := by
    dsimp only [Pseudofunctor.comp]
    congr 1
    · funext a
      ext
      simp
      rfl
    · funext a b c f g
      ext
      simp
      rfl
  exact hComp (schemeStack Y.scheme).toSchPseudofunctor

/-- The slice restriction and uniqueness of the absolute target lift, along the
given inclusion and absolute comparison of the tautological curve. -/
def IsUniversalStableMapTargetAbsoluteLift.onComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)) : Prop :=
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let U₀ := (tautologicalCurve Y n β).1
  let U := twoFibreProductStack p q
  let target := (schemeStack Y.scheme).toSchPseudofunctor
  have hTarget : abs.comp (target.comp catULift.{1}) = universalTargetCodomain Y :=
    comp_catULift_eq_universalTargetCodomain Y
  let leftF := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F)
  let restrictedF : U₀ ⟶ universalTargetCodomain Y :=
    cast (congrArg (fun P => U₀ ⟶ P) hTarget) leftF
  Nonempty (restrictedF ≅ universalTargetMorphism Y n β) ∧
    ∀ (F' : StackInGroupoids.Hom U (schemeStack Y.scheme)),
      let leftF' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F')
      (∀ T, Nonempty (leftF'.app T ≅ (universalTargetMorphism Y n β).app T)) →
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor)) F F')

/-- Compatibility of an absolute target lift with the slice universal curve,
its two projections, and its target map. -/
@[blueprint "universal_stable_map_target_absolute_lift"]
def IsUniversalStableMapTargetAbsoluteLift
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)) : Prop :=
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  have hComp (P : SchPseudofunctor.{0}) :
      abs.comp (P.comp catULift.{1}) = (abs.comp P).comp catULift.{1} := by
    dsimp only [Pseudofunctor.comp]
    congr 1
    · funext a
      ext
      simp
      rfl
    · funext a b c f g
      ext
      simp
      rfl
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let C₀ := (universalPrestableCurve.{0} n).over S
  let U₀ := (tautologicalCurve Y n β).1
  let M := (stableMapDMRealization Y n β).X
  let U := twoFibreProductStack p q
  let pLarge := degreeForgetfulMorphism Y n β
  let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
  ∃ (hC : sliceExtension C₀ = C.toSchPseudofunctor)
    (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
    (iC : C₀ ⟶ abs.comp (sliceExtension C₀))
    (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
    (eAbs : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1}),
    let h' := Eq.rec (motive := fun P _ => P ⟶ (schemeStack S).toSchPseudofunctor)
      (sliceToBase C₀) hC
    let iC' := Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC
    let leftπ := Eq.rec (motive := fun P _ => U₀ ⟶ P)
      (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q)))
      (hComp M.toSchPseudofunctor)
    let rightπ := (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM
    let leftp := Eq.rec (motive := fun P _ => U₀ ⟶ P)
      (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)))
      (hComp C.toSchPseudofunctor)
    let rightp := p₀' ≫ liftStrongTrans.{1} iC'
    h = h' ∧
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧
    IsSliceInclusion.{1, 0, 0, 1} C₀ iC ∧
    IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
    (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
    Nonempty (leftπ ≅ rightπ) ∧
    Nonempty (leftp ≅ rightp) ∧
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F

end HodgeAtoms.Stack
