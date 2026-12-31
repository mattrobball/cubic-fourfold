module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_equivalence_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

/-- Associativity of composing a sliced pseudofunctor with the universe lift. -/
theorem abs_comp_comp_catULift_eq (S : Scheme.{0}) (P : SchPseudofunctor.{0}) :
    ((Over.forget S).op.toPseudofunctor).comp (P.comp catULift.{1}) =
      (((Over.forget S).op.toPseudofunctor).comp P).comp catULift.{1} := by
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

/-- Raw data from two absolute universal target lifts, with the comparison of the second
projections already constructed. -/
theorem universal_lift_rho_core
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F F' : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F') :
    ∃ (eAbs₁ eAbs₂ : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1}),
      (∀ T : Scheme.{0}, (eAbs₁.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      (∀ T : Scheme.{0}, (eAbs₂.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q) ≅
        eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)) := by
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  letI := degreeStableMapProperty_isClosed Y n β
  let C₀ := (universalPrestableCurve.{0} n).over S
  let U₀ := (tautologicalCurve Y n β).1
  let pLarge := degreeForgetfulMorphism Y n β
  let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
  obtain ⟨hC₁, iM₁, iC₁, iU₁, eAbs₁, _, hiM₁, hiC₁, hiU₁, heAbs₁, hπ₁, hp₁, ht₁⟩ := hF
  obtain ⟨hC₂, iM₂, iC₂, iU₂, eAbs₂, _, hiM₂, hiC₂, hiU₂, heAbs₂, hπ₂, hp₂, ht₂⟩ := hF'
  have hComp (P : SchPseudofunctor.{0}) :
      abs.comp (P.comp catULift.{1}) = (abs.comp P).comp catULift.{1} :=
    abs_comp_comp_catULift_eq S P
  let e_iC₀ : iC₁ ≅ iC₂ := isoOfIsSliceInclusion hiC₁ hiC₂
  have hcast₁ : HEq (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₁ hC₁) iC₁ :=
    eqRec_heq (φ := fun P => C₀ ⟶ abs.comp P) hC₁ iC₁
  have hcast₂ : HEq (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₂ hC₂) iC₂ :=
    eqRec_heq (φ := fun P => C₀ ⟶ abs.comp P) hC₂ iC₂
  have e_iC' : Nonempty
      (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₁ hC₁ ≅
        Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₂ hC₂) :=
    isoOfHEq_public (P₁ := sliceExtension C₀) (P₂ := C.toSchPseudofunctor) hC₁
      hcast₁ hcast₂ e_iC₀
  obtain ⟨e_iC'⟩ := e_iC'
  let iC₁' : C₀ ⟶ abs.comp C.toSchPseudofunctor :=
    Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₁ hC₁
  let iC₂' : C₀ ⟶ abs.comp C.toSchPseudofunctor :=
    Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC₂ hC₂
  let rightp₁ : U₀ ⟶ (abs.comp C.toSchPseudofunctor).comp catULift.{1} :=
    p₀' ≫ liftStrongTrans.{1} iC₁'
  let rightp₂ : U₀ ⟶ (abs.comp C.toSchPseudofunctor).comp catULift.{1} :=
    p₀' ≫ liftStrongTrans.{1} iC₂'
  have e_rightp : rightp₁ ≅ rightp₂ :=
    Bicategory.whiskerLeftIso p₀' (liftStrongTransIso e_iC')
  let X₁ : U₀ ⟶ abs.comp (C.toSchPseudofunctor.comp catULift.{1}) :=
    iU₁ ≫ abs.whiskerLeft (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))
  let X₂ : U₀ ⟶ abs.comp (C.toSchPseudofunctor.comp catULift.{1}) :=
    iU₂ ≫ abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))
  have hX : Nonempty (X₁ ≅ X₂) :=
    cancelEqRec_public (hComp C.toSchPseudofunctor) hp₁ hp₂ e_rightp
  obtain ⟨hX⟩ := hX
  let eIU : iU₁ ≅ iU₂ := isoOfIsSliceInclusion hiU₁ hiU₂
  let hSame : iU₁ ≫ abs.whiskerLeft
        (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)) ≅
      iU₁ ≫ abs.whiskerLeft
        (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)) :=
    hX ≪≫ (Bicategory.whiskerRightIso eIU
      (abs.whiskerLeft
        (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)))).symm
  have hρ : Nonempty
      ((eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)) ≅
        (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))) :=
    ⟨strongTransIsoOfSliceRestriction hiU₁ hSame⟩
  exact ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, hρ⟩


/-- Two absolute universal target lifts on one comparison square give a fibrewise
self-equivalence of the two-fibre product compatible with the second projection. -/
theorem universal_lift_self_equivalence_snd
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F F' : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F') :
    ∃ theta : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p q),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (theta.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := C.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.snd p q))
        (TauCeti.Stack.twoFiberProduct.snd p q)) := by
  obtain ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, hρ⟩ :=
    universal_lift_rho_core Y n β p q h F F' hF hF'
  have heAbs₁' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₁.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₁ T
  have heAbs₂' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₂.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₂ T
  obtain ⟨theta, hEq, _hcomp, hcancel⟩ :=
    lift_equivalence_descent eAbs₁ eAbs₂ heAbs₁' heAbs₂'
  exact ⟨theta, hEq, hcancel (TauCeti.Stack.twoFiberProduct.snd p q)
      (TauCeti.Stack.twoFiberProduct.snd p q) hρ⟩

/-- Two absolute universal target lifts on one comparison square give a fibrewise
self-equivalence of the two-fibre product compatible with both projections and with the two
target maps. -/
@[blueprint "HodgeAtoms.Stack.universal_lift_self_equivalence_rho"]
theorem universal_lift_self_equivalence_rho
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F F' : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hF' : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F') :
    ∃ theta : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p q),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (theta.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.fst p q))
        (TauCeti.Stack.twoFiberProduct.fst p q)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := C.toSchPseudofunctor))
        (theta.vcomp (TauCeti.Stack.twoFiberProduct.snd p q))
        (TauCeti.Stack.twoFiberProduct.snd p q)) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack p q).toSchPseudofunctor)
          (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (theta.vcomp F') F) := by
  obtain ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, hproj, hρ, htarget⟩ :=
    universal_lift_rho_all_iso Y n β p q h F F' hF hF'
  have he₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₁.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₁ T
  have he₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (eAbs₂.app T).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    cases T with
    | op T => exact heAbs₂ T
  obtain ⟨theta, hEq, _hcomp, hcancel⟩ :=
    lift_equivalence_descent eAbs₁ eAbs₂ he₁ he₂
  refine ⟨theta, hEq, ?_, ?_, ?_⟩
  · exact hcancel (TauCeti.Stack.twoFiberProduct.fst p q)
      (TauCeti.Stack.twoFiberProduct.fst p q) hproj
  · exact hcancel (TauCeti.Stack.twoFiberProduct.snd p q)
      (TauCeti.Stack.twoFiberProduct.snd p q) hρ
  · exact hcancel F F' htarget

end HodgeAtoms.Stack
