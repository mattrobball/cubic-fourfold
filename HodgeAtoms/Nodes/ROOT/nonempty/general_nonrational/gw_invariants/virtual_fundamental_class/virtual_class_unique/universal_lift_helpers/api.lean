module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_lift_self_equivalence_rho.api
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

/-- Polymorphic comparison of two strong transformations `sliceExtension U₀ ⟶ M.comp catULift`
whose slice restrictions along two `IsSliceInclusion` pairs agree via an isomorphism of the
moduli slice inclusions. -/
@[blueprint "HodgeAtoms.Stack.universal_lift_projection_iso"]
theorem universal_lift_projection_iso
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {M : SchPseudofunctor.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (π₀ : U₀ ⟶ M₀.comp catULift.{1})
    {F₁ F₂ : sliceExtension U₀ ⟶ M.comp catULift.{1}}
    {iM iM₀ : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp M}
    {iU iU₀ : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (eIM : iM ≅ iM₀)
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (hiU₀ : IsSliceInclusion.{1, 0, 1, 1} U₀ iU₀)
    (α₁ : ∀ a, (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₁).app a ≅
      (π₀ ≫ liftStrongTrans.{1} iM).app a)
    (hα₁ : ∀ {a b} (f : a ⟶ b),
      U₀.map f ◁ (α₁ b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iM).naturality f).hom =
        ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₁).naturality f).hom ≫
          (α₁ a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f)
    (α₂ : ∀ a, (iU₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₂).app a ≅
      (π₀ ≫ liftStrongTrans.{1} iM₀).app a)
    (hα₂ : ∀ {a b} (f : a ⟶ b),
      U₀.map f ◁ (α₂ b).hom ≫ ((π₀ ≫ liftStrongTrans.{1} iM₀).naturality f).hom =
        ((iU₀ ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft F₂).naturality f).hom ≫
          (α₂ a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) :
    Nonempty (F₁ ≅ F₂) := by
  let abs := (Over.forget S).op.toPseudofunctor
  let eIU : iU ≅ iU₀ := isoOfIsSliceInclusion hiU hiU₀
  let eY : π₀ ≫ liftStrongTrans.{1} iM ≅ π₀ ≫ liftStrongTrans.{1} iM₀ :=
    Bicategory.whiskerLeftIso π₀ (liftStrongTransIso eIM)
  let hLeft : iU ≫ abs.whiskerLeft F₁ ≅ iU₀ ≫ abs.whiskerLeft F₂ :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => α₁ a ≪≫ Pseudofunctor.StrongTrans.isoApp eY a ≪≫ (α₂ a).symm)
      (fun {a b} f => by
        have h1 := hα₁ f
        have h2 := hα₂ f
        have h2' : U₀.map f ◁ (α₂ b).inv ≫ ((iU₀ ≫ abs.whiskerLeft F₂).naturality f).hom =
            ((π₀ ≫ liftStrongTrans.{1} iM₀).naturality f).hom ≫
              (α₂ a).inv ▷ (abs.comp (M.comp catULift.{1})).map f := by
          rw [← cancel_epi (U₀.map f ◁ (α₂ b).hom), ← Bicategory.whiskerLeft_comp_assoc,
            Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp, ← Category.assoc, h2,
            Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
            Bicategory.id_whiskerRight, Category.comp_id]
        have heY : U₀.map f ◁ (Pseudofunctor.StrongTrans.isoApp eY b).hom ≫
            ((π₀ ≫ liftStrongTrans.{1} iM₀).naturality f).hom =
            ((π₀ ≫ liftStrongTrans.{1} iM).naturality f).hom ≫
              (Pseudofunctor.StrongTrans.isoApp eY a).hom ▷ (abs.comp (M.comp catULift.{1})).map f := by
          rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          exact eY.hom.as.naturality f
        simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
          Bicategory.comp_whiskerRight, Category.assoc]
        rw [h2', ← Category.assoc (U₀.map f ◁ (Pseudofunctor.StrongTrans.isoApp eY b).hom), heY,
          Category.assoc, ← Category.assoc (U₀.map f ◁ (α₁ b).hom), h1, Category.assoc])
  let hSameI : iU ≫ abs.whiskerLeft F₁ ≅ iU ≫ abs.whiskerLeft F₂ :=
    hLeft ≪≫ Bicategory.whiskerRightIso eIU.symm _
  exact ⟨strongTransIsoOfSliceRestriction hiU hSameI⟩


/-- The first-projection component naturality data of one absolute target lift. -/
@[blueprint "HodgeAtoms.Stack.universal_lift_projection_components"]
theorem universal_lift_projection_components
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    let M := (stableMapDMRealization Y n β).X
    let U₀ := (tautologicalCurve Y n β).1
    ∀ (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs : sliceExtension U₀ ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
      (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
      (X' : U₀ ⟶ (abs.comp M.toSchPseudofunctor).comp catULift.{1})
      (hX'heq : HEq X' (iU ≫ abs.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))))
      (hX'iso : Nonempty (X' ≅ ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM))),
    ∃ (α : ∀ a, (iU ≫ abs.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a),
      ∀ {a b} (f : a ⟶ b),
        U₀.map f ◁ (α b).hom ≫
            (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
          ((iU ≫ abs.whiskerLeft
            (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
            (α a).hom ▷ (abs.comp (M.toSchPseudofunctor.comp catULift.{1})).map f := by
  intro M₀ S abs M U₀ iU eAbs iM X' hX'heq hX'iso
  obtain ⟨α, hα⟩ := strongTrans_of_heq_iso_public
    (M := M.toSchPseudofunctor) (U₀ := U₀) hX'heq hX'iso
  exact ⟨α, hα⟩


/-- The target-map comparisons of two absolute target lifts give an isomorphism between the
two lifted target maps. -/
@[blueprint "HodgeAtoms.Stack.universal_lift_target_iso"]
theorem universal_lift_target_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F F' : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    let U₀ := (tautologicalCurve Y n β).1
    ∀ (iU₁ iU₂ : U₀ ⟶ abs.comp (sliceExtension U₀))
      (hiU₁ : IsSliceInclusion.{1, 0, 1, 1} U₀ iU₁)
      (hiU₂ : IsSliceInclusion.{1, 0, 1, 1} U₀ iU₂)
      (eAbs₁ eAbs₂ : sliceExtension U₀ ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
      (ht₁ : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU₁ eAbs₁ F)
      (ht₂ : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU₂ eAbs₂ F'),
    Nonempty ((eAbs₁ ≫ liftStrongTrans.{1} F) ≅ (eAbs₂ ≫ liftStrongTrans.{1} F')) := by
  intro S abs U₀ iU₁ iU₂ hiU₁ hiU₂ eAbs₁ eAbs₂ ht₁ ht₂
  have cancelCast : ∀ {U₀' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      {T R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X Z : U₀' ⟶ T} {W : U₀' ⟶ R}
      {e : T = R},
      Nonempty (cast (congrArg (fun P => U₀' ⟶ P) e) X ≅ W) →
      Nonempty (cast (congrArg (fun P => U₀' ⟶ P) e) Z ≅ W) →
      Nonempty (X ≅ Z) := by
    intro U₀' T R X Z W e a b
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    cases e
    exact ⟨a ≪≫ b.symm⟩
  have hL := And.left ((IsUniversalStableMapTargetAbsoluteLift.onComparison_iff Y n β p q iU₁ eAbs₁ F).mp ht₁)
  have hR := And.left ((IsUniversalStableMapTargetAbsoluteLift.onComparison_iff Y n β p q iU₂ eAbs₂ F').mp ht₂)
  have hLeftTarget : Nonempty
      ((iU₁ ≫ abs.whiskerLeft (eAbs₁ ≫ liftStrongTrans.{1} F)) ≅
        (iU₂ ≫ abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} F'))) := by
    with_reducible_and_instances
      exact cancelCast (e := comp_catULift_eq_universalTargetCodomain Y) hL hR
  obtain ⟨η⟩ := hLeftTarget
  have eIU : iU₁ ≅ iU₂ := isoOfIsSliceInclusion hiU₁ hiU₂
  have hSameT : iU₁ ≫ abs.whiskerLeft (eAbs₁ ≫ liftStrongTrans.{1} F) ≅
      iU₁ ≫ abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} F') :=
    η ≪≫ Bicategory.whiskerRightIso eIU.symm
      (abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} F'))
  exact ⟨strongTransIsoOfSliceRestriction hiU₁ hSameT⟩


end HodgeAtoms.Stack
