module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- Eliminate `Eq.rec` from a strong-transformation isomorphism into a heterogeneous equality
without unfolding the underlying pseudofunctors. -/
private theorem strongTrans_of_eqRec_iso_aux
    {S : Scheme.{0}} {U₀ P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {hComp : P₁ = P₂} {X : U₀ ⟶ P₁} {Y : U₀ ⟶ P₂}
    (h : Nonempty (Eq.rec (motive := fun P _ => U₀ ⟶ P) X hComp ≅ Y)) :
    ∃ (X' : U₀ ⟶ P₂), HEq X' X ∧ Nonempty (X' ≅ Y) := by
  subst hComp; exact ⟨X, HEq.rfl, h⟩

/-- Unpack an isomorphism `X' ≅ Y` together with `HEq X' X` between strong transformations
into `abs.comp (M.comp catULift)` and `(abs.comp M).comp catULift` into component isomorphisms
and their naturality. -/
private theorem strongTrans_of_heq_iso
    {S : Scheme.{0}} {M : SchPseudofunctor.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {X' Y : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}}
    (hHEqX : HEq X' X)
    (h : Nonempty (X' ≅ Y)) :
    ∃ α : ∀ a, X.app a ≅ Y.app a,
      ∀ {a b} (f : a ⟶ b),
        U₀.map f ◁ (α b).hom ≫ (Y.naturality f).hom =
          (X.naturality f).hom ≫ (α a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f := by
  obtain ⟨e⟩ := h
  have hComp : (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1} := by
    dsimp only [Pseudofunctor.comp]
    congr 1
    · funext a; ext; simp; rfl
    · funext a b c f g; ext; simp; rfl
  have hApp : ∀ a, X'.app a = X.app a := fun a => by
    have hA : ∀ {P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (hP : P₁ = P₂)
        (Z₁ : U₀ ⟶ P₁) (Z₂ : U₀ ⟶ P₂), HEq Z₂ Z₁ → HEq (Z₂.app a) (Z₁.app a) := by
      rintro P₁ _ rfl Z₁ _ rfl; rfl
    exact eq_of_heq (hA hComp X X' hHEqX)
  let α : ∀ a, X.app a ≅ Y.app a := fun a =>
    eqToIso (hApp a).symm ≪≫ Pseudofunctor.StrongTrans.isoApp e a
  refine ⟨α, fun {a b} f => ?_⟩
  have hNatHEq : HEq (X'.naturality f).hom (X.naturality f).hom := by
    have hN : ∀ {P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (hP : P₁ = P₂)
        (Z₁ : U₀ ⟶ P₁) (Z₂ : U₀ ⟶ P₂), HEq Z₂ Z₁ →
        HEq (Z₂.naturality f).hom (Z₁.naturality f).hom := by
      rintro P₁ _ rfl Z₁ _ rfl; rfl
    exact hN hComp X X' hHEqX
  have hEqOfHEq : ∀ {A B : Cat.{1, 1}} {x₁ x₂ y₁ y₂ : A ⟶ B}
      (hx : x₁ = x₂) (hy : y₁ = y₂) {u₁ : x₁ ⟶ y₁} {u₂ : x₂ ⟶ y₂},
      HEq u₁ u₂ → eqToHom hx.symm ≫ u₁ = u₂ ≫ eqToHom hy.symm := by
    rintro A B x _ y _ rfl rfl u _ rfl
    simp
  have hcomm := hEqOfHEq
    (congrArg (U₀.map f ≫ ·) (hApp b))
    (congrArg (· ≫ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) (hApp a))
    hNatHEq
  have hWL : ∀ {x y : U₀.obj b ⟶ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).obj b}
      (he : x = y), U₀.map f ◁ eqToHom he = eqToHom (congrArg (U₀.map f ≫ ·) he) := by
    rintro _ _ rfl; simp
  have hWR : ∀ {x y : U₀.obj a ⟶ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).obj a}
      (he : x = y), eqToHom he ▷ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f =
        eqToHom (congrArg (· ≫ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) he) := by
    rintro _ _ rfl; simp
  calc U₀.map f ◁ (α b).hom ≫ (Y.naturality f).hom
      = U₀.map f ◁ eqToHom (hApp b).symm ≫ (U₀.map f ◁ e.hom.as.app b ≫ (Y.naturality f).hom) := by
          simp only [α, Iso.trans_hom, eqToIso.hom, Pseudofunctor.StrongTrans.isoApp_hom,
            Bicategory.whiskerLeft_comp, Category.assoc]
    _ = U₀.map f ◁ eqToHom (hApp b).symm ≫
          ((X'.naturality f).hom ≫ e.hom.as.app a ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) := by
          rw [e.hom.as.naturality f]; rfl
    _ = (U₀.map f ◁ eqToHom (hApp b).symm ≫ (X'.naturality f).hom) ≫
          e.hom.as.app a ▷ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f := by
          rw [Category.assoc]
    _ = ((X.naturality f).hom ≫ eqToHom (hApp a).symm ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) ≫
          e.hom.as.app a ▷ ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f := by
          rw [hWL, hWR, hcomm]
    _ = (X.naturality f).hom ≫ (α a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f := by
          simp only [α, Iso.trans_hom, eqToIso.hom, Pseudofunctor.StrongTrans.isoApp_hom,
            Bicategory.comp_whiskerRight, Category.assoc]

/-- Polymorphic comparison of two strong transformations `sliceExtension U₀ ⟶ M.comp catULift`
whose slice restrictions along two `IsSliceInclusion` pairs agree via `eIM : iM ≅ iM₀`. -/
private def sliceExtension_projection_iso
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
    F₁ ≅ F₂ := by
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
  exact strongTransIsoOfSliceRestriction hiU hSameI

/-- Transport a 2-isomorphism between strong transformations along an equality of target
pseudofunctors and heterogeneous equalities of the two morphisms. -/
private theorem isoOfHEq {S : Scheme.{0}} {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {P₁ P₂ : SchPseudofunctor.{0}} (hP : P₁ = P₂)
    {x₁ y₁ : Q ⟶ (Over.forget S).op.toPseudofunctor.comp P₁}
    {x₂ y₂ : Q ⟶ (Over.forget S).op.toPseudofunctor.comp P₂}
    (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) (e : x₁ ≅ y₁) : Nonempty (x₂ ≅ y₂) := by
  subst hP; subst hx; subst hy; exact ⟨e⟩

/-- Package a slice inclusion as a heterogeneous-equality existential on `sliceExtension Q`. -/
private theorem sliceIncl_to_heq {S : Scheme.{0}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} Q i) :
    ∃ i' : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q),
      IsSliceInclusion.{1, 0, 0, 1} Q i' ∧ HEq i i' :=
  ⟨i, hi, HEq.rfl⟩

/-- Unpack the projection-comparison slice data from a single `IsUniversalStableMapTargetAbsoluteLift`. -/
private theorem unpack_lift
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    let C₀ := (universalPrestableCurve.{0} n).over S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
      markedCurveStackLiftToFamilies n S
    let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    ∃ (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
      (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      (∃ iM' : M₀ ⟶ abs.comp (sliceExtension M₀),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM' ∧ HEq iM iM') ∧
      IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
      (∃ α : ∀ a,
          (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
            ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
              (α a).hom ▷ (abs.comp (M.toSchPseudofunctor.comp catULift.{1})).map f) ∧
      ∃ (hC : sliceExtension C₀ = C.toSchPseudofunctor)
        (iC : C₀ ⟶ abs.comp (sliceExtension C₀)),
        IsSliceInclusion.{1, 0, 0, 1} C₀ iC ∧
        ∃ αs : ∀ a,
            (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1}
              (TauCeti.Stack.twoFiberProduct.snd p q))).app a ≅
            ((p₀' ≫ liftStrongTrans.{1}
              (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC)).app a),
          ∀ {a b} (f : a ⟶ b),
            U₀.map f ◁ (αs b).hom ≫
                ((p₀' ≫ liftStrongTrans.{1}
                  (Eq.rec (motive := fun P _ => C₀ ⟶ abs.comp P) iC hC)).naturality f).hom =
              ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1}
                (TauCeti.Stack.twoFiberProduct.snd p q))).naturality f).hom ≫
                (αs a).hom ▷ (abs.comp (C.toSchPseudofunctor.comp catULift.{1})).map f := by
  obtain ⟨hC, iM, iC, iU, eAbs, -, hiM, hiC, hiU, heAbs, hπ, hp, ht⟩ := hF
  have hiM' := sliceIncl_to_heq hiM
  obtain ⟨X', hX'heq, hX'iso⟩ := strongTrans_of_eqRec_iso_aux hπ
  have hα := strongTrans_of_heq_iso (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) hX'heq hX'iso
  obtain ⟨Xp', hXp'heq, hXp'iso⟩ := strongTrans_of_eqRec_iso_aux hp
  have hαp := strongTrans_of_heq_iso (M := C.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) hXp'heq hXp'iso
  exact ⟨iM, iU, eAbs, hiM', hiU, heAbs, ht, hα, hC, iC, hiC, hαp⟩

/-- From two absolute universal target lifts for `(Y, n, β)`, extract the two fibrewise
equivalences from `sliceExtension (tautologicalCurve Y n β).1` together with a 2-isomorphism
intertwining their lifted projections to the moduli stack. -/
theorem isUniversalStableMapTargetAbsoluteLift_projection
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (h₀ : StackInGroupoids.Hom C₀ (schemeStack (Spec (.of ℂ))))
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (hF₀ : IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q₀ h₀ F₀) :
    ∃ (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
      (eAbs₀ : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p₀ q₀).toSchPseudofunctor.comp catULift.{1}),
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      (∀ T : Scheme.{0}, (eAbs₀.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q) ≅
        eAbs₀ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p₀ q₀)) := by
  obtain ⟨iM, iU, eAbs, ⟨iM', hiM', heqM⟩, hiU, heAbs, -, ⟨α₁, hα₁⟩, -, -, -, -⟩ :=
    unpack_lift Y n β p q h F hF
  obtain ⟨iM₀, iU₀, eAbs₀, ⟨iM₀', hiM₀', heqM₀⟩, hiU₀, heAbs₀, -, ⟨α₂, hα₂⟩, -, -, -, -⟩ :=
    unpack_lift Y n β p₀ q₀ h₀ F₀ hF₀
  let eIM' : iM' ≅ iM₀' := isoOfIsSliceInclusion hiM' hiM₀'
  obtain ⟨eIM⟩ := isoOfHEq (degreeForgetfulMorphism_realization Y n β).symm heqM heqM₀ eIM'
  exact ⟨eAbs, eAbs₀, heAbs, heAbs₀,
    ⟨sliceExtension_projection_iso (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (U₀ := (tautologicalCurve Y n β).1) (tautologicalCurve Y n β).2 eIM hiU hiU₀ α₁ hα₁ α₂ hα₂⟩⟩

/-- Cancel an equality cast between targets of two strong transformations when both become
isomorphic to the same strong transformation. -/
private theorem cancelCast {S : Scheme.{0}} {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {T R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X Z : U₀ ⟶ T} {W : U₀ ⟶ R}
    {e : T = R}
    (a : Nonempty (cast (congrArg (fun P => U₀ ⟶ P) e) X ≅ W))
    (b : Nonempty (cast (congrArg (fun P => U₀ ⟶ P) e) Z ≅ W)) :
    Nonempty (X ≅ Z) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases e
  exact ⟨a ≪≫ b.symm⟩

/-- From the target-map comparison data of two absolute universal target lifts, the lifted target
maps over the common slice extension are isomorphic. -/
private theorem onComparison_target_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (iU₀ : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs₀ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p₀ q₀).comp catULift.{1})
    (ht : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (ht₀ : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p₀ q₀ iU₀ eAbs₀ F₀) :
    Nonempty (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} F) ≅
      iU₀ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs₀ ≫ liftStrongTrans.{1} F₀)) := by
  have hL := And.left ht
  have hR := And.left ht₀
  with_reducible_and_instances
    exact cancelCast (e := comp_catULift_eq_universalTargetCodomain Y) hL hR

/-- Two absolute universal target lifts for `(Y, n, β)` give the two curve equivalences of
`isUniversalStableMapTargetAbsoluteLift_projection`, with the lifted projections to the moduli
stack intertwined and the lifted target maps intertwined. -/
theorem isUniversalStableMapTargetAbsoluteLift_both
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (h₀ : StackInGroupoids.Hom C₀ (schemeStack (Spec (.of ℂ))))
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (hF₀ : IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q₀ h₀ F₀) :
    ∃ (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p q).toSchPseudofunctor.comp catULift.{1})
      (eAbs₀ : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (twoFibreProductStack p₀ q₀).toSchPseudofunctor.comp catULift.{1}),
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      (∀ T : Scheme.{0}, (eAbs₀.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q) ≅
        eAbs₀ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p₀ q₀)) ∧
      Nonempty (eAbs ≫ liftStrongTrans.{1} F ≅ eAbs₀ ≫ liftStrongTrans.{1} F₀) := by
  obtain ⟨iM, iU, eAbs, ⟨iM', hiM', heqM⟩, hiU, heAbs, ht, ⟨α₁, hα₁⟩, -, -, -, -⟩ :=
    unpack_lift Y n β p q h F hF
  obtain ⟨iM₀, iU₀, eAbs₀, ⟨iM₀', hiM₀', heqM₀⟩, hiU₀, heAbs₀, ht₀, ⟨α₂, hα₂⟩, -, -, -, -⟩ :=
    unpack_lift Y n β p₀ q₀ h₀ F₀ hF₀
  let eIM' : iM' ≅ iM₀' := isoOfIsSliceInclusion hiM' hiM₀'
  obtain ⟨eIM⟩ := isoOfHEq (degreeForgetfulMorphism_realization Y n β).symm heqM heqM₀ eIM'
  refine ⟨eAbs, eAbs₀, heAbs, heAbs₀, ⟨sliceExtension_projection_iso
      (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (U₀ := (tautologicalCurve Y n β).1) (tautologicalCurve Y n β).2 eIM hiU hiU₀ α₁ hα₁ α₂ hα₂⟩,
    ?_⟩
  obtain ⟨η⟩ := onComparison_target_iso Y n β p q F p₀ q₀ F₀ iU eAbs iU₀ eAbs₀ ht ht₀
  exact ⟨strongTransIsoOfSliceRestriction hiU (η ≪≫ Bicategory.whiskerRightIso
    (isoOfIsSliceInclusion hiU hiU₀).symm
    ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
      (eAbs₀ ≫ liftStrongTrans.{1} F₀)))⟩

/-- The structure map in a universal target lift equals the slice structure map of the
universal prestable curve, transported along the identification of its slice extension
with the codomain stack. -/
theorem IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    ∃ hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
        C.toSchPseudofunctor,
      h = Eq.rec (motive := fun P _ => P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
        (sliceToBase ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) hC := by
  obtain ⟨hC, -, -, -, -, hh, -, -, -, -, -, -, -⟩ := hF
  exact ⟨hC, hh⟩

/-- Unpack the slice inclusions, the fibrewise equivalence, and the app-wise
projection comparison from a single `IsUniversalStableMapTargetAbsoluteLift`. -/
theorem isUniversalStableMapTargetAbsoluteLift_unpack
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs := (Over.forget S).op.toPseudofunctor
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let U₀ := (tautologicalCurve Y n β).1
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    ∃ (iM : M₀ ⟶ abs.comp M.toSchPseudofunctor)
      (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
      (eAbs : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      (∃ iM' : M₀ ⟶ abs.comp (sliceExtension M₀),
        IsSliceInclusion.{1, 0, 0, 1} M₀ iM' ∧ HEq iM iM') ∧
      IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
      (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∃ α : ∀ a,
          (iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app a ≅
          ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app a,
        ∀ {a b} (f : a ⟶ b),
          U₀.map f ◁ (α b).hom ≫ (((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).naturality f).hom =
            ((iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).naturality f).hom ≫
              (α a).hom ▷ (abs.comp (M.toSchPseudofunctor.comp catULift.{1})).map f := by
  obtain ⟨iM, iU, eAbs, hiM', hiU, heAbs, _, ⟨α, hα⟩, -, -, -, -⟩ := unpack_lift Y n β p q h F hF
  exact ⟨iM, iU, eAbs, hiM', hiU, heAbs, α, hα⟩


/-- Public form of the transport of an isomorphism across a target equality and
heterogeneous equalities of source morphisms. -/
theorem isoOfHEq_public {S : Scheme.{0}} {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {P₁ P₂ : SchPseudofunctor.{0}} (hP : P₁ = P₂)
    {x₁ y₁ : Q ⟶ (Over.forget S).op.toPseudofunctor.comp P₁}
    {x₂ y₂ : Q ⟶ (Over.forget S).op.toPseudofunctor.comp P₂}
    (hx : HEq x₂ x₁) (hy : HEq y₂ y₁) (e : x₁ ≅ y₁) : Nonempty (x₂ ≅ y₂) :=
  isoOfHEq hP hx hy e

/-- Public form of the `Eq.rec` elimination for strong-transformation isomorphisms. -/
theorem strongTrans_of_eqRec_iso_aux_public
    {S : Scheme.{0}} {U₀ P₁ P₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {hComp : P₁ = P₂} {X : U₀ ⟶ P₁} {Y : U₀ ⟶ P₂}
    (h : Nonempty (Eq.rec (motive := fun P _ => U₀ ⟶ P) X hComp ≅ Y)) :
    ∃ (X' : U₀ ⟶ P₂), HEq X' X ∧ Nonempty (X' ≅ Y) :=
  strongTrans_of_eqRec_iso_aux h

/-- Public form of the unpacking of a heterogeneous isomorphism of strong transformations. -/
theorem strongTrans_of_heq_iso_public
    {S : Scheme.{0}} {M : SchPseudofunctor.{0}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {X' Y : U₀ ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}}
    (hHEqX : HEq X' X)
    (h : Nonempty (X' ≅ Y)) :
    ∃ α : ∀ a, X.app a ≅ Y.app a,
      ∀ {a b} (f : a ⟶ b),
        U₀.map f ◁ (α b).hom ≫ (Y.naturality f).hom =
          (X.naturality f).hom ≫ (α a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f :=
  strongTrans_of_heq_iso hHEqX h

/-- Public form of the projection comparison of two lifts along a slice inclusion. -/
def sliceExtension_projection_iso_public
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
    F₁ ≅ F₂ :=
  sliceExtension_projection_iso π₀ eIM hiU hiU₀ α₁ hα₁ α₂ hα₂

/-- Public form of the target-map comparison of two universal lifts. -/
theorem onComparison_target_iso_public
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (iU₀ : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs₀ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p₀ q₀).comp catULift.{1})
    (ht : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (ht₀ : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p₀ q₀ iU₀ eAbs₀ F₀) :
    Nonempty (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} F) ≅
      iU₀ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs₀ ≫ liftStrongTrans.{1} F₀)) :=
  onComparison_target_iso Y n β p q F p₀ q₀ F₀ iU eAbs iU₀ eAbs₀ ht ht₀

/-- Public form of the cast cancellation for strong transformations. -/
theorem cancelCast_public
    {S : Scheme.{0}} {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {T R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X Z : U₀ ⟶ T} {W : U₀ ⟶ R}
    {e : T = R}
    (a : Nonempty (cast (congrArg (fun P => U₀ ⟶ P) e) X ≅ W))
    (b : Nonempty (cast (congrArg (fun P => U₀ ⟶ P) e) Z ≅ W)) :
    Nonempty (X ≅ Z) :=
  cancelCast (e := e) a b

/-- Cancel a cast written as `Eq.rec` when two casts of source morphisms are isomorphic to
isomorphic targets. -/
theorem cancelEqRec_public
    {S : Scheme.{0}} {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {T R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (e : T = R) {X Z : U₀ ⟶ T} {W₁ W₂ : U₀ ⟶ R}
    (a : Nonempty (Eq.rec (motive := fun P _ => U₀ ⟶ P) X e ≅ W₁))
    (b : Nonempty (Eq.rec (motive := fun P _ => U₀ ⟶ P) Z e ≅ W₂))
    (c : W₁ ≅ W₂) : Nonempty (X ≅ Z) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  cases e
  exact ⟨a ≪≫ c ≪≫ b.symm⟩

/-- The same pair of fibrewise equivalences from two absolute universal target lifts carries
comparisons of both projections and of the target maps. -/
theorem universal_lift_rho_all_iso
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
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q) ≅
        eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q)) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q) ≅
        eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q)) ∧
      Nonempty (eAbs₁ ≫ liftStrongTrans.{1} F ≅ eAbs₂ ≫ liftStrongTrans.{1} F') := by
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let C₀ := (universalPrestableCurve.{0} n).over S
  let U₀ := (tautologicalCurve Y n β).1
  let pLarge := degreeForgetfulMorphism Y n β
  let qLarge := liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
    markedCurveStackLiftToFamilies n S
  let p₀' := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
  obtain ⟨iM₁, iU₁, eAbs₁, ⟨iM₁', hiM₁', heqM₁⟩, hiU₁, heAbs₁, ht₁, ⟨α₁, hα₁⟩,
    hC₁, iC₁, hiC₁, ⟨αs₁, hαs₁⟩⟩ :=
    unpack_lift Y n β p q h F hF
  obtain ⟨iM₂, iU₂, eAbs₂, ⟨iM₂', hiM₂', heqM₂⟩, hiU₂, heAbs₂, ht₂, ⟨α₂, hα₂⟩,
    hC₂, iC₂, hiC₂, ⟨αs₂, hαs₂⟩⟩ :=
    unpack_lift Y n β p q h F' hF'
  let ρ : StackInGroupoids.Hom (twoFibreProductStack p q) C :=
    TauCeti.Stack.twoFiberProduct.snd p q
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
  have hρIso : (eAbs₁ ≫ liftStrongTrans.{1} ρ) ≅ (eAbs₂ ≫ liftStrongTrans.{1} ρ) :=
    sliceExtension_projection_iso (M := C.toSchPseudofunctor)
      (M₀ := (universalPrestableCurve.{0} n).over (Spec (.of ℂ)))
      (U₀ := (tautologicalCurve Y n β).1) p₀' e_iC' hiU₁ hiU₂ αs₁ hαs₁ αs₂ hαs₂
  let e_iM' : iM₁' ≅ iM₂' := isoOfIsSliceInclusion hiM₁' hiM₂'
  obtain ⟨e_iM⟩ := isoOfHEq (degreeForgetfulMorphism_realization Y n β).symm heqM₁ heqM₂ e_iM'
  have hprojIso :
      (eAbs₁ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q)) ≅
        (eAbs₂ ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q)) :=
    sliceExtension_projection_iso (M := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (U₀ := (tautologicalCurve Y n β).1) (tautologicalCurve Y n β).2 e_iM hiU₁ hiU₂ α₁ hα₁ α₂ hα₂
  let eIU : iU₁ ≅ iU₂ := isoOfIsSliceInclusion hiU₁ hiU₂
  obtain ⟨η⟩ := onComparison_target_iso Y n β p q F p q F' iU₁ eAbs₁ iU₂ eAbs₂ ht₁ ht₂
  have htarget : Nonempty
      ((eAbs₁ ≫ liftStrongTrans.{1} F) ≅ (eAbs₂ ≫ liftStrongTrans.{1} F')) :=
    ⟨strongTransIsoOfSliceRestriction hiU₁ (η ≪≫ Bicategory.whiskerRightIso eIU.symm
      (abs.whiskerLeft (eAbs₂ ≫ liftStrongTrans.{1} F')))⟩
  exact ⟨eAbs₁, eAbs₂, heAbs₁, heAbs₂, ⟨hprojIso⟩, ⟨hρIso⟩, htarget⟩

end HodgeAtoms.Stack
