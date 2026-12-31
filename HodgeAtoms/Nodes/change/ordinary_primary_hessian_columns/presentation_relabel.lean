module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_presentation_equiv
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.extend_equivalence
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.lift_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A relabelling of a slice curve descends to the presented absolute
curve. Compare the original projection followed by the base action with
the original projection in the reindexed presentation. -/
theorem exists_relabel_of_slice_presentation {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P : SchPseudofunctor.{0}} {I : Type*}
    (pr : U₀ ⟶ M₀.comp catULift.{1}) (us : I → (M₀.comp catULift.{1} ⟶ U₀))
    -- the first presentation
    {iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    {iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U₀ iU)
    (jM : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (hjM : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp
            ((sliceExtension M₀).comp catULift.{1})).map f)
    (eU : sliceExtension U₀ ⟶ P.comp catULift.{1})
    (heU : ∀ a, (eU.app a).toFunctor.IsEquivalence)
    (π : P ⟶ sliceExtension M₀) (σ : I → (sliceExtension M₀ ⟶ P))
    (hπ₁ : Nonempty ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π) ≅ pr ≫ jM))
    (hσ : ∀ i, Nonempty
      (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} (σ i)) ≅
        us i ≫ (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU)))
    (hg : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension U₀).obj ⟨T⟩))
    (τ : I → I) (r : M₀ ⟶ M₀) (R : sliceExtension M₀ ⟶ sliceExtension M₀)
    (hR : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft R ≅ r ≫ iM)
    (ρ : U₀ ⟶ U₀) (hρ : ∀ a, (ρ.app a).toFunctor.IsEquivalence)
    (hp : ρ ≫ pr ≅ pr ≫ liftStrongTrans.{1} r)
    (hs : ∀ i, Nonempty (us (τ i) ≫ ρ ≅ liftStrongTrans.{1} r ≫ us i)) :
    ∃ φ : P ⟶ P, (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (φ ≫ π ≅ π ≫ R) ∧ ∀ i, Nonempty (σ (τ i) ≫ φ ≅ R ≫ σ i) := by
  let A := (Over.forget S).op.toPseudofunctor
  let L := liftStrongTrans.{1} r
  let J := iU ≫ A.whiskerLeft eU
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_equivalence_of_sliceInclusion hiU hg ρ hρ
  let J' := iU ≫ A.whiskerLeft (E ≫ eU)
  have hE' (a) : ((E ≫ eU).app a).toFunctor.IsEquivalence := by
    haveI := hE a
    haveI := heU a
    exact Functor.isEquivalence_trans (E.app a).toFunctor (eU.app a).toFunctor
  obtain ⟨u⟩ := liftedComparison_intertwines A iM jM eM hjM r R hR
  obtain ⟨c⟩ := nonempty_whiskerLeft_comp_iso A E eU
  have v : J' ≅ ρ ≫ J :=
    whiskerLeftIso iU c ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ α_ _ _ _
  obtain ⟨p⟩ := hπ₁
  have p1 : Nonempty (J ≫ A.whiskerLeft (liftStrongTrans.{1} (π ≫ R)) ≅
      (pr ≫ L) ≫ jM) := by
    obtain ⟨w⟩ := nonempty_whiskerLeft_vcomp_iso A (liftStrongTrans_vcomp_iso.{1} π R)
    exact ⟨whiskerLeftIso J w ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso p _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso pr u ≪≫ (α_ _ _ _).symm⟩
  have p2 : Nonempty (J' ≫ A.whiskerLeft (liftStrongTrans.{1} π) ≅ (pr ≫ L) ≫ jM) :=
    ⟨whiskerRightIso v _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ρ p ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso hp _⟩
  have s2 (i : I) : Nonempty (jM ≫ A.whiskerLeft (liftStrongTrans.{1} (R ≫ σ i)) ≅
      us (τ i) ≫ J') := by
    obtain ⟨w⟩ := nonempty_whiskerLeft_vcomp_iso A (liftStrongTrans_vcomp_iso.{1} R (σ i))
    obtain ⟨s⟩ := hσ i
    obtain ⟨t⟩ := hs i
    exact ⟨whiskerLeftIso jM w ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso u _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso L s ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso t.symm _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ v.symm⟩
  exact exists_equiv_of_slice_presentations (pr ≫ L) (fun i => us (τ i))
    hiM hiU jM eM hjM eU heU (π ≫ R) (fun i => σ (τ i)) p1 (fun i => hσ (τ i))
    hiM hiU jM eM hjM (E ≫ eU) hE' π (fun i => R ≫ σ i) p2 s2

end HodgeAtoms.Stack
