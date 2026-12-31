module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.lift_unlift_equivalence
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Comparing two presentations of a curve over a slice extension -/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Precomposition with a pseudofunctor preserves isomorphisms of strong transformations. -/
private theorem nonempty_whiskerLeft_iso {B B' C : Type*} [Bicategory B] [Bicategory B']
    [Bicategory C] (P : B ⥤ᵖ B') {F G : B' ⥤ᵖ C} {η θ : F ⟶ G} (m : η ≅ θ) :
    Nonempty (P.whiskerLeft η ≅ P.whiskerLeft θ) :=
  ⟨{ hom := P.whiskerLeft₂ m.hom
     inv := P.whiskerLeft₂ m.inv
     hom_inv_id := by
       rw [← Pseudofunctor.whiskerLeft₂_comp, m.hom_inv_id, Pseudofunctor.whiskerLeft₂_id]
     inv_hom_id := by
       rw [← Pseudofunctor.whiskerLeft₂_comp, m.inv_hom_id, Pseudofunctor.whiskerLeft₂_id] }⟩

/-- Precomposition with a pseudofunctor preserves composition of strong transformations. -/
private theorem nonempty_whiskerLeft_comp_iso {B B' C : Type*} [Bicategory B] [Bicategory B']
    [Bicategory C] (P : B ⥤ᵖ B') {F G H : B' ⥤ᵖ C} (a : F ⟶ G) (b : G ⟶ H) :
    Nonempty (P.whiskerLeft (a ≫ b) ≅ P.whiskerLeft a ≫ P.whiskerLeft b) :=
  ⟨Iso.refl _⟩

/-- A functor whose universe lift is isomorphic to an equivalence is an equivalence. -/
private theorem isEquivalence_of_catULift_map {C D : Cat.{0, 1}} (F : C ⟶ D)
    (G : catULift.{1}.obj C ⟶ catULift.{1}.obj D) (e : catULift.{1}.map F ≅ G)
    (hG : G.toFunctor.IsEquivalence) : F.toFunctor.IsEquivalence := by
  have : (catULift.{1}.map F).toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_iso (Cat.Hom.toNatIso e).symm
  have : (ULiftHom.up : C ⥤ ULiftHom.{1} C).IsEquivalence :=
    (ULiftHom.equiv (C := C)).isEquivalence_functor
  have : (ULiftHom.down : ULiftHom.{1} D ⥤ D).IsEquivalence :=
    (ULiftHom.equiv (C := D)).isEquivalence_inverse
  let L : ULiftHom.{1} C ⥤ ULiftHom.{1} D := (catULift.{1}.map F).toFunctor
  have : L.IsEquivalence := ‹(catULift.{1}.map F).toFunctor.IsEquivalence›
  change (ULiftHom.up ⋙ L ⋙ ULiftHom.down).IsEquivalence
  infer_instance

/-- The bicategorical chase comparing two marked sections: the sections `sp`, `sq` factor
through the same map `u`, and the comparison maps agree up to `I ≅ I'` and `E ≫ Φ ≅ E'`. -/
private theorem nonempty_comp_section_iso {B : Type*} [Bicategory B] {a b c d e f : B}
    {j j' : a ⟶ b} (hj : j ≅ j') {Sp : b ⟶ c} {Sq : b ⟶ d} {u : a ⟶ e} {I I' : e ⟶ f}
    {E : f ⟶ c} {E' : f ⟶ d} {Φ : c ⟶ d} {X : b ⟶ d} (hX : X ≅ Sp ≫ Φ)
    (sp : j ≫ Sp ≅ u ≫ (I ≫ E))
    (sq : j' ≫ Sq ≅ u ≫ (I' ≫ E')) (hI : I ≅ I') (hE : E ≫ Φ ≅ E') :
    Nonempty (j ≫ X ≅ j ≫ Sq) :=
  ⟨whiskerLeftIso j hX ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso sp Φ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso u (α_ _ _ _ ≪≫ whiskerLeftIso I hE ≪≫ whiskerRightIso hI E') ≪≫ sq.symm ≪≫
    whiskerRightIso hj.symm Sq⟩

/-- Two presentations `eU : sliceExtension U₀ ⟶ P`, `eU' : sliceExtension U₀ ⟶ Q` of the same
curve `pr : U₀ ⟶ M₀` over the slice extension of `M₀`, with sections `σ`, `σ'` restricting to
the sections `us` of the curve, differ by a fibrewise equivalence `φ : P ⟶ Q` commuting with
the projections and the sections. -/
theorem exists_equiv_of_slice_presentations {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P Q : SchPseudofunctor.{0}} {I : Type*}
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
    -- the second presentation
    {iM' : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hiM' : IsSliceInclusion.{1, 0, 0, 1} M₀ iM')
    {iU' : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U₀)}
    (hiU' : IsSliceInclusion.{1, 0, 1, 1} U₀ iU')
    (jM' : M₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M₀).comp catULift.{1}))
    (eM' : ∀ T, jM'.app T ≅ (liftStrongTrans.{1} iM').app T)
    (hjM' : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M₀.comp catULift.{1}).map f ◁ (eM' b).hom ≫ ((liftStrongTrans.{1} iM').naturality f).hom =
        (jM'.naturality f).hom ≫ (eM' a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp
            ((sliceExtension M₀).comp catULift.{1})).map f)
    (eU' : sliceExtension U₀ ⟶ Q.comp catULift.{1})
    (heU' : ∀ a, (eU'.app a).toFunctor.IsEquivalence)
    (π' : Q ⟶ sliceExtension M₀) (σ' : I → (sliceExtension M₀ ⟶ Q))
    (hπ₂ : Nonempty ((iU' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU') ≫
        (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} π') ≅ pr ≫ jM'))
    (hσ' : ∀ i, Nonempty
      (jM' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} (σ' i)) ≅
        us i ≫ (iU' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU'))) :
    ∃ φ : P ⟶ Q, (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (φ ≫ π' ≅ π) ∧ ∀ i, Nonempty (σ i ≫ φ ≅ σ' i) := by
  let abs := (Over.forget S).op.toPseudofunctor
  obtain ⟨hPp⟩ := hπ₁
  obtain ⟨hPq⟩ := hπ₂
  have := heU
  have := heU'
  let E := eU.equivalenceOfIsEquivalence
  have hEhom : E.hom = eU := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom eU
  have h1 : ∀ a, ((Pseudofunctor.StrongTrans.id
      (Q.comp catULift.{1})).app a).toFunctor.IsEquivalence :=
    fun a => inferInstanceAs (𝟭 _).IsEquivalence
  obtain ⟨φ, ⟨κ⟩⟩ := exists_lift_of_pointwise_equivalence
    (Pseudofunctor.StrongTrans.id (Q.comp catULift.{1})) (E.inv ≫ eU')
  have κ' : liftStrongTrans.{1} φ ≅ E.inv ≫ eU' := (ρ_ _).symm ≪≫ κ
  -- the equivalence carries the first comparison map to the second
  have hE : eU ≫ liftStrongTrans.{1} φ ≅ eU' := by
    refine whiskerLeftIso eU κ' ≪≫ (α_ _ _ _).symm ≪≫ ?_ ≪≫ λ_ _
    refine whiskerRightIso ?_ eU'
    exact hEhom ▸ E.unit.symm
  have hφ : ∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    let a : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op T)
    have : (E.inv.app a).toFunctor.IsEquivalence := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      exact inferInstanceAs ((eU.app a).toFunctor.inv).IsEquivalence
    have hG : ((E.inv ≫ eU').app a).toFunctor.IsEquivalence := by
      have := heU' a
      exact Functor.isEquivalence_trans (E.inv.app a).toFunctor (eU'.app a).toFunctor
    refine isEquivalence_of_catULift_map (φ.app a) ((E.inv ≫ eU').app a) ?_ hG
    exact
      { hom := κ'.hom.as.app a
        inv := κ'.inv.as.app a
        hom_inv_id := congrArg (fun m => m.as.app a) κ'.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app a) κ'.inv_hom_id }
  -- the two presentations have isomorphic slice inclusions
  let eIU : iU ≅ iU' := isoOfIsSliceInclusion hiU hiU'
  let eIM : iM ≅ iM' := isoOfIsSliceInclusion hiM hiM'
  have hj : Nonempty (jM ≅ jM') :=
    nonempty_iso_of_iso_liftStrongTrans abs eIM jM jM' eM hjM eM' hjM'
  obtain ⟨j⟩ := hj
  -- the projections agree after the comparison maps
  have hπ : Nonempty (eU ≫ liftStrongTrans.{1} π ≅ eU' ≫ liftStrongTrans.{1} π') := by
    obtain ⟨wp⟩ := nonempty_whiskerLeft_comp_iso abs eU (liftStrongTrans.{1} π)
    obtain ⟨wq⟩ := nonempty_whiskerLeft_comp_iso abs eU' (liftStrongTrans.{1} π')
    refine ⟨strongTransIsoOfSliceRestriction hiU ?_⟩
    exact whiskerLeftIso iU wp ≪≫ (α_ _ _ _).symm ≪≫ hPp ≪≫
      whiskerLeftIso pr j ≪≫ hPq.symm ≪≫ α_ _ _ _ ≪≫
      whiskerRightIso eIU.symm _ ≪≫ whiskerLeftIso iU wq.symm
  obtain ⟨K⟩ := hπ
  have hπφ : liftStrongTrans.{1} φ ≫ liftStrongTrans.{1} π' ≅ liftStrongTrans.{1} π := by
    refine whiskerRightIso κ' _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E.inv K.symm ≪≫
      (α_ _ _ _).symm ≪≫ ?_ ≪≫ λ_ _
    refine whiskerRightIso ?_ _
    exact hEhom ▸ E.counit
  obtain ⟨uφ⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} φ
  obtain ⟨uπ⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} π
  obtain ⟨uπ'⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} π'
  have hπ' : φ ≫ π' ≅ π := by
    have h := unliftStrongTransIso hπφ
    rw [unliftStrongTrans_vcomp] at h
    exact (whiskerRightIso uφ.symm _ ≪≫ whiskerLeftIso _ uπ'.symm) ≪≫ h ≪≫ uπ
  refine ⟨φ, hφ, ⟨hπ'⟩, fun i => ?_⟩
  obtain ⟨sp⟩ := hσ i
  obtain ⟨sq⟩ := hσ' i
  have hsec : Nonempty
      (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σ i) ≫ liftStrongTrans.{1} φ) ≅
        jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σ' i))) := by
    obtain ⟨w1⟩ := nonempty_whiskerLeft_comp_iso abs (liftStrongTrans.{1} (σ i))
      (liftStrongTrans.{1} φ)
    obtain ⟨w2⟩ := nonempty_whiskerLeft_comp_iso abs eU (liftStrongTrans.{1} φ)
    obtain ⟨w3⟩ := nonempty_whiskerLeft_iso abs hE
    exact nonempty_comp_section_iso j w1 sp sq eIU (w2.symm ≪≫ w3)
  obtain ⟨hres⟩ := nonempty_whiskerLeft_unliftStrongTrans_iso abs iM jM eM hjM _ _ hsec
  have hσ := strongTransIsoOfSliceRestriction hiM hres
  rw [unliftStrongTrans_vcomp] at hσ
  obtain ⟨usp⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (σ i)
  obtain ⟨usq⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (σ' i)
  exact ⟨(whiskerRightIso usp.symm φ ≪≫ whiskerLeftIso _ uφ.symm) ≪≫ hσ ≪≫ usq⟩

end HodgeAtoms.Stack
