module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse

public section
open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}

/-- Inverse actions on the slice extend to inverse actions on a presentation. -/
theorem sliceAction_comp_id (hi : IsSliceInclusion.{1, 0, 1, 1} F i)
    (e : sliceExtension F ⟶ G) (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence)
    (r s : F ⟶ F) (R Q : G ⟶ G) (h : r ≫ s ≅ 𝟙 F) :
    let P := (Over.forget S).op.toPseudofunctor
    let j := i ≫ P.whiskerLeft e
    (j ≫ P.whiskerLeft R ≅ r ≫ j) → (j ≫ P.whiskerLeft Q ≅ s ≫ j) →
      Nonempty (R ≫ Q ≅ 𝟙 G) := by
  intro P j a b
  apply nonempty_iso_of_lift_restriction hi e he
  have t (f : G ⟶ G) : i ≫ P.whiskerLeft (e ≫ f) ≅ j ≫ P.whiskerLeft f :=
    whiskerLeftIso i (P.whiskerLeftComp e f) ≪≫ (α_ i (P.whiskerLeft e) (P.whiskerLeft f)).symm
  exact ⟨t (R ≫ Q) ≪≫ whiskerLeftIso j (P.whiskerLeftComp R Q) ≪≫
    (α_ j (P.whiskerLeft R) (P.whiskerLeft Q)).symm ≪≫
    whiskerRightIso a (P.whiskerLeft Q) ≪≫ (α_ r j (P.whiskerLeft Q)) ≪≫
    whiskerLeftIso r b ≪≫ (α_ r s j).symm ≪≫ whiskerRightIso h j ≪≫
    (λ_ j) ≪≫ (ρ_ j).symm ≪≫ whiskerLeftIso j (P.whiskerLeftId G).symm ≪≫ (t (𝟙 G)).symm⟩

/-- Extend a fiberwise equivalence of the slice to a fiberwise equivalence of
any groupoid-valued presentation of the slice extension. -/
theorem exists_sliceAction_equivalence (hi : IsSliceInclusion.{1, 0, 1, 1} F i)
    (e : sliceExtension F ⟶ G) (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hG : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (G.obj ⟨T⟩))
    (r : F ⟶ F) (hr : ∀ a, (r.app a).toFunctor.IsEquivalence) :
    let P := (Over.forget S).op.toPseudofunctor
    let j := i ≫ P.whiskerLeft e
    ∃ R : G ⟶ G, (∀ a, (R.app a).toFunctor.IsEquivalence) ∧
      Nonempty (j ≫ P.whiskerLeft R ≅ r ≫ j) := by
  intro P j
  obtain ⟨s, ⟨u⟩, ⟨v⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence r
  have extend (f : F ⟶ F) : ∃ A : G ⟶ G, Nonempty (j ≫ P.whiskerLeft A ≅ f ≫ j) := by
    obtain ⟨A, ⟨a⟩, _⟩ := exists_strongTrans_of_sliceInclusion_equiv hG hi e he j f
    exact ⟨A, ⟨(α_ i (P.whiskerLeft e) (P.whiskerLeft A)) ≪≫
      whiskerLeftIso i (P.whiskerLeftComp e A).symm ≪≫ a⟩⟩
  obtain ⟨R, ⟨a⟩⟩ := extend r
  obtain ⟨Q, ⟨b⟩⟩ := extend s
  obtain ⟨u'⟩ := sliceAction_comp_id hi e he r s R Q u a b
  obtain ⟨v'⟩ := sliceAction_comp_id hi e he s r Q R v b a
  refine ⟨R, fun x => ?_, ⟨a⟩⟩
  let E : CategoryTheory.Equivalence (G.obj x) (G.obj x) := CategoryTheory.Equivalence.mk (R.app x).toFunctor
    (Q.app x).toFunctor (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp u'.symm x))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp v' x))
  exact E.isEquivalence_functor

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence relabeling the slice curve acts on a chosen absolute curve,
with the comparison commuting up to an invertible modification. -/
theorem exists_absoluteCurveAction {U : StackInGroupoids.{0}}
    (hi : IsSliceInclusion.{1, 0, 1, 1} F i)
    (e : sliceExtension F ⟶ U.toSchPseudofunctor.comp catULift.{1})
    (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence)
    (r : F ⟶ F) (hr : ∀ a, (r.app a).toFunctor.IsEquivalence) :
    let P := (Over.forget S).op.toPseudofunctor
    let j := i ≫ P.whiskerLeft e
    ∃ R : StackInGroupoids.Hom U U, R.IsFiberwiseEquiv ∧
      Nonempty (j ≫ P.whiskerLeft (liftStrongTrans.{1} R) ≅ r ≫ j) := by
  intro P j
  have hG : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((U.toSchPseudofunctor.comp catULift.{1}).obj ⟨T⟩) := by
    intro T
    have : IsGroupoid (U.toSchPseudofunctor.obj ⟨T⟩) := U.isGroupoid T.unop
    refine ⟨fun {X Y} f => ?_⟩
    have : IsIso f.down := IsGroupoid.all_isIso f.down
    refine ⟨⟨ULift.up (inv f.down), ?_, ?_⟩⟩
    · apply ULift.ext
      exact IsIso.hom_inv_id f.down
    · apply ULift.ext
      exact IsIso.inv_hom_id f.down
  obtain ⟨R, hR, ⟨a⟩⟩ := exists_sliceAction_equivalence hi e he hG r hr
  obtain ⟨b⟩ := nonempty_whiskerLeft_iso P (liftUnliftStrongTransIso R)
  refine ⟨unliftStrongTrans.{1} R, ?_, ⟨whiskerLeftIso j b.symm ≪≫ a⟩⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let C := U.toSchPseudofunctor.obj ⟨op T⟩
  have : (ULiftHom.up.{0, 1, 1} (C := C)).IsEquivalence :=
    (ULiftHom.equiv.{0, 1, 1} (C := C)).isEquivalence_functor
  have : (ULiftHom.down.{0, 1, 1} (C := C)).IsEquivalence :=
    (ULiftHom.equiv.{0, 1, 1} (C := C)).isEquivalence_inverse
  change (ULiftHom.up.{0, 1, 1} (C := C) ⋙ (R.app ⟨op T⟩).toFunctor ⋙
    ULiftHom.down.{0, 1, 1} (C := C)).IsEquivalence
  infer_instance


/-- Restrict a square to a presentation and descend the comparison of the
two paths. The two horizontal maps may be distinct marked sections. -/
theorem absoluteCurveAction_square
    {A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ A) (b : B ⟶ B) (u v : A ⟶ B)
    (x : X ⟶ X) (y : Y ⟶ Y) (f g : X ⟶ Y) (h : a ≫ v ≅ u ≫ b) :
    let P := (Over.forget S).op.toPseudofunctor
    ∀ (j : A ⟶ P.comp (X.comp catULift.{1}))
      (k : B ⟶ P.comp (Y.comp catULift.{1}))
      (_ : ∀ l m : X.comp catULift.{1} ⟶ Y.comp catULift.{1},
        Nonempty (j ≫ P.whiskerLeft l ≅ j ≫ P.whiskerLeft m) → Nonempty (l ≅ m))
      (_ : j ≫ P.whiskerLeft (liftStrongTrans.{1} x) ≅ a ≫ j)
      (_ : k ≫ P.whiskerLeft (liftStrongTrans.{1} y) ≅ b ≫ k)
      (_ : j ≫ P.whiskerLeft (liftStrongTrans.{1} f) ≅ u ≫ k)
      (_ : j ≫ P.whiskerLeft (liftStrongTrans.{1} g) ≅ v ≫ k),
      Nonempty (x ≫ g ≅ f ≫ y) := by
  intro P j k detect hx hy hf hg
  let L := liftStrongTrans.{1} x
  let R := liftStrongTrans.{1} y
  let U := liftStrongTrans.{1} f
  let V := liftStrongTrans.{1} g
  have left : j ≫ P.whiskerLeft (L ≫ V) ≅ (a ≫ v) ≫ k :=
    whiskerLeftIso j (P.whiskerLeftComp L V) ≪≫
    (α_ j (P.whiskerLeft L) (P.whiskerLeft V)).symm ≪≫
    whiskerRightIso hx (P.whiskerLeft V) ≪≫ (α_ a j (P.whiskerLeft V)) ≪≫
    whiskerLeftIso a hg ≪≫ (α_ a v k).symm
  have right : j ≫ P.whiskerLeft (U ≫ R) ≅ (u ≫ b) ≫ k :=
    whiskerLeftIso j (P.whiskerLeftComp U R) ≪≫
    (α_ j (P.whiskerLeft U) (P.whiskerLeft R)).symm ≪≫
    whiskerRightIso hf (P.whiskerLeft R) ≪≫ (α_ u k (P.whiskerLeft R)) ≪≫
    whiskerLeftIso u hy ≪≫ (α_ u b k).symm
  obtain ⟨t⟩ := detect _ _ ⟨left ≪≫ whiskerRightIso h k ≪≫ right.symm⟩
  obtain ⟨p⟩ := liftStrongTrans_vcomp_iso.{1} x g
  obtain ⟨q⟩ := liftStrongTrans_vcomp_iso.{1} f y
  obtain ⟨l⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (x ≫ g)
  obtain ⟨r⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (f ≫ y)
  exact ⟨l.symm ≪≫ unliftStrongTransIso (p ≪≫ t ≪≫ q.symm) ≪≫ r⟩

/-- The comparison from the slice curve detects isomorphism of maps. -/
theorem sliceCurve_detects_iso (hi : IsSliceInclusion.{1, 0, 1, 1} F i)
    (e : sliceExtension F ⟶ G) (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence)
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}} (l m : G ⟶ Z) :
    let P := (Over.forget S).op.toPseudofunctor
    let j := i ≫ P.whiskerLeft e
    Nonempty (j ≫ P.whiskerLeft l ≅ j ≫ P.whiskerLeft m) → Nonempty (l ≅ m) := by
  intro P j h
  have t (f : G ⟶ Z) : i ≫ P.whiskerLeft (e ≫ f) ≅ j ≫ P.whiskerLeft f :=
    whiskerLeftIso i (P.whiskerLeftComp e f) ≪≫ (α_ i (P.whiskerLeft e) (P.whiskerLeft f)).symm
  obtain ⟨a⟩ := h
  exact nonempty_iso_of_lift_restriction hi e he ⟨t l ≪≫ a ≪≫ (t m).symm⟩

end HodgeAtoms.Stack
