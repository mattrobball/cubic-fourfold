module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}}

/-- Postcompose a restricted comparison with a map of the absolute stack. -/
theorem restrictedComparison_postcomp
    {G G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {U U' V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (m : G' ⟶ G)
    (i : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)) (i' : G' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G'))
    (a : sliceExtension G ⟶ U) (a' : sliceExtension G' ⟶ U') (c : U' ⟶ U)
    (d : i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ c) ≅ m ≫ i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a)
    (f : U ⟶ V) (f' : U' ⟶ V) (e : c ≫ f ≅ f') :
    Nonempty (i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ f') ≅ m ≫ i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a ≫ f)) := by
  obtain ⟨k⟩ := nonempty_whiskerLeft_iso (Over.forget S).op.toPseudofunctor
    (whiskerLeftIso a' e.symm ≪≫ (associator a' c f).symm)
  let r := (Over.forget S).op.toPseudofunctor.whiskerLeft f
  exact ⟨whiskerLeftIso i' (k ≪≫ (Over.forget S).op.toPseudofunctor.whiskerLeftComp (a' ≫ c) f) ≪≫
    (associator i' _ r).symm ≪≫ whiskerRightIso d r ≪≫
    associator m _ r ≪≫ whiskerLeftIso m
      (associator i _ r ≪≫ whiskerLeftIso i ((Over.forget S).op.toPseudofunctor.whiskerLeftComp a f).symm)⟩

/-- Reassociate a projection comparison after changing the source of the slice map. -/
theorem restrictedComparison_snd
    {G G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {U U' V : SchPseudofunctor.{0}}
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (m : G' ⟶ G)
    (i : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)) (i' : G' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G'))
    (a : sliceExtension G ⟶ U.comp catULift.{1})
    (a' : sliceExtension G' ⟶ U'.comp catULift.{1}) (c : U' ⟶ U)
    (d : i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ liftStrongTrans.{1} c) ≅ m ≫ i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a)
    (f : U ⟶ V) (f' : U' ⟶ V) (e : c ≫ f ≅ f')
    (p : G ⟶ D) (p' : G' ⟶ D) (t : m ≫ p ≅ p')
    (j : D ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1})
    (h : ∃ X : G ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1},
      HEq X (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a ≫ liftStrongTrans.{1} f)) ∧ Nonempty (X ≅ p ≫ j)) :
    ∃ X : G' ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1},
      HEq X (i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ liftStrongTrans.{1} f')) ∧ Nonempty (X ≅ p' ≫ j) := by
  obtain ⟨k⟩ := liftStrongTrans_vcomp_iso.{1} c f
  obtain ⟨r⟩ := restrictedComparison_postcomp m i i' a a' (liftStrongTrans.{1} c) d
    (liftStrongTrans.{1} f) (liftStrongTrans.{1} f') (k.symm ≪≫ liftStrongTransIso e)
  obtain ⟨X, hx, ⟨u⟩⟩ := h
  have aux : ∀ {A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}, A = B →
      ∀ (x : G ⟶ A) (y : G' ⟶ A) (z : G ⟶ B), HEq z x → (y ≅ m ≫ x) →
      ∃ w : G' ⟶ B, HEq w y ∧ Nonempty (w ≅ m ≫ z) := by
    rintro _ _ rfl x y _ rfl l
    exact ⟨y, HEq.rfl, ⟨l⟩⟩
  obtain ⟨w, hw, ⟨l⟩⟩ := aux (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}).symm _ _ X hx r
  exact ⟨w, hw, ⟨l ≪≫ whiskerLeftIso m u ≪≫ (associator m p j).symm ≪≫
    whiskerRightIso t j⟩⟩

/-- Cancel a lifted fibre equivalence from a restricted square, accounting
for the two associations of the universe lift and the restriction. -/
theorem restrictedComparison_cancel
    {G G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {V V' : SchPseudofunctor.{0}} (g : V' ⟶ V)
    (hg : ∀ T, (g.app T).toFunctor.IsEquivalence)
    (m : G' ⟶ G)
    (x : G ⟶ (Over.forget S).op.toPseudofunctor.comp (V.comp catULift.{1}))
    (y : G' ⟶ (Over.forget S).op.toPseudofunctor.comp (V'.comp catULift.{1}))
    (z : G ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1})
    (w : G' ⟶ ((Over.forget S).op.toPseudofunctor.comp V').comp catULift.{1})
    (r : y ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} g) ≅ m ≫ x)
    (s : m ≫ z ≅ w ≫ liftStrongTrans.{1} ((Over.forget S).op.toPseudofunctor.whiskerLeft g))
    (h : ∃ X : G ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1}, HEq X x ∧ Nonempty (X ≅ z)) :
    ∃ Y : G' ⟶ ((Over.forget S).op.toPseudofunctor.comp V').comp catULift.{1}, HEq Y y ∧ Nonempty (Y ≅ w) := by
  let b := liftStrongTrans.{1} ((Over.forget S).op.toPseudofunctor.whiskerLeft g)
  haveI hb : ∀ T, (b.app T).toFunctor.IsEquivalence := by
    intro T
    haveI : (((Over.forget S).op.toPseudofunctor.whiskerLeft g).app T).toFunctor.IsEquivalence := hg ((Over.forget S).op.toPseudofunctor.obj T)
    unfold b
    rw [liftStrongTrans_app, catULift_map_toFunctor]
    change ((ULiftHom.equiv.{0,1,1} (C := ((Over.forget S).op.toPseudofunctor.comp V').obj T)).inverse ⋙
      (((Over.forget S).op.toPseudofunctor.whiskerLeft g).app T).toFunctor ⋙
      (ULiftHom.equiv.{0,1,1} (C := ((Over.forget S).op.toPseudofunctor.comp V).obj T)).functor).IsEquivalence
    infer_instance
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence b
  have hV := pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}
  have hV' := pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V' catULift.{1}
  have hB : HEq b ((Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} g)) :=
    HodgeAtoms.strongTrans_heq_of_components hV' hV (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  obtain ⟨X, hx, ⟨u⟩⟩ := h
  have aux : ∀ {A B A' B' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}},
      A' = A → B' = B → ∀ (l : A ⟶ B) (l' : A' ⟶ B') (x : G ⟶ B) (X : G ⟶ B')
      (y : G' ⟶ A), HEq l' l → HEq X x → (y ≫ l ≅ m ≫ x) →
      ∃ Y : G' ⟶ A', HEq Y y ∧ Nonempty (Y ≫ l' ≅ m ≫ X) := by
    rintro _ _ _ _ rfl rfl l _ x _ y rfl rfl t
    exact ⟨y, HEq.rfl, ⟨t⟩⟩
  obtain ⟨Y, hy, ⟨t⟩⟩ := aux hV' hV _ b x X y hB hx r
  let k (v : G' ⟶ ((Over.forget S).op.toPseudofunctor.comp V').comp catULift.{1}) : v ≅ (v ≫ b) ≫ E.inv :=
    (rightUnitor v).symm ≪≫ whiskerLeftIso v E.unit ≪≫ (associator v b E.inv).symm
  exact ⟨Y, hy, ⟨k Y ≪≫ whiskerRightIso (t ≪≫ whiskerLeftIso m u ≪≫ s) E.inv ≪≫ (k w).symm⟩⟩

/-- The comparison on the first projection transports along compatible
equivalences of both the curve and its base. -/
theorem restrictedComparison_fst
    {G G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {U U' V V' : SchPseudofunctor.{0}}
    {D D' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (m : G' ⟶ G)
    (i : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)) (i' : G' ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G'))
    (a : sliceExtension G ⟶ U.comp catULift.{1})
    (a' : sliceExtension G' ⟶ U'.comp catULift.{1}) (c : U' ⟶ U)
    (d : i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ liftStrongTrans.{1} c) ≅ m ≫ i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a)
    (g : V' ⟶ V) (hg : ∀ T, (g.app T).toFunctor.IsEquivalence)
    (f : U ⟶ V) (f' : U' ⟶ V') (e : c ≫ f ≅ f' ≫ g)
    (l : D' ⟶ D)
    (p : G ⟶ D.comp catULift.{1}) (p' : G' ⟶ D'.comp catULift.{1})
    (t : m ≫ p ≅ p' ≫ liftStrongTrans.{1} l)
    (j : D ⟶ (Over.forget S).op.toPseudofunctor.comp V) (j' : D' ⟶ (Over.forget S).op.toPseudofunctor.comp V') (u : j' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g ≅ l ≫ j)
    (h : ∃ X : G ⟶ ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1},
      HEq X (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a ≫ liftStrongTrans.{1} f)) ∧
      Nonempty (X ≅ p ≫ liftStrongTrans.{1} j)) :
    ∃ X : G' ⟶ ((Over.forget S).op.toPseudofunctor.comp V').comp catULift.{1},
      HEq X (i' ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (a' ≫ liftStrongTrans.{1} f')) ∧
      Nonempty (X ≅ p' ≫ liftStrongTrans.{1} j') := by
  obtain ⟨k⟩ := liftStrongTrans_vcomp_iso.{1} c f
  obtain ⟨k'⟩ := liftStrongTrans_vcomp_iso.{1} f' g
  let b := liftStrongTrans.{1} g
  let a₁ := liftStrongTrans.{1} f'
  obtain ⟨r⟩ := restrictedComparison_postcomp m i i' a a' (liftStrongTrans.{1} c) d
    (liftStrongTrans.{1} f) (a₁ ≫ b) (k.symm ≪≫ liftStrongTransIso e ≪≫ k')
  obtain ⟨v⟩ := nonempty_whiskerLeft_iso (Over.forget S).op.toPseudofunctor (associator a' a₁ b)
  obtain ⟨s⟩ := liftStrongTrans_vcomp_iso.{1} l j
  obtain ⟨s'⟩ := liftStrongTrans_vcomp_iso.{1} j' ((Over.forget S).op.toPseudofunctor.whiskerLeft g)
  refine restrictedComparison_cancel g hg m _ _ _ (p' ≫ liftStrongTrans.{1} j') ?_ ?_ h
  · exact associator i' _ _ ≪≫ whiskerLeftIso i' (((Over.forget S).op.toPseudofunctor.whiskerLeftComp (a' ≫ a₁) b).symm ≪≫ v) ≪≫ r
  · exact (associator m p _).symm ≪≫ whiskerRightIso t _ ≪≫ associator p' _ _ ≪≫
      whiskerLeftIso p' (s.symm ≪≫ (liftStrongTransIso u).symm ≪≫ s') ≪≫
      (associator p' _ _).symm

end HodgeAtoms.Stack
