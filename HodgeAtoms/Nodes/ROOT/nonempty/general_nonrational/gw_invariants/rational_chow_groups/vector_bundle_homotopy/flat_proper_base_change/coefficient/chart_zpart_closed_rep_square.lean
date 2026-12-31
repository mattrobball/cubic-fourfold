module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_fiber_ident
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The fibre part of the inverse image square: pasting the scheme pullback
square of `J` along the fibre inclusion (transported along `eZ : RZ ≅ J x_C
fiber`) with the inverse-image square of `J` gives a 2-Cartesian square from
`RZ` to `Z` over the fibre inclusion into `X'`. Step of
`chart_zpart_closed_rep_space_rep`. -/
@[blueprint "chart_zpart_closed_rep_square"]
theorem cartesianChartZPartClosedRepSquare {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hf : IsFinite f) (hfl : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ha : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hcart : IsTwoCartesian rC (HodgeAtoms.schemeStackMap f)
      (StackOver.twoFibreProductSnd p g).left rA)
    (mT : ℚ)
    (hmT : HasFlatPullbackLength g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1 mT)
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z})
    (mZ : ℚ) (hmZ : HasFlatPullbackLength g' W.1 Z.1 mZ)
    (hlenA : ((Module.length (A.presheaf.stalk a)
      (A.presheaf.stalk a)).toNat : ℚ) = mT)
    (hlenC : ∀ x : f.fiber a, branch x = Z →
      ((Module.length (C.presheaf.stalk (f.fiberι a x))
        (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ) = mZ)
    (hAdeg : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        genericStabilizerOrder Y' T.1)
    (rT : StackInGroupoids.Hom
          (schemeStack (Spec (CommRingCat.of (A.residueField a)))) T.1.W.toStack)
    (hrTiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (Spec (CommRingCat.of (A.residueField a)))).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
          (rT.vcomp (T.1.W.inclusionOver Y').left)
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)))
    (hrTgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _))
          Set.univ)
    (qT : StackOver.Hom (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        (T.1.W.toStackOver Y'))
    (hqTproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1)
        (closedSubstack_inherits_stack_properties Y' T.1) qT)
    (hqTdense : @Dense (dmFiniteTypeProperStacks.points T.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField, (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)})
    (hqTcomm : Nonempty (((show Z.1.W.toStack.toSchPseudofunctor ⟶
              T.1.W.toStack.toSchPseudofunctor from qT.left) ≫
            (show T.1.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.1.W.inclusionOver Y').left)) ≅
          ((show Z.1.W.toStack.toSchPseudofunctor ⟶
                (StackOver.twoFibreProduct p g).X.toSchPseudofunctor from
              (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) ≫
            (show (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
                Y'.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd p g).left))))
    (J : Scheme.{u}) (ιJ : J ⟶ C)
    (rJ : StackInGroupoids.Hom (schemeStack J) Z.1.W.toStack)
    (hιJ : AlgebraicGeometry.IsClosedImmersion ιJ)
    (hsqJ : IsTwoCartesian rJ (HodgeAtoms.schemeStackMap ιJ)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left rC)
    (RZ : Scheme.{u}) (j : RZ ⟶ f.fiber a)
    (πZ : RZ ⟶ Spec (CommRingCat.of (A.residueField a)))
    (hj : AlgebraicGeometry.IsClosedImmersion j)
    (hπZeq : πZ = j ≫ (f.fiberToSpecResidueField a))
    (hpts : ∀ y : RZ, branch (j.base y) = Z)
    (hsurj : ∀ x : f.fiber a, branch x = Z → ∃ y : RZ, j.base y = x)
    (hlen1 : ∀ y : RZ, ((Module.length (RZ.presheaf.stalk y)
          (RZ.presheaf.stalk y)).toNat : ℚ) = 1)
    (eZ : RZ ≅ Limits.pullback ιJ (f.fiberι a))
    (heZsnd : eZ.hom ≫ Limits.pullback.snd ιJ (f.fiberι a) = j)
    [Fintype (f.fiber a)] :
    ∃ rZ : StackInGroupoids.Hom (schemeStack RZ) Z.1.W.toStack,
      IsTwoCartesian rZ (HodgeAtoms.schemeStackMap j)
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) := by
  classical
  have hpb := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback ιJ (f.fiberι a))
  have hε : IsTwoCartesian (HodgeAtoms.schemeStackMap eZ.hom) (HodgeAtoms.schemeStackMap j)
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd ιJ (f.fiberι a)))
      (HodgeAtoms.schemeStackMap (𝟙 (f.fiber a))) := by
    have hcomm : (HodgeAtoms.schemeStackMap eZ.hom).vcomp
        (HodgeAtoms.schemeStackMap (Limits.pullback.snd ιJ (f.fiberι a))) =
        (HodgeAtoms.schemeStackMap j).vcomp
          (HodgeAtoms.schemeStackMap (𝟙 (f.fiber a))) := by
      rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq,
        ← HodgeAtoms.Stack.schemeStackMap_comp_eq, heZsnd, Category.comp_id]
    refine ⟨{
      isGroupoidValued_source := (schemeStack (Limits.pullback ιJ (f.fiberι a))).isGroupoid
      isGroupoidValued_target := (schemeStack (f.fiber a)).isGroupoid
      isGroupoidValued_base := (schemeStack (f.fiber a)).isGroupoid
      apex := (schemeStack RZ).toSchPseudofunctor
      fst := HodgeAtoms.schemeStackMap eZ.hom
      snd := HodgeAtoms.schemeStackMap j
      comm := eqToIso hcomm
      isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
    have subDisc : ∀ {F : SchemePresheaf.{u}} {b' : Scheme.{u}ᵒᵖ}
        {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b'⟩}
        (p q : x ⟶ y), p = q := by
      intro F b' x y p q
      rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
    have eqOfDiscHom : ∀ {F : SchemePresheaf.{u}} {b' : Scheme.{u}ᵒᵖ}
        {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b'⟩}
        (h : x ⟶ y), x = y := by
      intro F b' x y h
      rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
      cases h with
      | mk h => cases h; rfl
    haveI : ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((HodgeAtoms.schemeStackMap (Limits.pullback.snd ιJ (f.fiberι a))).app ⟨b⟩).toFunctor
        ((HodgeAtoms.schemeStackMap (𝟙 (f.fiber a))).app ⟨b⟩).toFunctor
        ((schemeStack RZ).toSchPseudofunctor.obj ⟨b⟩)).obj
        { fst := ((HodgeAtoms.schemeStackMap eZ.hom).app ⟨b⟩).toFunctor
          snd := ((HodgeAtoms.schemeStackMap j).app ⟨b⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hcomm) ⟨b⟩) }).Faithful :=
      ⟨fun {x y} p q _ => subDisc p q⟩
    haveI : ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((HodgeAtoms.schemeStackMap (Limits.pullback.snd ιJ (f.fiberι a))).app ⟨b⟩).toFunctor
        ((HodgeAtoms.schemeStackMap (𝟙 (f.fiber a))).app ⟨b⟩).toFunctor
        ((schemeStack RZ).toSchPseudofunctor.obj ⟨b⟩)).obj
        { fst := ((HodgeAtoms.schemeStackMap eZ.hom).app ⟨b⟩).toFunctor
          snd := ((HodgeAtoms.schemeStackMap j).app ⟨b⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hcomm) ⟨b⟩) }).Full :=
      ⟨fun {x y} k => by
        rcases x with ⟨⟨u⟩⟩; rcases y with ⟨⟨v⟩⟩
        have h1 : u ≫ eZ.hom = v ≫ eZ.hom :=
          congrArg (fun z => z.down.as) (eqOfDiscHom k.fst)
        have huv : u = v := (cancel_mono eZ.hom).mp h1
        subst huv
        refine ⟨𝟙 _, Limits.CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
    haveI : ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        ((HodgeAtoms.schemeStackMap (Limits.pullback.snd ιJ (f.fiberι a))).app ⟨b⟩).toFunctor
        ((HodgeAtoms.schemeStackMap (𝟙 (f.fiber a))).app ⟨b⟩).toFunctor
        ((schemeStack RZ).toSchPseudofunctor.obj ⟨b⟩)).obj
        { fst := ((HodgeAtoms.schemeStackMap eZ.hom).app ⟨b⟩).toFunctor
          snd := ((HodgeAtoms.schemeStackMap j).app ⟨b⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hcomm) ⟨b⟩) }).EssSurj :=
      ⟨fun c => by
        have hiso : c.fst.down.as ≫ Limits.pullback.snd ιJ (f.fiberι a) =
            c.snd.down.as := by
          have h0 := hom_eq (yoneda.obj (f.fiber a)) c.iso.hom
          simp only [HodgeAtoms.schemeStackMap_def] at h0
          change Pseudofunctor.ofPresheaf.objEquiv b _ =
            Pseudofunctor.ofPresheaf.objEquiv b _ at h0
          have e1 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            (yoneda.map (Limits.pullback.snd ιJ (f.fiberι a))) (X := b) c.fst
          have e2 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            (yoneda.map (𝟙 (f.fiber a))) (X := b) c.snd
          rw [e1, e2] at h0
          exact h0
        have hfst : ((HodgeAtoms.schemeStackMap eZ.hom).app ⟨b⟩).toFunctor.obj
            ⟨⟨c.fst.down.as ≫ eZ.inv⟩⟩ = c.fst := by
          apply ULift.ext
          apply Discrete.ext
          show (c.fst.down.as ≫ eZ.inv) ≫ eZ.hom = c.fst.down.as
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have hsnd : ((HodgeAtoms.schemeStackMap j).app ⟨b⟩).toFunctor.obj
            ⟨⟨c.fst.down.as ≫ eZ.inv⟩⟩ = c.snd := by
          apply ULift.ext
          apply Discrete.ext
          show (c.fst.down.as ≫ eZ.inv) ≫ j = c.snd.down.as
          rw [← heZsnd, ← Category.assoc, Category.assoc c.fst.down.as eZ.inv eZ.hom,
            Iso.inv_hom_id, Category.comp_id]
          exact hiso
        refine ⟨⟨⟨c.fst.down.as ≫ eZ.inv⟩⟩,
          ⟨Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd)
            (by
              have subDisc' : ∀ {x y : (schemeStack (f.fiber a)).toSchPseudofunctor.obj ⟨b⟩}
                  (p q : x ⟶ y), p = q := by
                intro x y p q
                rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
              exact subDisc' _ _)⟩⟩⟩
    exact {}
  have htr : IsTwoCartesian ((HodgeAtoms.schemeStackMap eZ.hom).vcomp
        (HodgeAtoms.schemeStackMap (Limits.pullback.fst ιJ (f.fiberι a))))
      (HodgeAtoms.schemeStackMap j) (HodgeAtoms.schemeStackMap ιJ)
      (HodgeAtoms.schemeStackMap (f.fiberι a)) :=
    isTwoCartesian_paste_left hpb hε rfl (by
      rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, Category.id_comp])
  refine ⟨((HodgeAtoms.schemeStackMap eZ.hom).vcomp
      (HodgeAtoms.schemeStackMap (Limits.pullback.fst ιJ (f.fiberι a)))).vcomp rJ, ?_⟩
  exact isTwoCartesian_paste_left hsqJ htr rfl rfl

end HodgeAtoms.Stack
