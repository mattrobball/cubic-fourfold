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
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesIsolatedPoint
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImageCounterexamples
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_fiber_ident
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.cartesian_fiber_rep
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_transport_second
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Step of `chart_zpart_closed_rep`: the reduced closed part `RZ` of the
scheme fibre over `a` represents the fibre of the composite
`Z -> X' -> Y'` at the residue-field point of `a`. Route: the closed
substack `Z` pulled back along the chart map from the scheme fibre is a
closed subscheme `J` (closed-substack descent to schemes); pasting the
2-Cartesian chart square with the inclusion of `Z` identifies the stack
fibre with `J`; `J` is reduced because its local length at a point over
`Z` is the chart length `mZ` (hlenC) divided by the generic flat-pullback
length along `Z` (hmZ), i.e. `1`, so `J` is the reduced closed subscheme
on its support, whose points are the fibre points over `Z` by `hbranch`;
transport along `hcart` gives the `SpaceRep` with base map `piZ`. -/
@[blueprint "chart_zpart_closed_rep_space_rep"]
theorem cartesianChartZPartClosedRepSpaceRep {K : Type u} [Field K]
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
    (RZ : Scheme.{u}) (j : RZ ⟶ f.fiber a)
    (πZ : RZ ⟶ Spec (CommRingCat.of (A.residueField a)))
    (hj : AlgebraicGeometry.IsClosedImmersion j)
    (hπZeq : πZ = j ≫ (f.fiberToSpecResidueField a))
    (hpts : ∀ y : RZ, branch (j.base y) = Z)
    (hsurj : ∀ x : f.fiber a, branch x = Z → ∃ y : RZ, j.base y = x)
    (hlen1 : ∀ y : RZ, ((Module.length (RZ.presheaf.stalk y)
          (RZ.presheaf.stalk y)).toNat : ℚ) = 1)
    [Fintype (f.fiber a)] :
    ∃ (R : SpaceRep
        ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
          (StackOver.twoFibreProductSnd p g).left)
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA))
      (e : yoneda.obj RZ ≅ R.space), yoneda.preimage (e.hom ≫ R.toBase) = πZ := by
  classical
  obtain ⟨J, ιJ, rJ, hιJ, hsqJ⟩ := closedSubstackInverseImageSchemeRep Z.1.W C rC
  obtain ⟨eZ, heZsnd⟩ := cartesianChartZPartClosedRepFiberIdent hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
    hlenA hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm J ιJ rJ hιJ hsqJ
    RZ j πZ hj hπZeq hpts hsurj hlen1
  obtain ⟨rZ, hsqZ⟩ := cartesianChartZPartClosedRepSquare hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
    hlenA hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm J ιJ rJ hιJ hsqJ
    RZ j πZ hj hπZeq hpts hsurj hlen1 eZ heZsnd
  have hfib : IsTwoCartesian ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)
      (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
      (StackOver.twoFibreProductSnd p g).left
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) :=
    isTwoCartesian_paste_left hcart
      (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback f (A.fromSpecResidueField a)))
      rfl rfl
  have hpaste : IsTwoCartesian ((HodgeAtoms.schemeStackMap j).vcomp
        (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))) rZ
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hfib) (isTwoCartesian_swap hsqZ) rfl rfl
  have hfin := isTwoCartesian_swap hpaste
  have hleft : (HodgeAtoms.schemeStackMap j).vcomp
      (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)) =
      HodgeAtoms.schemeStackMap πZ := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, ← hπZeq]
  rw [hleft] at hfin
  obtain ⟨R, e, he⟩ := twoCartesian_schemePullback_rep hfin
    (𝟙 (Spec (CommRingCat.of (A.residueField a))))
  have hassoc : ∀ {P Q R' S : StackInGroupoids.{u}}
      (a1 : StackInGroupoids.Hom P Q) (b1 : StackInGroupoids.Hom Q R')
      (c1 : StackInGroupoids.Hom R' S),
      (a1.vcomp b1).vcomp c1 = a1.vcomp (b1.vcomp c1) := by
    intro P Q R' S a1 b1 c1
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    simp
  have ht1 : (HodgeAtoms.schemeStackMap (𝟙 (Spec (CommRingCat.of (A.residueField a))))).vcomp
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
      (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA := by
    rw [← hassoc, ← HodgeAtoms.Stack.schemeStackMap_comp_eq, Category.id_comp]
  let isoPB : Limits.pullback πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))) ≅ RZ :=
    asIso (Limits.pullback.fst πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))))
  obtain ⟨R', σ, hσ⟩ := spaceRep_transport_second (eqToIso ht1) R
  refine ⟨R', yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm, ?_⟩
  have h2 : (yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase =
      yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase := by
    calc (yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase
        = yoneda.map isoPB.inv ≫ e.hom ≫ σ.inv ≫ R'.toBase := by
          rw [Iso.trans_hom, Iso.trans_hom, yoneda.mapIso_hom, Iso.symm_hom isoPB,
            Iso.symm_hom σ]
          simp only [Category.assoc]
      _ = yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase := by
          rw [← hσ]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  have hpre : yoneda.preimage (yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase) =
      isoPB.inv ≫ yoneda.preimage (e.hom ≫ R.toBase) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage]
  have h2pb : Limits.pullback.snd πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))) =
      Limits.pullback.fst πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))) ≫ πZ := by
    rw [← Category.comp_id (Limits.pullback.snd πZ
      (𝟙 (Spec (CommRingCat.of (A.residueField a))))), ← Limits.pullback.condition]
  have h1 : isoPB.inv ≫ Limits.pullback.fst πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))) =
      𝟙 _ := by
    have h := isoPB.inv_hom_id
    rwa [asIso_hom] at h
  calc yoneda.preimage ((yoneda.mapIso isoPB.symm ≪≫ e ≪≫ σ.symm).hom ≫ R'.toBase)
      = yoneda.preimage (yoneda.map isoPB.inv ≫ e.hom ≫ R.toBase) :=
        congrArg yoneda.preimage h2
    _ = isoPB.inv ≫ Limits.pullback.snd πZ (𝟙 (Spec (CommRingCat.of (A.residueField a)))) := by
        rw [hpre, he]
    _ = πZ := by
        rw [h2pb, ← Category.assoc, h1, Category.id_comp]
end HodgeAtoms.Stack
