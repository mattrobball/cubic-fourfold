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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_generic_point_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
public import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_common_field_point
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
public import HodgeAtoms.Nodes.def.chow.stack_coarse_generic_point_eq_of_iso
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesIsolatedPoint
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImageCounterexamples

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Step of `chart_zpart_closed_rep`: some scheme-fibre point is assigned to
`Z`. The chart assignment `branch` satisfies the essential generic-image
condition `hbranch`: each fibre point maps under `rC` to a generic point of
its assigned reduced inverse-image component (without it an arbitrary
assignment could miss `Z`). Route: `qT` proper gives closed image on stack
points and dense gives surjective, so the generic point of `T` (the point of
`rT`, generic by `hrTgen`) is hit by a field point of `Z`; transport along
`hqTcomm` and `hrTiso` to a point of `X'` over `a` lying in `Z`, then lift
through the 2-Cartesian chart square `hcart` to a point of `C` over `a`; its
fibre point maps to a generic point of its assigned component by `hbranch`,
that generic point lies in `Z`, and maximality of inverse-image components
forces the assigned component to be `Z`. -/
@[blueprint "chart_zpart_closed_rep_nonempty_point"]
theorem cartesianChartZPartClosedRepNonemptyPoint {K : Type u} [Field K]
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
    [Fintype (f.fiber a)] :
    ∃ x : f.fiber a, branch x = Z := by
  classical
  -- Spec κ(a) is an integral scheme (spectrum of a field).
  let κA : Scheme.{u} := Spec (CommRingCat.of (A.residueField a))
  have hκA : AlgebraicGeometry.IsIntegral κA := (affine_isIntegral_iff _).2 inferInstance
  -- Spec of a field has a unique point, so closed = generic.
  have hη : genericPoint κA = IsLocalRing.closedPoint (A.residueField a) :=
    Subsingleton.elim _ _
  -- hrTgen in StackPoints form, as needed by genericChartPullbackGenericPointImage.
  have hgenU :
      closure {StackPoints.ofScheme rT (genericPoint κA)} = Set.univ := by
    rw [hη, ← dmFiniteTypeProperStacks_pointOfScheme rT
      (IsLocalRing.closedPoint (A.residueField a))]
    exact hrTgen
  -- Step 1: proper + dense field-point image ⇒ generic of T is hit by a field point of Z.
  have hhit :
      StackPoints.ofScheme rT (genericPoint κA) ∈
        {y | ∃ a' : StackFieldPoint Z.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨a'.S, a'.isSpecOfField,
              (qT.left.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩)} :=
    genericChartPullbackGenericPointImage Z.1 T.1 qT hqTproper hqTdense κA hκA rT hgenU
  obtain ⟨aZ, haZ⟩ := hhit
  -- Point-trans of aZ along qT, as a scheme-stack map Spec-field → T.
  set rW : StackInGroupoids.Hom (schemeStack aZ.S) T.1.W.toStack :=
    pointTrans T.1.W.toStack.toSchPseudofunctor aZ.S
      ((qT.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x) with hrW
  obtain ⟨y0⟩ : Nonempty aZ.S := by
    obtain ⟨K, hK, ⟨e⟩⟩ := aZ.isSpecOfField
    letI := hK.toField
    exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
  -- The Quot.mk from aZ equals StackPoints.ofScheme rW y0.
  have hrw : StackPoints.ofScheme rW y0 =
      (show dmFiniteTypeProperStacks.points T.1.W.toStack from
        Quot.mk _ ⟨aZ.S, aZ.isSpecOfField,
          (qT.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩) := by
    rw [StackPoints.ofScheme_eq_ofObj, hrW, StackPoints.ofObj_eq_quot_mk,
      ← StackPoints.mk_eq_quot_mk]
    refine StackPoints.sound (StackPoints.rel_iff.mpr ⟨Spec (aZ.S.residueField y0),
      ⟨aZ.S.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      aZ.S.fromSpecResidueField y0, ⟨?_⟩⟩)
    let F := T.1.W.toStack.toSchPseudofunctor
    let eId : ∀ {T' : Scheme.{u}} (z : F.obj ⟨op T'⟩),
        (F.map (𝟙 T').op.toLoc).toFunctor.obj z ≅ z := fun z =>
      ⟨(Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).hom.app z,
        (Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).inv.app z, by simp, by simp⟩
    exact (eId _).trans
      ((F.map (aZ.S.fromSpecResidueField y0).op.toLoc).toFunctor.mapIso (eId _))
  have hEq : StackPoints.ofScheme rT (genericPoint κA) =
      StackPoints.ofScheme rW y0 := by
    rw [hrw]; exact haZ
  -- Common field refinement of rT and rW.
  obtain ⟨L, hL, iκ, jZ, hiκ, hjZ, ⟨hisoT⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint rT rW (genericPoint κA) y0 hEq
  -- Unpack the 2-Cartesian chart square (same style as genericChartPullbackGenericPointLift).
  obtain ⟨⟨_h1, _h2, _h3, apex, fst, snd', comm, hequiv⟩, hapex, hf, hs⟩ := hcart
  subst hapex
  have hfst : fst = rC := eq_of_heq hf
  subst hfst
  have hsnd : snd' = HodgeAtoms.schemeStackMap f := eq_of_heq hs
  subst hsnd
  have hess := (hequiv (op L)).essSurj
  -- X'-object over L: pull back aZ along jZ, then include Z → X'.
  set wL : Z.1.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
    (Z.1.W.toStack.toSchPseudofunctor.map jZ.op.toLoc).toFunctor.obj aZ.x with hwL
  set xL : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor.obj ⟨op L⟩ :=
    (((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.app ⟨op L⟩).toFunctor.obj wL)
    with hxL
  -- A-object over L: L → Spec κ(a) → A.
  set iA : L ⟶ A := iκ ≫ A.fromSpecResidueField a with hiA
  -- Y'-iso at L between snd(xL) and rA(iA), via hqTcomm, hisoT, hrTiso.
  have hisoY : (((StackOver.twoFibreProductSnd p g).left.app ⟨op L⟩).toFunctor.obj xL) ≅
      ((rA.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iA))) := by
    classical
    let eQT := Classical.choice hqTcomm
    let eRT := Classical.choice hrTiso
    -- qT(wL) ≅ rW(jZ) by naturality of qT along jZ.
    have hqTnat : (qT.left.app ⟨op L⟩).toFunctor.obj wL ≅
        (rW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jZ)) :=
      (qT.left.naturalityObjIso jZ.op.toLoc aZ.x).trans
        (by
          rw [hrW]
          exact Iso.refl _)
    -- Transport hisoT to T.incl after relating qT(wL) to rW(jZ).
    have hT :
        (((T.1.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj
            ((qT.left.app ⟨op L⟩).toFunctor.obj wL)) ≅
          (((T.1.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj
            ((rT.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iκ)))) :=
      ((T.1.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.mapIso
        (hqTnat.trans hisoT.symm)
    -- eQT: (qT ≫ T.incl) ≅ (Z.incl ≫ snd) ⇒ snd(xL) ≅ T.incl(qT(wL)).
    let eQTapp := Classical.choice (strongTrans_iso_app_obj eQT wL)
    -- eRT: (rT ≫ T.incl) ≅ (schemeStackMap(fromSpecResidueField) ≫ rA).
    let eRTapp := Classical.choice
      (strongTrans_iso_app_obj eRT (ULift.up (Discrete.mk iκ)))
    -- Identify schemeStackMap(fromSpecResidueField)(iκ) with iA.
    have hiAobj :
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk iκ)) =
          ULift.up (Discrete.mk iA) := by
      simp only [hiA]
      rfl
    -- Assemble: snd(xL) ≅ T.incl(qT(wL)) ≅ T.incl(rT(iκ)) ≅ rA(iA).
    refine (eQTapp.symm.trans hT).trans (eRTapp.trans ?_)
    -- (schemeStackMap ≫ rA).app(iκ) = rA.app(schemeStackMap.app(iκ)) = rA.app(iA).
    change (rA.app ⟨op L⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk iκ))) ≅
      (rA.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iA))
    rw [hiAobj]
  obtain ⟨cL, ⟨e⟩⟩ := hess.mem_essImage
    { fst := xL
      snd := ULift.up (Discrete.mk iA)
      iso := hisoY }
  set ℓ : L ⟶ C := cL.down.as with hℓdef
  have hℓ : ℓ ≫ f = iA := Discrete.eq_of_hom e.hom.snd
  obtain ⟨l0⟩ : Nonempty L := by
    obtain ⟨K, hK, ⟨eL⟩⟩ := hL
    letI := hK.toField
    exact ⟨eL.inv (IsLocalRing.closedPoint K)⟩
  -- Point of C over a, as a fibre point.
  have hbase : f.base (ℓ l0) = a := by
    have : (ℓ ≫ f) l0 = iA l0 := by rw [hℓ]
    have hiAl0 : iA l0 = a := by
      rw [hiA, Scheme.Hom.comp_apply, hiκ l0, hη]
      exact Scheme.fromSpecResidueField_apply _ _
    exact this.symm ▸ hiAl0
  set xFib : f.fiber a := (Stacks.AlgebraicGeometry.Scheme.Hom.asFiberAt f) (ℓ l0) a hbase with hxFib
  have hι : f.fiberι a xFib = ℓ l0 := by
    rw [hxFib]
    exact Stacks.AlgebraicGeometry.Scheme.Hom.fiberι_asFiberAt f (ℓ l0) a hbase
  -- hbranch: rC-image of xFib is a scheme-witnessed generic of branch(xFib).
  have hgenBr := hbranch xFib
  -- The lift identifies that image with the X'-image of aZ (in Z), so the generic
  -- of branch(xFib) lies in the closed substack Z; maximality of inverse-image
  -- components forces branch(xFib) = Z.
  refine ⟨xFib, ?_⟩
  -- After `subst hfst`, the chart map is named `fst` (= original rC).
  -- Iso of X'-objects at L: fst(ℓ) ≅ xL from the categorical-pullback lift.
  have hisoX :
      ((fst.app ⟨op L⟩).toFunctor.obj cL) ≅ xL :=
    ⟨e.hom.fst, e.inv.fst, by
      change e.hom.fst ≫ e.inv.fst = 𝟙 _
      have h := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
      simp [h], by
      change e.inv.fst ≫ e.hom.fst = 𝟙 _
      have h := congrArg CategoricalPullback.Hom.fst e.inv_hom_id
      simp [h]⟩
  -- ofScheme fst (ℓ l0) = ofObj xL l0, via ofObj_app_schemeMap and the iso.
  have hptEq :
      StackPoints.ofScheme fst (ℓ l0) = StackPoints.ofObj xL l0 := by
    have hcL : cL = ULift.up (Discrete.mk ℓ) := by
      apply ULift.ext
      apply Discrete.ext
      exact hℓdef.symm
    have h1 : StackPoints.ofObj ((fst.app ⟨op L⟩).toFunctor.obj cL) l0 =
        StackPoints.ofScheme fst (ℓ l0) := by
      rw [hcL]
      exact StackPoints.ofObj_app_schemeMap fst ℓ l0
    rw [← h1]
    exact coarseGenericPoint_eq_of_iso _ _ hisoX l0
  -- ofObj xL l0 lies in the point-image of Z (xL = Z.incl(wL)).
  have hxLrange : StackPoints.ofObj xL l0 ∈ Set.range Z.1.W.pointsMap := by
    let rZL : StackInGroupoids.Hom (schemeStack L) Z.1.W.toStack :=
      pointTrans Z.1.W.toStack.toSchPseudofunctor L wL
    have hMap :
        Z.1.W.pointsMap (StackPoints.ofScheme rZL l0) =
          StackPoints.ofScheme
            (rZL.vcomp (ClosedSubstack.inclusionOver
              (StackOver.twoFibreProduct p g) Z.1.W).left) l0 :=
      ClosedSubstack.pointsMap_ofScheme (StackOver.twoFibreProduct p g) Z.1.W L rZL l0
    have hIncl :
        StackPoints.ofScheme
            (rZL.vcomp (ClosedSubstack.inclusionOver
              (StackOver.twoFibreProduct p g) Z.1.W).left) l0 =
          StackPoints.ofObj xL l0 := by
      rw [StackPoints.ofScheme_eq_ofObj]
      apply coarseGenericPoint_eq_of_iso
      -- (rZL ≫ incl).app(id) ≅ incl.app(wL) = xL
      dsimp [xL, hxL, rZL]
      refine ((ClosedSubstack.inclusionOver
          (StackOver.twoFibreProduct p g) Z.1.W).left.app ⟨op L⟩).toFunctor.mapIso ?_
      exact (Cat.Hom.toNatIso
        (Z.1.W.toStack.toSchPseudofunctor.mapId ⟨op L⟩)).app wL
    refine ⟨StackPoints.ofScheme rZL l0, ?_⟩
    rw [hMap, hIncl]
  -- Generic of branch(xFib) equals ofScheme fst (fiberι), hence lies in range Z.
  have hyInZ :
      dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C fst
          (f.fiberι a xFib) ∈ Set.range Z.1.W.pointsMap := by
    rw [hι, dmFiniteTypeProperStacks_pointOfScheme, hptEq]
    exact hxLrange
  -- Maximality: both are inverse-image components, generic of branch is in Z.
  have hEqBr : (branch xFib).1 = Z.1 :=
    inverseImageComponent_eq_of_generic_in g' W.1 (branch xFib).1 Z.1
      (branch xFib).2 Z.2
      (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C fst
        (f.fiberι a xFib))
      hgenBr hyInZ
  exact Subtype.ext hEqBr

end HodgeAtoms.Stack
