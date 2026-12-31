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
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_zpart_closed_rep_fiber_length_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_base_eq_of_isTwoCartesian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The closed part `RZ` of the chart fibre is the fibre part of the
scheme-theoretic inverse image `J` of `Z` in `C`: both are closed subschemes
of the scheme fibre `f.fiber a` with the same support, namely the fibre
points assigned to `Z`. Route: a fibre point lies in `J` exactly when its
image under `rC` lies in `Z`; by `hbranch` that image is the generic point
of its assigned component, which lies in the closed substack `Z` exactly
when the component is `Z` (maximality of inverse-image components), so the
supports agree by `hpts`/`hsurj`. Both subschemes are reduced of local
length `1`: for `RZ` this is `hlen1`, and for the fibre part of `J` the
stalk is the function field of `Z` over `T` base-changed to `kappa(a)` and
localised, a field because the chart degree hypothesis `hAdeg` excludes
inseparable residue-field growth and the generic lengths `hmZ`/`hmT`
together with `hlenC`/`hlenA` give local length
`mZ / mZ = 1` by the flat length formula. Closed subschemes of the discrete
fibre with the same support and field stalks coincide. Step of
`chart_zpart_closed_rep_space_rep`. -/
@[blueprint "chart_zpart_closed_rep_fiber_ident"]
theorem cartesianChartZPartClosedRepFiberIdent {K : Type u} [Field K]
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
    [Fintype (f.fiber a)] :
    ∃ (eZ : RZ ≅ Limits.pullback ιJ (f.fiberι a)),
      eZ.hom ≫ Limits.pullback.snd ιJ (f.fiberι a) = j := by
  classical
  haveI : AlgebraicGeometry.IsClosedImmersion ιJ := hιJ
  haveI : AlgebraicGeometry.IsClosedImmersion j := hj
  -- Support of `J` in the fibre: a fibre point lies over `J` exactly when it
  -- is assigned to `Z`.
  have hF : ∀ (w : J) (x : f.fiber a), ιJ.base w = (f.fiberι a).base x →
      branch x = Z := by
    intro w x hwx
    obtain ⟨e⟩ := hsqJ.twoCell
    have hy : dmFiniteTypeProperStacks.pointOfScheme
        (StackOver.twoFibreProduct p g).X C rC ((f.fiberι a).base x) =
        Z.1.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack J rJ w) := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
        ← hwx, ClosedSubstack.pointsMap_ofScheme]
      have hmod := StackPoints.ofScheme_eq_of_modification
        (f := rJ.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left)
        (g := (HodgeAtoms.schemeStackMap ιJ).vcomp rC) e.hom.as w
      rw [hmod, HodgeAtoms.schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp rC ιJ w).symm
    have hmem : dmFiniteTypeProperStacks.pointOfScheme
        (StackOver.twoFibreProduct p g).X C rC ((f.fiberι a).base x) ∈
        Set.range Z.1.W.pointsMap := ⟨_, hy.symm⟩
    have heq := inverseImageComponent_eq_of_generic_in g' W.1 (branch x).1 Z.1
      (branch x).2 Z.2 _ (hbranch x) hmem
    exact Subtype.ext heq
  have hB : ∀ x : f.fiber a, branch x = Z →
      ∃ w : J, ιJ.base w = (f.fiberι a).base x := by
    intro x hx
    have hgen := hbranch x
    rw [hx] at hgen
    obtain ⟨T, t, z, -, hzeq⟩ := hgen
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme] at hzeq
    obtain ⟨L, hL, aT, aC, -, haC, ⟨α⟩⟩ := pointedEtaleChartRefinementCommonFieldPoint
      (t.vcomp (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left) rC z
      ((f.fiberι a).base x) hzeq
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    exact exists_base_eq_of_isTwoCartesian ιJ rJ
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left rC hsqJ t aT aC l
      ((f.fiberι a).base x) (haC l) α
  have hredRZ : AlgebraicGeometry.IsReduced RZ := by
    haveI : ∀ y : RZ, _root_.IsReduced (RZ.presheaf.stalk y) := by
      intro y
      have hy := hlen1 y
      have hne : Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y) ≠ ⊤ := by
        intro hh
        rw [hh] at hy
        simp at hy
      have h1 : Module.length (RZ.presheaf.stalk y) (RZ.presheaf.stalk y) = 1 := by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
        have h2 : n = 1 := by
          have h : ((n : ℚ)) = 1 := by
            rw [← hn] at hy
            simpa using hy
          exact_mod_cast h
        rw [← hn, h2]
        rfl
      have hsimple : IsSimpleModule (RZ.presheaf.stalk y) (RZ.presheaf.stalk y) :=
        Module.length_eq_one_iff.mp h1
      have hnil : nilradical (RZ.presheaf.stalk y) = ⊥ := by
        rcases eq_bot_or_eq_top (nilradical (RZ.presheaf.stalk y)) with
          h | h
        · exact h
        · exfalso
          have h10 : (1 : RZ.presheaf.stalk y) ∈ nilradical (RZ.presheaf.stalk y) := by
            rw [h]
            exact Submodule.mem_top
          rw [mem_nilradical] at h10
          obtain ⟨n, hn⟩ := h10
          have : (1 : RZ.presheaf.stalk y) = 0 := by
            have h1n := hn
            rw [one_pow] at h1n
            exact h1n
          exact one_ne_zero this
      exact nilradical_eq_bot_iff.mp hnil
    exact AlgebraicGeometry.isReduced_of_isReduced_stalk RZ
  haveI : AlgebraicGeometry.IsReduced RZ := hredRZ
  -- The pullback is reduced: its stalks have length `1`.
  have hlenP := cartesianChartZPartClosedRepFiberLengthOne hX hY hY' p hp g hg g' hg'proj hg'
    hX' hp' k l W hV T hT A C a f hf hfl branch rA rC ha hbranch hcomm hcart mT hmT Z mZ hmZ
    hlenA hlenC hAdeg rT hrTiso hrTgen qT hqTproper hqTdense hqTcomm J ιJ rJ hιJ hsqJ
    RZ j πZ hj hπZeq hpts hsurj hlen1
  have hredP : AlgebraicGeometry.IsReduced (Limits.pullback ιJ (f.fiberι a)) := by
    haveI : ∀ p : ↥(Limits.pullback ιJ (f.fiberι a)),
        _root_.IsReduced ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) := by
      intro p
      have hy := hlenP p
      have hne : Module.length ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)
          ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) ≠ ⊤ := by
        intro hh
        rw [hh] at hy
        simp at hy
      have h1 : Module.length ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)
          ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) = 1 := by
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
        have h2 : n = 1 := by
          have h : ((n : ℚ)) = 1 := by
            rw [← hn] at hy
            simpa using hy
          exact_mod_cast h
        rw [← hn, h2]
        rfl
      have hsimple : IsSimpleModule ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)
          ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) :=
        Module.length_eq_one_iff.mp h1
      have hnil : nilradical ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) = ⊥ := by
        rcases eq_bot_or_eq_top
            (nilradical ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)) with
          h | h
        · exact h
        · exfalso
          have h10 : (1 : (Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) ∈
              nilradical ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) := by
            rw [h]
            exact Submodule.mem_top
          rw [mem_nilradical] at h10
          obtain ⟨n, hn⟩ := h10
          have : (1 : (Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p) = 0 := by
            have h1n := hn
            rw [one_pow] at h1n
            exact h1n
          exact one_ne_zero this
      exact nilradical_eq_bot_iff.mp hnil
    exact AlgebraicGeometry.isReduced_of_isReduced_stalk _
  haveI : AlgebraicGeometry.IsReduced (Limits.pullback ιJ (f.fiberι a)) := hredP
  -- The two lifts between `RZ` and the pullback.
  obtain ⟨liftRZJ, hliftRZJ⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion ιJ
    (j ≫ f.fiberι a) (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨w, hw⟩ := hB (j.base y) (hpts y)
      exact ⟨w, by rw [Scheme.Hom.comp_apply]; exact hw⟩)
  obtain ⟨ψ, hψ⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion j
    (Limits.pullback.snd ιJ (f.fiberι a)) (by
      rintro _ ⟨p, rfl⟩
      have hwx : ιJ.base ((Limits.pullback.fst ιJ (f.fiberι a)).base p) =
          (f.fiberι a).base ((Limits.pullback.snd ιJ (f.fiberι a)).base p) := by
        have h := congrArg (fun g : (Limits.pullback ιJ (f.fiberι a)) ⟶ C => g.base p)
          (Limits.pullback.condition (f := ιJ) (g := f.fiberι a))
        simpa using h
      obtain ⟨y, hy⟩ := hsurj _ (hF _ _ hwx)
      exact ⟨y, hy⟩)
  let φ : RZ ⟶ Limits.pullback ιJ (f.fiberι a) :=
    Limits.pullback.lift liftRZJ j hliftRZJ
  have hφfst : φ ≫ Limits.pullback.fst ιJ (f.fiberι a) = liftRZJ :=
    Limits.pullback.lift_fst liftRZJ j hliftRZJ
  have hφsnd : φ ≫ Limits.pullback.snd ιJ (f.fiberι a) = j :=
    Limits.pullback.lift_snd liftRZJ j hliftRZJ
  have hhom : φ ≫ ψ = 𝟙 RZ := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hψ, hφsnd, Category.id_comp]
  have hinv : ψ ≫ φ = 𝟙 (Limits.pullback ιJ (f.fiberι a)) := by
    have step1 : (ψ ≫ φ) ≫ Limits.pullback.fst ιJ (f.fiberι a) = ψ ≫ liftRZJ := by
      rw [Category.assoc, hφfst]
    apply Limits.pullback.hom_ext
    · apply (cancel_mono ιJ).mp
      calc ((ψ ≫ φ) ≫ Limits.pullback.fst ιJ (f.fiberι a)) ≫ ιJ
          = (ψ ≫ liftRZJ) ≫ ιJ := by rw [step1]
        _ = ψ ≫ (j ≫ f.fiberι a) := by rw [Category.assoc, hliftRZJ]
        _ = (ψ ≫ j) ≫ f.fiberι a := (Category.assoc ψ j (f.fiberι a)).symm
        _ = Limits.pullback.snd ιJ (f.fiberι a) ≫ f.fiberι a := by rw [hψ]
        _ = Limits.pullback.fst ιJ (f.fiberι a) ≫ ιJ :=
            (Limits.pullback.condition (f := ιJ) (g := f.fiberι a)).symm
        _ = 𝟙 (Limits.pullback ιJ (f.fiberι a)) ≫
            Limits.pullback.fst ιJ (f.fiberι a) ≫ ιJ := by rw [Category.id_comp]
    · calc (ψ ≫ φ) ≫ Limits.pullback.snd ιJ (f.fiberι a)
          = ψ ≫ j := by rw [Category.assoc, hφsnd]
        _ = Limits.pullback.snd ιJ (f.fiberι a) := hψ
        _ = 𝟙 (Limits.pullback ιJ (f.fiberι a)) ≫
            Limits.pullback.snd ιJ (f.fiberι a) := by rw [Category.id_comp]
  exact ⟨⟨φ, ψ, hhom, hinv⟩, hφsnd⟩

end HodgeAtoms.Stack
