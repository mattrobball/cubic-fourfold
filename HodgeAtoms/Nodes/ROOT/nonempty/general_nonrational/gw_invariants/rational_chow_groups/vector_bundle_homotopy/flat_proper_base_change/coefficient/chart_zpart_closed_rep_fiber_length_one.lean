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
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceExistence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_point_aut_card_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.OverField
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.FibreGeneralization
import StacksFrontier.RingTheory.GeometricallyReduced.SeparableBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalk
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.HenselianCollapse
import StacksFrontier.AlgebraicGeometry.Etale.NeighborhoodStalkFiber
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import TauCeti.RingTheory.Localization.Reduced
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Artinian.Ring

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

private theorem isTwoCartesian_of_postcomp_fullyFaithful
    {A B C D E : StackInGroupoids.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (ι : StackInGroupoids.Hom D E)
    (right' : StackInGroupoids.Hom B E) (bottom' : StackInGroupoids.Hom C E)
    (hFF : ∀ t : LocallyDiscrete Scheme.{u}ᵒᵖ, Functor.FullyFaithful (ι.app t).toFunctor)
    (eqR : (show B.toSchPseudofunctor ⟶ E.toSchPseudofunctor from right.vcomp ι) ≅
      (show B.toSchPseudofunctor ⟶ E.toSchPseudofunctor from right'))
    (eqB : (show C.toSchPseudofunctor ⟶ E.toSchPseudofunctor from bottom.vcomp ι) ≅
      (show C.toSchPseudofunctor ⟶ E.toSchPseudofunctor from bottom'))
    (hsq : IsTwoCartesian top left right' bottom') :
    IsTwoCartesian top left right bottom := by
  classical
  obtain ⟨⟨_, _, _, Q, k, l, β, hβ⟩, hQ, hk, hl⟩ := hsq
  change Q = A.toSchPseudofunctor at hQ
  subst Q
  change HEq k top at hk
  change HEq l left at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  let cellY : @Iso (A.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((top.vcomp right).vcomp ι)
      ((left.vcomp bottom).vcomp ι) :=
    Pseudofunctor.StrongTrans.associator top right ι ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) top eqR ≪≫
      β ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) left eqB.symm ≪≫
      (Pseudofunctor.StrongTrans.associator left bottom ι).symm
  let compIso (t : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((top.vcomp right).app t).toFunctor ≅ ((left.vcomp bottom).app t).toFunctor :=
    NatIso.ofComponents
      (fun x => (hFF t).preimageIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellY t)).app x))
      (fun {x y} f => (hFF t).map_injective (by
        have hnat :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellY t)).hom.naturality f
        rw [Functor.map_comp, Functor.map_comp]
        exact (congrArg₂ (· ≫ ·) rfl ((hFF t).map_preimage _)).trans
          (hnat.trans (congrArg₂ (· ≫ ·) ((hFF t).map_preimage _).symm rfl))))
  have hcomp_app (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (z) :
      (ι.app t).toFunctor.map ((compIso t).hom.app z) =
        (cellY.hom.as.app t).toNatTrans.app z := by
    dsimp only [compIso, NatIso.ofComponents_hom_app]
    erw [(hFF t).map_preimage]
    rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  let α : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (top.vcomp right) (left.vcomp bottom) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun t => Cat.Hom.isoMk (compIso t))
      (fun {t₁ t₂} φ => by
        ext x
        apply (hFF t₂).map_injective
        have hnat := congrArg (fun η => η.toNatTrans.app x) (cellY.hom.as.naturality φ)
        -- Unfold the naturality of `vcomp` on `ι` and cancel `ι.naturality φ` on the right.
        have hι := (ι.naturality φ).hom.toNatTrans.naturality ((compIso t₁).hom.app x)
        have hnat' : (cellY.hom.as.app t₂).toNatTrans.app ((A.toSchPseudofunctor.map φ).toFunctor.obj x) ≫
            (ι.app t₂).toFunctor.map (((left.vcomp bottom).naturality φ).hom.toNatTrans.app x) ≫
            (ι.naturality φ).hom.toNatTrans.app (((left.vcomp bottom).app t₁).toFunctor.obj x) =
          (ι.app t₂).toFunctor.map (((top.vcomp right).naturality φ).hom.toNatTrans.app x) ≫
            (ι.naturality φ).hom.toNatTrans.app (((top.vcomp right).app t₁).toFunctor.obj x) ≫
            (E.toSchPseudofunctor.map φ).toFunctor.map ((cellY.hom.as.app t₁).toNatTrans.app x) := by
          change (cellY.hom.as.app t₂).toNatTrans.app ((A.toSchPseudofunctor.map φ).toFunctor.obj x) ≫
              (𝟙 _ ≫ (ι.app t₂).toFunctor.map (((left.vcomp bottom).naturality φ).hom.toNatTrans.app x) ≫
                𝟙 _ ≫ (ι.naturality φ).hom.toNatTrans.app (((left.vcomp bottom).app t₁).toFunctor.obj x) ≫
                𝟙 _) =
            (𝟙 _ ≫ (ι.app t₂).toFunctor.map (((top.vcomp right).naturality φ).hom.toNatTrans.app x) ≫
                𝟙 _ ≫ (ι.naturality φ).hom.toNatTrans.app (((top.vcomp right).app t₁).toFunctor.obj x) ≫
                𝟙 _) ≫
              (E.toSchPseudofunctor.map φ).toFunctor.map ((cellY.hom.as.app t₁).toNatTrans.app x) at hnat
          simpa only [Category.id_comp, Category.comp_id, Category.assoc] using hnat
        apply (cancel_mono ((ι.naturality φ).hom.toNatTrans.app
          (((left.vcomp bottom).app t₁).toFunctor.obj x))).mp
        have step1 : (ι.app t₂).toFunctor.map
              ((compIso t₂).hom.app ((A.toSchPseudofunctor.map φ).toFunctor.obj x) ≫
                ((left.vcomp bottom).naturality φ).hom.toNatTrans.app x) ≫
              (ι.naturality φ).hom.toNatTrans.app (((left.vcomp bottom).app t₁).toFunctor.obj x) =
            (cellY.hom.as.app t₂).toNatTrans.app ((A.toSchPseudofunctor.map φ).toFunctor.obj x) ≫
              (ι.app t₂).toFunctor.map (((left.vcomp bottom).naturality φ).hom.toNatTrans.app x) ≫
              (ι.naturality φ).hom.toNatTrans.app (((left.vcomp bottom).app t₁).toFunctor.obj x) := by
          rw [Functor.map_comp, hcomp_app]
          exact Category.assoc _ _ _
        have step2 : (ι.app t₂).toFunctor.map (((top.vcomp right).naturality φ).hom.toNatTrans.app x) ≫
              (ι.naturality φ).hom.toNatTrans.app (((top.vcomp right).app t₁).toFunctor.obj x) ≫
              (E.toSchPseudofunctor.map φ).toFunctor.map ((cellY.hom.as.app t₁).toNatTrans.app x) =
            (ι.app t₂).toFunctor.map (((top.vcomp right).naturality φ).hom.toNatTrans.app x) ≫
              (ι.app t₂).toFunctor.map ((D.toSchPseudofunctor.map φ).toFunctor.map ((compIso t₁).hom.app x)) ≫
              (ι.naturality φ).hom.toNatTrans.app (((left.vcomp bottom).app t₁).toFunctor.obj x) := by
          rw [← hcomp_app]
          exact congrArg _ hι.symm
        exact step1.trans (hnat'.trans (step2.trans (by
          rw [← Category.assoc, ← Functor.map_comp]; rfl))))
  refine ⟨{ isGroupoidValued_source := B.isGroupoid
            isGroupoidValued_target := D.isGroupoid
            isGroupoidValued_base := C.isGroupoid
            apex := A.toSchPseudofunctor
            fst := top
            snd := left
            comm := α
            isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  let a1 := (top.app t).toFunctor
  let u1 := (left.app t).toFunctor
  let p1 := (right.app t).toFunctor
  let b1 := (bottom.app t).toFunctor
  let p2 := (right'.app t).toFunctor
  let b2 := (bottom'.app t).toFunctor
  let αt : a1 ⋙ p1 ≅ u1 ⋙ b1 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α t)
  let βt : a1 ⋙ p2 ≅ u1 ⋙ b2 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let ip : p1 ⋙ (ι.app t).toFunctor ≅ p2 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqR t)
  let ib : b1 ⋙ (ι.app t).toFunctor ≅ b2 := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eqB t)
  have : (ι.app t).toFunctor.Full := (hFF t).full
  have : (ι.app t).toFunctor.Faithful := (hFF t).faithful
  have hcomp : ∀ x, βt.hom.app x =
      ip.inv.app (a1.obj x) ≫ (ι.app t).toFunctor.map (αt.hom.app x) ≫
        ib.hom.app (u1.obj x) ≫ 𝟙 (b2.obj (u1.obj x)) := by
    intro x
    rw [Category.comp_id]
    have hαx : (ι.app t).toFunctor.map (αt.hom.app x) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellY t)).hom.app x := by
      rw [show αt.hom.app x = (compIso t).hom.app x by
        dsimp only [αt, α]
        erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]; rfl]
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact hcomp_app t x
    rw [hαx]
    have hcell : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellY t)).hom.app x =
        ip.hom.app (a1.obj x) ≫ βt.hom.app x ≫ ib.inv.app (u1.obj x) := by
      erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      change (𝟙 _ ≫ (eqR.hom.as.app t).toNatTrans.app (a1.obj x) ≫
          (β.hom.as.app t).toNatTrans.app x ≫
          (eqB.inv.as.app t).toNatTrans.app (u1.obj x) ≫ 𝟙 _) = _
      erw [Category.id_comp, Category.comp_id]
      erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    rw [hcell]
    simp [Category.assoc]
  have htransfer :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_iff_of_transfer
      a1 u1 p1 b1 αt u1 p2 b2 βt (𝟭 _) (ι.app t).toFunctor
      (Iso.refl _) ip ib.symm (by
        intro x
        simpa [Functor.map_id] using hcomp x)
  exact htransfer.mpr (hβ b)

private theorem isMax_of_isFinite_over_field {k : Type u} [Field k] {S : Scheme.{u}}
    (g : S ⟶ Spec (CommRingCat.of k)) [IsFinite g] (x : S) : IsMax x := by
  have : IsAffine S := isAffine_of_isAffineHom g
  let _ : Algebra k Γ(S, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop).hom.toAlgebra
  have : Module.Finite k Γ(S, ⊤) := by
    have hfTop : g.appTop.hom.Finite :=
      IsFinite.finite_app g ⊤ (isAffineOpen_top _)
    have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective
    exact RingHom.Finite.comp hfTop hiso
  have : IsArtinianRing Γ(S, ⊤) := IsArtinianRing.of_finite k Γ(S, ⊤)
  intro q hq
  have hspec : q ⤳ x := AlgebraicGeometry.Scheme.le_iff_specializes.mp hq
  have hmap : S.isoSpec.hom.base q ⤳ S.isoSpec.hom.base x :=
    hspec.map S.isoSpec.hom.continuous
  have hle : (S.isoSpec.hom.base q).asIdeal ≤ (S.isoSpec.hom.base x).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr hmap
  have hmax : (S.isoSpec.hom.base q).asIdeal.IsMaximal :=
    IsArtinianRing.isMaximal_of_isPrime _
  have heq : S.isoSpec.hom.base q = S.isoSpec.hom.base x :=
    PrimeSpectrum.ext (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle)
  have hqx : q = x := by
    have hinj : Function.Injective S.isoSpec.hom.base := by
      intro a b hab
      have := congrArg S.isoSpec.inv.base hab
      simpa [← Scheme.Hom.comp_apply] using this
    exact hinj heq
  rw [hqx]

private lemma comp_assoc_inv_cancel {C : Type*} [Category C]
    {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) (m : e ⟶ d)
    (hkm : k ≫ m = 𝟙 d) :
    ((f ≫ g ≫ h ≫ k) ≫ m) = f ≫ g ≫ h := by
  rw [Category.assoc, Category.assoc, Category.assoc, hkm, Category.comp_id]

private noncomputable def buildP2ToRF
    {Z T : StackInGroupoids.{u}}
    (qT : StackInGroupoids.Hom Z T)
    {S UT P WZ : Scheme.{u}}
    (uT : StackInGroupoids.Hom (schemeStack UT) T)
    (rT : StackInGroupoids.Hom (schemeStack S) T)
    (rPZ : StackInGroupoids.Hom (schemeStack P) Z)
    (toSpec : P ⟶ S)
    (αT : (show (schemeStack P).toSchPseudofunctor ⟶ T.toSchPseudofunctor from rPZ.vcomp qT) ≅
      (show (schemeStack P).toSchPseudofunctor ⟶ T.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap toSpec).vcomp rT))
    (wZ : StackInGroupoids.Hom (schemeStack WZ) Z)
    (RF : SpaceRep uT rT)
    (RZ : SpaceRep uT (wZ.vcomp qT))
    (πZ : EtalePresentation RZ.space)
    (RPZ : SpaceRep wZ rPZ)
    (πPZ : EtalePresentation RPZ.space) :
    yoneda.obj (Limits.pullback (yoneda.preimage (πPZ.a ≫ RPZ.toSource))
      (yoneda.preimage (πZ.a ≫ RZ.toBase))) ⟶ RF.space :=
  let w1 : πPZ.U ⟶ WZ := yoneda.preimage (πPZ.a ≫ RPZ.toSource)
  let pWZ : πZ.U ⟶ WZ := yoneda.preimage (πZ.a ≫ RZ.toBase)
  let P2 : Scheme.{u} := Limits.pullback w1 pWZ
  let q2 : P2 ⟶ πPZ.U := Limits.pullback.fst w1 pWZ
  let u2 : P2 ⟶ πZ.U := Limits.pullback.snd w1 pWZ
  let heqW_of (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj P2).obj b) :
      (RZ.objOf (πZ.a.app b (s ≫ u2))).snd = (RPZ.objOf (πPZ.a.app b (s ≫ q2))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b).injective
    have hps : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b
        (RZ.objOf (πZ.a.app b (s ≫ u2))).snd = s ≫ u2 ≫ pWZ :=
      (RZ.toBase_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πZ.U ⟶ yoneda.obj WZ => η.app b (s ≫ u2))
          (yoneda.map_preimage (πZ.a ≫ RZ.toBase))
        exact h.symm.trans (by
          change (s ≫ u2) ≫ pWZ = s ≫ u2 ≫ pWZ
          exact Category.assoc _ _ _))
    have hws : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b
        (RPZ.objOf (πPZ.a.app b (s ≫ q2))).fst = s ≫ q2 ≫ w1 :=
      (RPZ.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πPZ.U ⟶ yoneda.obj WZ => η.app b (s ≫ q2))
          (yoneda.map_preimage (πPZ.a ≫ RPZ.toSource))
        exact h.symm.trans (by
          change (s ≫ q2) ≫ w1 = s ≫ q2 ≫ w1
          exact Category.assoc _ _ _))
    rw [hps, hws]
    simp only [u2, q2, Limits.pullback.condition]
  let obj2 (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj P2).obj b) :
      CategoryTheory.Limits.CategoricalPullback (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    let cZ := RZ.objOf (πZ.a.app b (s ≫ u2))
    let cP := RPZ.objOf (πPZ.a.app b (s ≫ q2))
    let iso2 : (uT.app ⟨b⟩).toFunctor.obj cZ.fst ≅
        (rT.app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) :=
      cZ.iso ≪≫
        (qT.app ⟨b⟩).toFunctor.mapIso
          ((wZ.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqW_of b s)) ≪≫ cP.iso) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).app cP.snd
    { fst := cZ.fst
      snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd
      iso := iso2 }
  { app := fun b => TypeCat.ofHom fun s => RF.pointOf (obj2 b s)
    naturality := fun b b' u => by
      ext s
      change RF.pointOf (obj2 b' (u.unop ≫ s)) = RF.space.map u (RF.pointOf (obj2 b s))
      rw [← RF.pointOf_restrict u (obj2 b s)]
      apply RF.pointOf_eq_iff.mpr
      have hmapZ : πZ.a.app b' ((u.unop ≫ s) ≫ u2) =
          RZ.space.map u (πZ.a.app b (s ≫ u2)) := by
        have hn := congrArg (fun η : (yoneda.obj πZ.U).obj b ⟶ RZ.space.obj b' => η (s ≫ u2))
          (πZ.a.naturality u)
        exact (congrArg (πZ.a.app b') (Category.assoc u.unop s u2)).trans hn
      have hmapP : πPZ.a.app b' ((u.unop ≫ s) ≫ q2) =
          RPZ.space.map u (πPZ.a.app b (s ≫ q2)) := by
        have hn := congrArg (fun η : (yoneda.obj πPZ.U).obj b ⟶ RPZ.space.obj b' => η (s ≫ q2))
          (πPZ.a.naturality u)
        exact (congrArg (πPZ.a.app b') (Category.assoc u.unop s q2)).trans hn
      let hnatZ : RZ.objOf (πZ.a.app b' ((u.unop ≫ s) ≫ u2)) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT (wZ.vcomp qT) u).obj
            (RZ.objOf (πZ.a.app b (s ≫ u2))) :=
        eqToIso (congrArg RZ.objOf hmapZ) ≪≫ (RZ.naturality u).app ⟨⟨πZ.a.app b (s ≫ u2)⟩⟩
      let hnatP : RPZ.objOf (πPZ.a.app b' ((u.unop ≫ s) ≫ q2)) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} wZ rPZ u).obj
            (RPZ.objOf (πPZ.a.app b (s ≫ q2))) :=
        eqToIso (congrArg RPZ.objOf hmapP) ≪≫ (RPZ.naturality u).app ⟨⟨πPZ.a.app b (s ≫ q2)⟩⟩
      let hfst : (obj2 b' (u.unop ≫ s)).fst ≅
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT u).obj (obj2 b s)).fst :=
        { hom := hnatZ.hom.fst, inv := hnatZ.inv.fst
          hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hnatZ.hom_inv_id
          inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hnatZ.inv_hom_id }
      let hP_snd : (RPZ.objOf (πPZ.a.app b' ((u.unop ≫ s) ≫ q2))).snd ≅
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} wZ rPZ u).obj
            (RPZ.objOf (πPZ.a.app b (s ≫ q2)))).snd :=
        { hom := hnatP.hom.snd, inv := hnatP.inv.snd
          hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatP.hom_inv_id
          inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatP.inv_hom_id }
      let hsnd : (obj2 b' (u.unop ≫ s)).snd ≅
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT u).obj (obj2 b s)).snd :=
        ((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.mapIso hP_snd ≪≫
          (Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap toSpec).naturality u.toLoc)).app
            (RPZ.objOf (πPZ.a.app b (s ≫ q2))).snd
      refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso hfst hsnd ?_⟩
      let uLoc := u.toLoc
      let cZ := RZ.objOf (πZ.a.app b (s ≫ u2))
      let cZ' := RZ.objOf (πZ.a.app b' ((u.unop ≫ s) ≫ u2))
      let cP := RPZ.objOf (πPZ.a.app b (s ≫ q2))
      let cP' := RPZ.objOf (πPZ.a.app b' ((u.unop ≫ s) ≫ q2))
      have hZ_w := hnatZ.hom.w
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom] at hZ_w
      have hP_w := hnatP.hom.w
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom] at hP_w
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
      have hW_comm : eqToHom (heqW_of b' (u.unop ≫ s)) ≫ hnatP.hom.fst =
          hnatZ.hom.snd ≫ ((schemeStack WZ).toSchPseudofunctor.map uLoc).toFunctor.map
            (eqToHom (heqW_of b s)) := by
        have h : ∀ {x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj WZ)).obj ⟨b'⟩}
            (p q : x ⟶ y), p = q := fun p q => by
          rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
        exact h _ _
      have hnat_qT := (qT.naturality uLoc).hom.toNatTrans.naturality
        ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom)
      have hnat_wZ := (wZ.naturality uLoc).hom.toNatTrans.naturality (eqToHom (heqW_of b s))
      have hnat_α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.naturality hnatP.hom.snd
      -- Cancel `rT.naturality uLoc` on the right and paste `hZ_w`, `hP_w`, and `hα`.
      apply (cancel_mono ((rT.naturality uLoc).hom.toNatTrans.app
        (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd))).mp
      dsimp only [obj2, hfst, hsnd, Iso.trans_hom, Functor.mapIso_hom]
      have hZ_w' : (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom =
          cZ'.iso.hom ≫ ((wZ.vcomp qT).app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
            ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd := by
        have hinv : ((wZ.vcomp qT).naturality uLoc).inv.toNatTrans.app cZ.snd ≫
            ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd = 𝟙 _ :=
          congrArg (fun η => η.toNatTrans.app cZ.snd)
            (((wZ.vcomp qT).naturality uLoc).inv_hom_id)
        have h := congrArg (· ≫ ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd) hZ_w
        exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans (h.trans (Category.assoc _ _ _))
      have hP_w' : (wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
            (wZ.naturality uLoc).hom.toNatTrans.app cP.fst ≫
            (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom =
          cP'.iso.hom ≫ (rPZ.app ⟨b'⟩).toFunctor.map hnatP.hom.snd ≫
            (rPZ.naturality uLoc).hom.toNatTrans.app cP.snd := by
        have hinv : (rPZ.naturality uLoc).inv.toNatTrans.app cP.snd ≫
            (rPZ.naturality uLoc).hom.toNatTrans.app cP.snd = 𝟙 _ :=
          congrArg (fun η => η.toNatTrans.app cP.snd) ((rPZ.naturality uLoc).inv_hom_id)
        have h := congrArg (· ≫ (rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) hP_w
        exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans (h.trans (Category.assoc _ _ _))
      have hrinv : (rT.naturality uLoc).inv.toNatTrans.app
            (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) ≫
          (rT.naturality uLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) = 𝟙 _ :=
        congrArg (fun η => η.toNatTrans.app
          (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd))
          ((rT.naturality uLoc).inv_hom_id)
      have hα := congrArg (fun η => η.toNatTrans.app cP.snd) (αT.hom.as.naturality uLoc)
      have hα' : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app
            (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj cP.snd) ≫
          (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
          (rT.naturality uLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) ≫
          (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
          (T.toSchPseudofunctor.map uLoc).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
          Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hL : ((schemeStack P).toSchPseudofunctor.map uLoc ◁ αT.hom.as.app { as := b' } ≫
              ((Pseudofunctor.StrongTrans.vcomp (schemeStackMap toSpec) rT).naturality uLoc).hom).toNatTrans.app cP.snd =
            (αT.hom.as.app { as := b' }).toNatTrans.app (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj cP.snd) ≫
            (rT.app { as := b' }).toFunctor.map (((schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (rT.naturality uLoc).hom.toNatTrans.app (((schemeStackMap toSpec).app { as := b }).toFunctor.obj cP.snd) := by
          change (αT.hom.as.app { as := b' }).toNatTrans.app _ ≫
              (𝟙 _ ≫ (rT.app { as := b' }).toFunctor.map (((schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫ 𝟙 _ ≫
                (rT.naturality uLoc).hom.toNatTrans.app _ ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        have hR : (((Pseudofunctor.StrongTrans.vcomp rPZ qT).naturality uLoc).hom ≫
              αT.hom.as.app { as := b } ▷ T.toSchPseudofunctor.map uLoc).toNatTrans.app cP.snd =
            (qT.app { as := b' }).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app { as := b }).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map ((αT.hom.as.app { as := b }).toNatTrans.app cP.snd) := by
          change (𝟙 _ ≫ (qT.app { as := b' }).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) ≫
              𝟙 _ ≫ (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app { as := b }).toFunctor.obj cP.snd) ≫ 𝟙 _) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map ((αT.hom.as.app { as := b }).toNatTrans.app cP.snd) = _
          simp only [Category.id_comp, Category.comp_id, Category.assoc]
        exact hL.symm.trans (hα.trans hR)
      -- Cancel `rT.naturality uLoc` on the left-hand side via `comp_assoc_inv_cancel`.
      have hLHS : ((uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) ≫
            (rT.naturality uLoc).inv.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd)) ≫
          (rT.naturality uLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) =
          (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        have h : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (k : a₅ ⟶ a₆) (m : a₆ ⟶ a₅),
            k ≫ m = 𝟙 a₅ →
            ((f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ k) ≫ m) = f₁ ≫ f₂ ≫ f₃ ≫ f₄ :=
          fun f₁ f₂ f₃ f₄ k m hkm => by
            rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hkm, Category.comp_id]
        exact h _ _ _ _ _ _ hrinv
      have hLHS' : ((uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              (cZ.iso.hom ≫
                ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd)) ≫
            (rT.naturality uLoc).inv.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd)) ≫
          (rT.naturality uLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) =
          (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        rw [Functor.map_comp]
        have hstep : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (k : a₅ ⟶ a₆) (m : a₆ ⟶ a₅),
            ((f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ k) ≫ m) = ((f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ k) ≫ m) :=
          fun f₁ f₂ f₃ f₄ k m => by rw [Category.assoc f₃ f₄ k]
        exact (hstep _ _ _ _ _ _).trans hLHS
      refine hLHS'.trans ?_
      -- Use `hZ_w'` on the left three terms.
      have h1 : (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
            (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
          cZ'.iso.hom ≫
            ((wZ.vcomp qT).app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
            ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        have hstep : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ b₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
            (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ b₃) (g₃ : b₃ ⟶ a₄),
            f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃ →
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ f₄ :=
          fun f₁ f₂ f₃ f₄ g₁ g₂ g₃ heq => by
            have := congrArg (· ≫ f₄) heq
            simpa only [Category.assoc] using this
        exact hstep _ _ _ _ _ _ _ hZ_w'
      -- Now paste `hnat_qT`, `hnat_wZ`, `hW_comm`, `hP_w'`, `hα'`, `hnat_α`.
      refine h1.trans ?_
      have hv : ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
          (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) := by
        change (𝟙 _ ≫ (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
            𝟙 _ ≫ (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫ 𝟙 _) = _
        simp only [Category.id_comp, Category.comp_id]
      rw [hv]
      simp only [Functor.map_comp, Category.assoc] at hnat_qT hnat_wZ hnat_α hα' hP_w' ⊢
      have hRHS_eq :
          ((RZ.objOf ((ConcreteCategory.hom (πZ.a.app b')) ((u.unop ≫ s) ≫ u2))).iso.hom ≫
            ((qT.app ⟨b'⟩).toFunctor.mapIso
                ((wZ.app ⟨b'⟩).toFunctor.mapIso (eqToIso (heqW_of b' (u.unop ≫ s))) ≪≫
                  (RPZ.objOf ((ConcreteCategory.hom (πPZ.a.app b')) ((u.unop ≫ s) ≫ q2))).iso) ≪≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).app
                (RPZ.objOf ((ConcreteCategory.hom (πPZ.a.app b')) ((u.unop ≫ s) ≫ q2))).snd).hom ≫
            (rT.app ⟨b'⟩).toFunctor.map
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.mapIso hP_snd ≪≫
                (Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap toSpec).naturality u.toLoc)).app
                  (RPZ.objOf ((ConcreteCategory.hom (πPZ.a.app b)) (s ≫ q2))).snd).hom) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) =
          cZ'.iso.hom ≫
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app cP'.snd ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) := by
        have hqmap : (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s))) ≫ cP'.iso.hom) =
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
              (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom := Functor.map_comp _ _ _
        have hrmap : (rT.app ⟨b'⟩).toFunctor.map
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.map hnatP.hom.snd ≫
                ((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) =
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
              (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) :=
          Functor.map_comp _ _ _
        change (cZ'.iso.hom ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s))) ≫ cP'.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app cP'.snd) ≫
              (rT.app ⟨b'⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.map hnatP.hom.snd ≫
                  ((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd)) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) = _
        conv_lhs => erw [hqmap, hrmap]
        have hassoc7 : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
            (f₅ : a₅ ⟶ a₆) (f₆ : a₆ ⟶ a₇) (f₇ : a₇ ⟶ a₈),
            (f₁ ≫ (((f₂ ≫ f₃) ≫ f₄) ≫ f₅ ≫ f₆)) ≫ f₇ =
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ :=
          fun f₁ f₂ f₃ f₄ f₅ f₆ f₇ => by simp only [Category.assoc]
        exact hassoc7 _ _ _ _ _ _ _
      refine Eq.trans ?_ hRHS_eq.symm
      refine congrArg (cZ'.iso.hom ≫ ·) ?_
      -- Step A: move `qT(wZ(eqToHom) ≫ cP.iso)` left of `qT.naturality uLoc` via `hnat_qT`.
      have hA : (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map ((qT.app ⟨b⟩).toFunctor.map cP.iso.hom) =
          (qT.app ⟨b'⟩).toFunctor.map
              ((Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) := by
        exact hnat_qT.symm
      -- Step B: move `wZ(eqToHom)` left of `wZ.naturality uLoc` via `hnat_wZ` and rewrite with `hW_comm`.
      have hB : (wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
            (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
            (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s))) =
          (wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s))) ≫
            (wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
            (wZ.naturality uLoc).hom.toNatTrans.app cP.fst := by
        have hstep1 : (wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
              (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
              (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s))) =
            (wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
              (wZ.app ⟨b'⟩).toFunctor.map (((schemeStack WZ).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqW_of b s))) ≫
              (wZ.naturality uLoc).hom.toNatTrans.app cP.fst :=
          congrArg ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫ ·) hnat_wZ.symm
        have hstep2 : (wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
              (wZ.app ⟨b'⟩).toFunctor.map (((schemeStack WZ).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqW_of b s))) =
            (wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s))) ≫
              (wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst :=
          (Functor.map_comp _ _ _).symm.trans
            ((congrArg (wZ.app ⟨b'⟩).toFunctor.map hW_comm.symm).trans (Functor.map_comp _ _ _))
        exact hstep1.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (wZ.naturality uLoc).hom.toNatTrans.app cP.fst) hstep2).trans
            (Category.assoc _ _ _)))
      -- Step C: apply `hB`, `hP_w'`, `hα'`, and `hnat_α` in sequence.
      have hC0 :
          ((wZ.vcomp qT).app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
              (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd)) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map ((qT.app ⟨b⟩).toFunctor.map cP.iso.hom) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        have hm1 : (qT.app ⟨b⟩).toFunctor.map
              ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) =
            (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s))) ≫
              (qT.app ⟨b⟩).toFunctor.map cP.iso.hom := Functor.map_comp _ _ _
        have hm2 : (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)) ≫ cP.iso.hom) ≫
                (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map ((qT.app ⟨b⟩).toFunctor.map cP.iso.hom) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) :=
          (congrArg (T.toSchPseudofunctor.map uLoc).toFunctor.map
            ((congrArg (· ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) hm1).trans
              (Category.assoc _ _ _))).trans
            ((Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _)))
        have hassoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
            f₁ ≫ (f₂ ≫ f₃) ≫ f₄ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ :=
          fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
        change (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫ _ = _
        exact (congrArg (fun x => (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
          ((qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd)) ≫ x) hm2).trans
          (hassoc _ _ _ _)
      have hC1 :
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map ((qT.app ⟨b⟩).toFunctor.map cP.iso.hom) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        have htail :
            (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map ((qT.app ⟨b⟩).toFunctor.map cP.iso.hom) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
            (qT.app ⟨b'⟩).toFunctor.map
                ((Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
              (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
              (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
          have h := congrArg
            (· ≫ (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd)) hA
          have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ b₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
              (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
              (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ b₃) (g₃ : b₃ ⟶ a₄),
              (f₁ ≫ f₂ ≫ f₃) ≫ f₄ = (g₁ ≫ g₂ ≫ g₃) ≫ f₄ →
              f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ f₄ :=
            fun f₁ f₂ f₃ f₄ g₁ g₂ g₃ heq => by simpa only [Category.assoc] using heq
          exact hwrap _ _ _ _ _ _ _ h
        have hm := (Functor.map_comp (qT.app ⟨b'⟩).toFunctor
            ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd)
            ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
              (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s))))).trans
          (congrArg _ (Functor.map_comp _ _ _))
        have hstep1 := congrArg (fun x => (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫ x) htail
        have hstep2 := congrArg (· ≫ (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd)) hm.symm
        have hwrap2 : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (f₅ : a₅ ⟶ a₆) (f₆ : a₆ ⟶ a₇)
            (g : a₁ ⟶ a₄),
            f₁ ≫ f₂ ≫ f₃ = g →
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ = g ≫ f₄ ≫ f₅ ≫ f₆ :=
          fun f₁ f₂ f₃ f₄ f₅ f₆ g heq => by
            have := congrArg (· ≫ f₄ ≫ f₅ ≫ f₆) heq
            simpa only [Category.assoc] using this
        exact hstep1.trans (hwrap2 _ _ _ _ _ _ _ hm.symm)
      have hC2 :
          (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cP.fst ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) := by
        have hinner :
            (wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s))) ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom =
            (wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s))) ≫
                ((wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
                  (wZ.naturality uLoc).hom.toNatTrans.app cP.fst ≫
                  (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) := by
          have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ b₃ : Z.toSchPseudofunctor.obj ⟨b'⟩}
              (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
              (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ b₃) (g₃ : b₃ ⟶ a₄),
              f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃ →
              f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ f₄ :=
            fun f₁ f₂ f₃ f₄ g₁ g₂ g₃ heq => by
              have := congrArg (· ≫ f₄) heq
              simpa only [Category.assoc] using this
          exact hwrap _ _ _ _ _ _ _ hB
        have hq :
            (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b s)))) ≫
              (qT.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) =
            (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
              (qT.app ⟨b'⟩).toFunctor.map
                ((wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
                  (wZ.naturality uLoc).hom.toNatTrans.app cP.fst ≫
                  (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) := by
          have hassocZ : ∀ {a₁ a₂ a₃ a₄ a₅ : Z.toSchPseudofunctor.obj ⟨b'⟩}
              (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
              (f₁ ≫ f₂ ≫ f₃) ≫ f₄ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ :=
            fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
          exact (Functor.map_comp _ _ _).symm.trans
            ((congrArg (qT.app ⟨b'⟩).toFunctor.map ((hassocZ _ _ _ _).trans hinner)).trans
              (Functor.map_comp _ _ _))
        have hwrapT : ∀ {a₁ a₂ a₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ f₂ : a₁ ⟶ a₂) (g : a₂ ⟶ a₃),
            f₁ = f₂ → f₁ ≫ g = f₂ ≫ g := fun _ _ g h => congrArg (· ≫ g) h
        have hassocT : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
            (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ a₃),
            f₁ ≫ f₂ = g₁ ≫ g₂ →
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ f₃ ≫ f₄ :=
          fun f₁ f₂ f₃ f₄ g₁ g₂ heq => by
            have := congrArg (· ≫ f₃ ≫ f₄) heq
            simpa only [Category.assoc] using this
        exact hassocT _ _ _ _ _ _ hq
      have hC3 :
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map
              ((wZ.app ⟨b'⟩).toFunctor.map hnatP.hom.fst ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cP.fst ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map cP.iso.hom) ≫
            (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
            (T.toSchPseudofunctor.map uLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            (qT.app ⟨b'⟩).toFunctor.map ((rPZ.app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) ≫
              (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd)) := by
        have hq := (congrArg (qT.app ⟨b'⟩).toFunctor.map hP_w').trans
          ((Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _)))
        have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ b₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₀ : a₁ ⟶ a₂) (f₁ : a₂ ⟶ a₃) (f₂ : a₃ ⟶ a₄) (f₃ : a₄ ⟶ a₅)
            (g₁ : a₂ ⟶ b₂) (g₂ : b₂ ⟶ b₃) (g₃ : b₃ ⟶ a₃),
            f₁ = g₁ ≫ g₂ ≫ g₃ →
            f₀ ≫ f₁ ≫ f₂ ≫ f₃ = f₀ ≫ g₁ ≫ g₂ ≫ (g₃ ≫ f₂ ≫ f₃) :=
          fun f₀ f₁ f₂ f₃ g₁ g₂ g₃ heq => by
            rw [heq]; simp only [Category.assoc]
        exact hwrap _ _ _ _ _ _ _ hq
      have hC4 :
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            (qT.app ⟨b'⟩).toFunctor.map ((rPZ.app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app cP.snd) ≫
              (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj cP.snd) ≫
              (T.toSchPseudofunctor.map uLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd)) =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((rPZ.app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app
                (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj cP.snd)) ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) := by
        have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₂ b₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₀ : a₁ ⟶ a₂) (f₁ : a₂ ⟶ a₃) (f₂ : a₃ ⟶ a₄)
            (g₁ : a₄ ⟶ a₅) (g₂ : a₅ ⟶ a₆) (g₃ : a₆ ⟶ a₇)
            (k₁ : a₄ ⟶ b₂) (k₂ : b₂ ⟶ b₃) (k₃ : b₃ ⟶ a₇),
            g₁ ≫ g₂ ≫ g₃ = k₁ ≫ k₂ ≫ k₃ →
            f₀ ≫ f₁ ≫ f₂ ≫ (g₁ ≫ g₂ ≫ g₃) = f₀ ≫ f₁ ≫ (f₂ ≫ k₁) ≫ k₂ ≫ k₃ :=
          fun f₀ f₁ f₂ g₁ g₂ g₃ k₁ k₂ k₃ heq => by
            rw [heq]; simp only [Category.assoc]
        exact hwrap _ _ _ _ _ _ _ _ _ hα'.symm
      have hC5 :
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            ((qT.app ⟨b'⟩).toFunctor.map ((rPZ.app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app
                (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj cP.snd)) ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) =
          (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map (eqToHom (heqW_of b' (u.unop ≫ s)))) ≫
            (qT.app ⟨b'⟩).toFunctor.map cP'.iso.hom ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app cP'.snd ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).app ⟨b'⟩).toFunctor.map hnatP.hom.snd) ≫
            (rT.app ⟨b'⟩).toFunctor.map (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app cP.snd) ≫
            (rT.naturality uLoc).hom.toNatTrans.app
              (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) := by
        have hwrap : ∀ {a₁ a₂ a₃ a₅ a₆ a₇ b₁ b₂ : T.toSchPseudofunctor.obj ⟨b'⟩}
            (f₀ : a₁ ⟶ a₂) (f₁ : a₂ ⟶ a₃)
            (g₁ : a₃ ⟶ b₁) (g₂ : b₁ ⟶ a₅)
            (k₁ : a₃ ⟶ b₂) (k₂ : b₂ ⟶ a₅)
            (f₄ : a₅ ⟶ a₆) (f₅ : a₆ ⟶ a₇),
            g₁ ≫ g₂ = k₁ ≫ k₂ →
            f₀ ≫ f₁ ≫ (g₁ ≫ g₂) ≫ f₄ ≫ f₅ = f₀ ≫ f₁ ≫ k₁ ≫ k₂ ≫ f₄ ≫ f₅ :=
          fun f₀ f₁ g₁ g₂ k₁ k₂ f₄ f₅ heq => by
            rw [heq]; simp only [Category.assoc]
        exact hwrap _ _ _ _ _ _ _ _ hnat_α
      exact hC0.trans (hC1.trans (hC2.trans (hC3.trans (hC4.trans hC5)))) }

private noncomputable def buildQToRPZ
    {Z T : StackInGroupoids.{u}} (qT : StackInGroupoids.Hom Z T)
    {S UT P WZ : Scheme.{u}}
    (uT : StackInGroupoids.Hom (schemeStack UT) T)
    (rT : StackInGroupoids.Hom (schemeStack S) T)
    (rPZ : StackInGroupoids.Hom (schemeStack P) Z)
    (toSpec : P ⟶ S)
    (αT : @Iso ((schemeStack P).toSchPseudofunctor ⟶ T.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (rPZ.vcomp qT) ((HodgeAtoms.schemeStackMap toSpec).vcomp rT))
    (hαT : ∀ b : Scheme.{u}ᵒᵖ,
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor ((schemeStack P).toSchPseudofunctor.obj ⟨b⟩)).obj
        ({ fst := (rPZ.app ⟨b⟩).toFunctor
           snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩) })).IsEquivalence)
    (wZ : StackInGroupoids.Hom (schemeStack WZ) Z)
    (RF : SpaceRep uT rT) (πF : EtalePresentation RF.space)
    (RZ : SpaceRep uT (wZ.vcomp qT)) (πZ : EtalePresentation RZ.space)
    (RPZ : SpaceRep wZ rPZ) :
    yoneda.obj (Limits.pullback
        (yoneda.preimage (πF.a ≫ RF.toSource))
        (yoneda.preimage (πZ.a ≫ RZ.toSource))) ⟶ RPZ.space := by
  let g2 : πF.U ⟶ UT := yoneda.preimage (πF.a ≫ RF.toSource)
  let π : πZ.U ⟶ UT := yoneda.preimage (πZ.a ≫ RZ.toSource)
  let Q : Scheme.{u} := Limits.pullback g2 π
  let p1 : Q ⟶ πF.U := Limits.pullback.fst g2 π
  let p2 : Q ⟶ πZ.U := Limits.pullback.snd g2 π
  let K (b : Scheme.{u}ᵒᵖ) :
      (schemeStack P).toSchPseudofunctor.obj ⟨b⟩ ⥤
      CategoryTheory.Limits.CategoricalPullback (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor ((schemeStack P).toSchPseudofunctor.obj ⟨b⟩)).obj
      ({ fst := (rPZ.app ⟨b⟩).toFunctor
         snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩) })
  letI (b : Scheme.{u}ᵒᵖ) : (K b).IsEquivalence := hαT b
  have heqUT (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      (RZ.objOf (πZ.a.app b (s ≫ p2))).fst =
      (RF.objOf (πF.a.app b (s ≫ p1))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b).injective
    have hz : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
        (RZ.objOf (πZ.a.app b (s ≫ p2))).fst = s ≫ p2 ≫ π :=
      (RZ.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πZ.U ⟶ yoneda.obj UT => η.app b (s ≫ p2))
          (yoneda.map_preimage (πZ.a ≫ RZ.toSource))
        exact h.symm.trans (by
          change (s ≫ p2) ≫ π = s ≫ p2 ≫ π
          exact Category.assoc _ _ _))
    have hf : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
        (RF.objOf (πF.a.app b (s ≫ p1))).fst = s ≫ p1 ≫ g2 :=
      (RF.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πF.U ⟶ yoneda.obj UT => η.app b (s ≫ p1))
          (yoneda.map_preimage (πF.a ≫ RF.toSource))
        exact h.symm.trans (by
          change (s ≫ p1) ≫ g2 = s ≫ p1 ≫ g2
          exact Category.assoc _ _ _))
    rw [hz, hf]
    simp only [p1, p2, Limits.pullback.condition]
  let dOf (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      CategoryTheory.Limits.CategoricalPullback (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    let cZ := RZ.objOf (πZ.a.app b (s ≫ p2))
    let cF := RF.objOf (πF.a.app b (s ≫ p1))
    { fst := (wZ.app ⟨b⟩).toFunctor.obj cZ.snd
      snd := cF.snd
      iso := cZ.iso.symm ≪≫
        (uT.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqUT b s)) ≪≫
        cF.iso }
  let sPOf (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      (schemeStack P).toSchPseudofunctor.obj ⟨b⟩ :=
    (K b).inv.obj (dOf b s)
  let εOf (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      (K b).obj (sPOf b s) ≅ dOf b s :=
    (K b).asEquivalence.counitIso.app (dOf b s)
  let objQ (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      CategoryTheory.Limits.CategoricalPullback (wZ.app ⟨b⟩).toFunctor (rPZ.app ⟨b⟩).toFunctor :=
    let cZ := RZ.objOf (πZ.a.app b (s ≫ p2))
    let counit := εOf b s
    { fst := cZ.snd
      snd := sPOf b s
      iso := { hom := counit.inv.fst
               inv := counit.hom.fst
               hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit.inv_hom_id
               inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit.hom_inv_id } }
  exact { app := fun b => TypeCat.ofHom fun s => RPZ.pointOf (objQ b s)
          naturality := fun b b' u => by
            ext s
            change RPZ.pointOf (objQ b' (u.unop ≫ s)) = RPZ.space.map u (RPZ.pointOf (objQ b s))
            rw [← RPZ.pointOf_restrict u (objQ b s)]
            apply RPZ.pointOf_eq_iff.mpr
            let uLoc := u.toLoc
            let cZ := RZ.objOf (πZ.a.app b (s ≫ p2))
            let cZ' := RZ.objOf (πZ.a.app b' ((u.unop ≫ s) ≫ p2))
            let cF := RF.objOf (πF.a.app b (s ≫ p1))
            let cF' := RF.objOf (πF.a.app b' ((u.unop ≫ s) ≫ p1))
            have hmapZ : πZ.a.app b' ((u.unop ≫ s) ≫ p2) =
                RZ.space.map u (πZ.a.app b (s ≫ p2)) := by
              have hn := congrArg (fun η : (yoneda.obj πZ.U).obj b ⟶ RZ.space.obj b' => η (s ≫ p2))
                (πZ.a.naturality u)
              exact (congrArg (πZ.a.app b') (Category.assoc u.unop s p2)).trans hn
            have hmapF : πF.a.app b' ((u.unop ≫ s) ≫ p1) =
                RF.space.map u (πF.a.app b (s ≫ p1)) := by
              have hn := congrArg (fun η : (yoneda.obj πF.U).obj b ⟶ RF.space.obj b' => η (s ≫ p1))
                (πF.a.naturality u)
              exact (congrArg (πF.a.app b') (Category.assoc u.unop s p1)).trans hn
            let hnatZ : cZ' ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT (wZ.vcomp qT) u).obj cZ :=
              eqToIso (congrArg RZ.objOf hmapZ) ≪≫ (RZ.naturality u).app ⟨⟨πZ.a.app b (s ≫ p2)⟩⟩
            let hnatF : cF' ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT u).obj cF :=
              eqToIso (congrArg RF.objOf hmapF) ≪≫ (RF.naturality u).app ⟨⟨πF.a.app b (s ≫ p1)⟩⟩
            let hfst : cZ'.snd ≅ ((schemeStack WZ).toSchPseudofunctor.map uLoc).toFunctor.obj cZ.snd :=
              { hom := hnatZ.hom.snd, inv := hnatZ.inv.snd
                hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatZ.hom_inv_id
                inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatZ.inv_hom_id }
            let hFsnd : cF'.snd ≅ ((schemeStack S).toSchPseudofunctor.map uLoc).toFunctor.obj cF.snd :=
              { hom := hnatF.hom.snd, inv := hnatF.inv.snd
                hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatF.hom_inv_id
                inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hnatF.inv_hom_id }
            let hd_fst : (dOf b' (u.unop ≫ s)).fst ≅
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qT rT u).obj (dOf b s)).fst :=
              (wZ.app ⟨b'⟩).toFunctor.mapIso hfst ≪≫
                (Cat.Hom.toNatIso (wZ.naturality uLoc)).app cZ.snd
            have hUT_comm :
                eqToHom (heqUT b' (u.unop ≫ s)) ≫ hnatF.hom.fst =
                hnatZ.hom.fst ≫
                  ((schemeStack UT).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqUT b s)) := by
              have hdiscr : ∀ {x y : (schemeStack UT).toSchPseudofunctor.obj ⟨b'⟩} (p q : x ⟶ y), p = q := by
                intro x y p q; rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
              exact hdiscr _ _
            have hZ_w : (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                  (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
                  ((wZ.vcomp qT).naturality uLoc).inv.toNatTrans.app cZ.snd =
                cZ'.iso.hom ≫ ((wZ.vcomp qT).app ⟨b'⟩).toFunctor.map hnatZ.hom.snd :=
              hnatZ.hom.w
            have hF_w : (uT.app ⟨b'⟩).toFunctor.map hnatF.hom.fst ≫
                  (uT.naturality uLoc).hom.toNatTrans.app cF.fst ≫
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                  (rT.naturality uLoc).inv.toNatTrans.app cF.snd =
                cF'.iso.hom ≫ (rT.app ⟨b'⟩).toFunctor.map hnatF.hom.snd :=
              hnatF.hom.w
            have hd_comm :
                (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                  (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map (dOf b s).iso.hom ≫
                  (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd =
                (dOf b' (u.unop ≫ s)).iso.hom ≫
                  (rT.app ⟨b'⟩).toFunctor.map hFsnd.hom := by
              have hv : ((wZ.vcomp qT).naturality uLoc).hom.toNatTrans.app cZ.snd =
                  (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                  (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) := by
                change (𝟙 _ ≫ (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                    𝟙 _ ≫ (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) ≫ 𝟙 _) = _
                simp only [Category.id_comp, Category.comp_id]
              have hv_inv :
                  ((wZ.vcomp qT).naturality uLoc).inv.toNatTrans.app cZ.snd ≫
                  (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                  (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) = 𝟙 _ := by
                have h := congrArg (fun η => η.toNatTrans.app cZ.snd)
                  ((wZ.vcomp qT).naturality uLoc).inv_hom_id
                exact (congrArg (((wZ.vcomp qT).naturality uLoc).inv.toNatTrans.app cZ.snd ≫ ·) hv.symm).trans h
              have hZ_left :
                  (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                    (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv =
                  cZ'.iso.inv ≫
                    (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cZ.fst := by
                have h1 : cZ'.iso.hom ≫
                      (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                      (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst =
                    (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                      (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                      (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom := by
                  have h := congrArg
                    (· ≫ (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                      (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd)) hZ_w
                  have hL : ((uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                        (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                        (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
                        ((wZ.vcomp qT).naturality uLoc).inv.toNatTrans.app cZ.snd) ≫
                      (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                      (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) =
                    (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                      (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                      (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom := by
                    have hcancel : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : T.toSchPseudofunctor.obj ⟨b'⟩}
                        (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄)
                        (k : a₄ ⟶ a₅) (m : a₅ ⟶ a₆) (n : a₆ ⟶ a₄),
                        k ≫ m ≫ n = 𝟙 a₄ →
                        (f₁ ≫ f₂ ≫ f₃ ≫ k) ≫ m ≫ n = f₁ ≫ f₂ ≫ f₃ :=
                      fun f₁ f₂ f₃ k m n hk => by
                        rw [Category.assoc, Category.assoc, Category.assoc, hk, Category.comp_id]
                    exact hcancel _ _ _ _ _ _ hv_inv
                  have hR : (cZ'.iso.hom ≫ ((wZ.vcomp qT).app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
                      (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                      (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd) =
                    cZ'.iso.hom ≫
                      (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                      (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst := by
                    have hqcomp : (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom =
                        (qT.app ⟨b'⟩).toFunctor.map ((wZ.app ⟨b'⟩).toFunctor.map hnatZ.hom.snd) ≫
                        (qT.app ⟨b'⟩).toFunctor.map ((wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) :=
                      CategoryTheory.Functor.map_comp _ _ _
                    exact (Category.assoc _ _ _).trans
                      (congrArg (cZ'.iso.hom ≫ ·)
                        ((Category.assoc _ _ _).symm.trans
                          (congrArg (· ≫ (qT.naturality uLoc).hom.toNatTrans.app ((wZ.app ⟨b⟩).toFunctor.obj cZ.snd))
                            hqcomp.symm)))
                  exact hR.symm.trans (h.symm.trans hL)
                have h2 := congrArg (fun x => cZ'.iso.inv ≫ x ≫ (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv) h1
                have hci : cZ'.iso.inv ≫ cZ'.iso.hom = 𝟙 _ := cZ'.iso.inv_hom_id
                have hmi : (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv = 𝟙 _ :=
                  (CategoryTheory.Functor.map_comp _ _ _).symm.trans
                    ((congrArg (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.hom_inv_id).trans
                      (CategoryTheory.Functor.map_id _ _))
                have hL2 : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
                    (ci : a₁ ⟶ a₂) (ch : a₂ ⟶ a₁) (f₁ : a₁ ⟶ a₃) (f₂ : a₃ ⟶ a₄) (g : a₄ ⟶ a₅),
                    ci ≫ ch = 𝟙 a₁ → ci ≫ (ch ≫ f₁ ≫ f₂) ≫ g = f₁ ≫ f₂ ≫ g :=
                  fun ci ch f₁ f₂ g hch => by
                    rw [Category.assoc, Category.assoc, ← Category.assoc ci ch, hch, Category.id_comp]
                have hR2 : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
                    (ci : a₁ ⟶ a₂) (f₁ : a₂ ⟶ a₃) (f₂ : a₃ ⟶ a₄) (mh : a₄ ⟶ a₅) (mi : a₅ ⟶ a₄),
                    mh ≫ mi = 𝟙 a₄ → ci ≫ (f₁ ≫ f₂ ≫ mh) ≫ mi = ci ≫ f₁ ≫ f₂ :=
                  fun ci f₁ f₂ mh mi hmm => by
                    simp only [Category.assoc, hmm, Category.comp_id]
                exact (hL2 _ _ _ _ _ hci).symm.trans (h2.trans (hR2 _ _ _ _ _ hmi))
              have hnat_uT :
                  (uT.app ⟨b'⟩).toFunctor.map
                      (((schemeStack UT).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cF.fst =
                  (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) :=
                (uT.naturality uLoc).hom.toNatTrans.naturality (eqToHom (heqUT b s))
              have hd_iso_lhs : (dOf b s).iso.hom =
                  cZ.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s)) ≫ cF.iso.hom := rfl
              have hd_iso_rhs : (dOf b' (u.unop ≫ s)).iso.hom =
                  cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map (eqToHom (heqUT b' (u.unop ≫ s))) ≫ cF'.iso.hom := rfl
              have hdm : (T.toSchPseudofunctor.map uLoc).toFunctor.map
                    (cZ.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s)) ≫ cF.iso.hom) =
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv ≫
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom :=
                (CategoryTheory.Functor.map_comp _ _ _).trans
                  (congrArg _ (CategoryTheory.Functor.map_comp _ _ _))
              have hgoal_rw :
                  (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                    (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map (dOf b s).iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd =
                  (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                    (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd := by
                have hinner : (T.toSchPseudofunctor.map uLoc).toFunctor.map (dOf b s).iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd =
                  (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd := by
                  have h := congrArg (· ≫ (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd)
                    ((congrArg (T.toSchPseudofunctor.map uLoc).toFunctor.map hd_iso_lhs).trans hdm)
                  have hassoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
                      (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
                      (f₁ ≫ f₂ ≫ f₃) ≫ f₄ = f₁ ≫ f₂ ≫ f₃ ≫ f₄ :=
                    fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
                  exact h.trans (hassoc _ _ _ _)
                exact congrArg (fun x => (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                  (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫ x) hinner
              refine hgoal_rw.trans (Eq.trans ?_ (congrArg (· ≫ (rT.app ⟨b'⟩).toFunctor.map hFsnd.hom) hd_iso_rhs.symm))
              have h1 := congrArg (· ≫ (T.toSchPseudofunctor.map uLoc).toFunctor.map
                  ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                (rT.naturality uLoc).inv.toNatTrans.app cF.snd) hZ_left
              have h1' : (qT.app ⟨b'⟩).toFunctor.map hd_fst.hom ≫
                    (qT.naturality uLoc).hom.toNatTrans.app (dOf b s).fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cZ.iso.inv ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app (dOf b s).snd =
                  cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app cF.snd := by
                have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₂ b₃ : T.toSchPseudofunctor.obj ⟨b'⟩}
                    (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅)
                    (g₁ : a₁ ⟶ b₂) (g₂ : b₂ ⟶ b₃) (g₃ : b₃ ⟶ a₄),
                    (f₁ ≫ f₂ ≫ f₃) ≫ f₄ = (g₁ ≫ g₂ ≫ g₃) ≫ f₄ →
                    f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g₁ ≫ g₂ ≫ g₃ ≫ f₄ :=
                  fun f₁ f₂ f₃ f₄ g₁ g₂ g₃ heq => by simpa only [Category.assoc] using heq
                exact hwrap _ _ _ _ _ _ _ h1
              refine h1'.trans ?_
              have h2 := congrArg (fun x => cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫ x ≫
                (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                (rT.naturality uLoc).inv.toNatTrans.app cF.snd) hnat_uT.symm
              have h2' : cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cZ.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app cF.snd =
                  cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.app ⟨b'⟩).toFunctor.map
                      (((schemeStack UT).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cF.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app cF.snd := by
                have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₁ b₂ : T.toSchPseudofunctor.obj ⟨b'⟩}
                    (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃)
                    (g₁ : a₃ ⟶ b₁) (g₂ : b₁ ⟶ a₄)
                    (k₁ : a₃ ⟶ b₂) (k₂ : b₂ ⟶ a₄)
                    (f₄ : a₄ ⟶ a₅),
                    f₁ ≫ f₂ ≫ (g₁ ≫ g₂) ≫ f₄ = f₁ ≫ f₂ ≫ (k₁ ≫ k₂) ≫ f₄ →
                    f₁ ≫ f₂ ≫ g₁ ≫ g₂ ≫ f₄ = f₁ ≫ f₂ ≫ k₁ ≫ k₂ ≫ f₄ :=
                  fun f₁ f₂ g₁ g₂ k₁ k₂ f₄ heq => by simpa only [Category.assoc] using heq
                exact hwrap _ _ _ _ _ _ _ h2
              refine h2'.trans ?_
              have h3 : (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.app ⟨b'⟩).toFunctor.map
                      (((schemeStack UT).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqUT b s))) =
                  (uT.app ⟨b'⟩).toFunctor.map (eqToHom (heqUT b' (u.unop ≫ s))) ≫
                    (uT.app ⟨b'⟩).toFunctor.map hnatF.hom.fst :=
                (CategoryTheory.Functor.map_comp _ _ _).symm.trans
                  ((congrArg (uT.app ⟨b'⟩).toFunctor.map hUT_comm.symm).trans
                    (CategoryTheory.Functor.map_comp _ _ _))
              have h4 := congrArg (fun x => cZ'.iso.inv ≫ x ≫
                (uT.naturality uLoc).hom.toNatTrans.app cF.fst ≫
                (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                (rT.naturality uLoc).inv.toNatTrans.app cF.snd) h3
              have h4' :
                  cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnatZ.hom.fst ≫
                    (uT.app ⟨b'⟩).toFunctor.map
                      (((schemeStack UT).toSchPseudofunctor.map uLoc).toFunctor.map (eqToHom (heqUT b s))) ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cF.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app cF.snd =
                  cZ'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map (eqToHom (heqUT b' (u.unop ≫ s))) ≫
                    (uT.app ⟨b'⟩).toFunctor.map hnatF.hom.fst ≫
                    (uT.naturality uLoc).hom.toNatTrans.app cF.fst ≫
                    (T.toSchPseudofunctor.map uLoc).toFunctor.map cF.iso.hom ≫
                    (rT.naturality uLoc).inv.toNatTrans.app cF.snd := by
                have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ b₁ b₂ : T.toSchPseudofunctor.obj ⟨b'⟩}
                    (f₁ : a₁ ⟶ a₂)
                    (g₁ : a₂ ⟶ b₁) (g₂ : b₁ ⟶ a₃)
                    (k₁ : a₂ ⟶ b₂) (k₂ : b₂ ⟶ a₃)
                    (f₂ : a₃ ⟶ a₄) (f₃ : a₄ ⟶ a₅),
                    f₁ ≫ (g₁ ≫ g₂) ≫ f₂ ≫ f₃ = f₁ ≫ (k₁ ≫ k₂) ≫ f₂ ≫ f₃ →
                    f₁ ≫ g₁ ≫ g₂ ≫ f₂ ≫ f₃ = f₁ ≫ k₁ ≫ k₂ ≫ f₂ ≫ f₃ :=
                  fun f₁ g₁ g₂ k₁ k₂ f₂ f₃ heq => by simpa only [Category.assoc] using heq
                exact hwrap _ _ _ _ _ _ _ h4
              refine h4'.trans ?_
              have h5 := congrArg (fun x => cZ'.iso.inv ≫
                (uT.app ⟨b'⟩).toFunctor.map (eqToHom (heqUT b' (u.unop ≫ s))) ≫ x) hF_w
              have hLassoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
                  (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
                  f₁ ≫ f₂ ≫ f₃ ≫ f₄ = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ :=
                fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
              exact h5.trans (hLassoc _ _ _ _)
            let hd_iso : dOf b' (u.unop ≫ s) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qT rT u).obj (dOf b s) :=
              CategoryTheory.Limits.CategoricalPullback.mkIso hd_fst hFsnd hd_comm
            let hKnat :
                (K b').obj (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s)) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qT rT u).obj
                  ((K b).obj (sPOf b s)) :=
              CategoryTheory.Limits.CategoricalPullback.mkIso
                ((Cat.Hom.toNatIso (rPZ.naturality uLoc)).app (sPOf b s))
                ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap toSpec).naturality uLoc)).app (sPOf b s))
                (by
                  have hα := congrArg (fun η => η.toNatTrans.app (sPOf b s)) (αT.hom.as.naturality uLoc)
                  have hL :
                      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app
                        (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s)) ≫
                      (rT.app ⟨b'⟩).toFunctor.map
                        (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                      (rT.naturality uLoc).hom.toNatTrans.app
                        (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s)) =
                      (qT.app ⟨b'⟩).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                      (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj (sPOf b s)) ≫
                      (T.toSchPseudofunctor.map uLoc).toFunctor.map
                        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app (sPOf b s)) := by
                    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
                      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
                    have hL' : ((schemeStack P).toSchPseudofunctor.map uLoc ◁ αT.hom.as.app { as := b' } ≫
                          ((Pseudofunctor.StrongTrans.vcomp (schemeStackMap toSpec) rT).naturality uLoc).hom).toNatTrans.app
                            (sPOf b s) =
                        (αT.hom.as.app { as := b' }).toNatTrans.app
                            (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s)) ≫
                          (rT.app { as := b' }).toFunctor.map
                            (((schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                          (rT.naturality uLoc).hom.toNatTrans.app
                            (((schemeStackMap toSpec).app { as := b }).toFunctor.obj (sPOf b s)) := by
                      change (αT.hom.as.app { as := b' }).toNatTrans.app _ ≫
                        (𝟙 _ ≫ (rT.app { as := b' }).toFunctor.map (((schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                          𝟙 _ ≫ (rT.naturality uLoc).hom.toNatTrans.app _ ≫ 𝟙 _) = _
                      simp only [Category.id_comp, Category.comp_id]
                    have hR' : (((Pseudofunctor.StrongTrans.vcomp rPZ qT).naturality uLoc).hom ≫
                          αT.hom.as.app { as := b } ▷ T.toSchPseudofunctor.map uLoc).toNatTrans.app
                            (sPOf b s) =
                        (qT.app { as := b' }).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                          (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app { as := b }).toFunctor.obj (sPOf b s)) ≫
                          (T.toSchPseudofunctor.map uLoc).toFunctor.map ((αT.hom.as.app { as := b }).toNatTrans.app (sPOf b s)) := by
                      change (𝟙 _ ≫ (qT.app { as := b' }).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                          𝟙 _ ≫ (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app { as := b }).toFunctor.obj (sPOf b s)) ≫ 𝟙 _) ≫
                        (T.toSchPseudofunctor.map uLoc).toFunctor.map ((αT.hom.as.app { as := b }).toNatTrans.app (sPOf b s)) = _
                      simp only [Category.id_comp, Category.comp_id, Category.assoc]
                    exact hL'.symm.trans (hα.trans hR')
                  have h1 := congrArg (· ≫ (rT.naturality uLoc).inv.toNatTrans.app
                      (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s))) hL.symm
                  have hrti : (rT.naturality uLoc).hom.toNatTrans.app
                        (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s)) ≫
                      (rT.naturality uLoc).inv.toNatTrans.app
                        (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s)) = 𝟙 _ :=
                    congrArg (fun η => η.toNatTrans.app
                      (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s)))
                      ((rT.naturality uLoc).hom_inv_id)
                  have hres :
                      (qT.app ⟨b'⟩).toFunctor.map ((rPZ.naturality uLoc).hom.toNatTrans.app (sPOf b s)) ≫
                        (qT.naturality uLoc).hom.toNatTrans.app ((rPZ.app ⟨b⟩).toFunctor.obj (sPOf b s)) ≫
                        (T.toSchPseudofunctor.map uLoc).toFunctor.map
                          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app (sPOf b s)) ≫
                        (rT.naturality uLoc).inv.toNatTrans.app
                          (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (sPOf b s)) =
                      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b'⟩)).hom.app
                          (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s)) ≫
                        (rT.app ⟨b'⟩).toFunctor.map
                          (((HodgeAtoms.schemeStackMap toSpec).naturality uLoc).hom.toNatTrans.app (sPOf b s)) := by
                    have hRcancel : ∀ {a₁ a₂ a₃ a₄ : T.toSchPseudofunctor.obj ⟨b'⟩}
                        (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (rh : a₃ ⟶ a₄) (ri : a₄ ⟶ a₃),
                        rh ≫ ri = 𝟙 a₃ →
                        (f₁ ≫ f₂ ≫ rh) ≫ ri = f₁ ≫ f₂ :=
                      fun f₁ f₂ rh ri hrr => by rw [Category.assoc, Category.assoc, hrr, Category.comp_id]
                    have hLassoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b'⟩}
                        (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (ri : a₄ ⟶ a₅),
                        f₁ ≫ f₂ ≫ f₃ ≫ ri = (f₁ ≫ f₂ ≫ f₃) ≫ ri :=
                      fun f₁ f₂ f₃ ri => by simp only [Category.assoc]
                    exact (hLassoc _ _ _ _).trans (h1.trans (hRcancel _ _ _ _ hrti))
                  exact hres)
            let θ : (K b').obj (sPOf b' (u.unop ≫ s)) ≅
                (K b').obj (((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s)) :=
              εOf b' (u.unop ≫ s) ≪≫
                hd_iso ≪≫
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qT rT u).mapIso (εOf b s).symm ≪≫
                Iso.symm hKnat
            let hsnd : sPOf b' (u.unop ≫ s) ≅
                ((schemeStack P).toSchPseudofunctor.map uLoc).toFunctor.obj (sPOf b s) :=
              Functor.FullyFaithful.preimageIso (Functor.FullyFaithful.ofFullyFaithful (K b')) θ
            refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso hfst hsnd ?_⟩
            have hθ : (rPZ.app ⟨b'⟩).toFunctor.map hsnd.hom = θ.hom.fst :=
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
                ((Functor.FullyFaithful.ofFullyFaithful (K b')).map_preimage θ.hom)
            have hθ_fst : θ.hom.fst =
                (εOf b' (u.unop ≫ s)).hom.fst ≫
                (wZ.app ⟨b'⟩).toFunctor.map hfst.hom ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map (εOf b s).inv.fst ≫
                (rPZ.naturality uLoc).inv.toNatTrans.app (sPOf b s) := by
              change (εOf b' (u.unop ≫ s)).hom.fst ≫
                  (((wZ.app ⟨b'⟩).toFunctor.map hfst.hom ≫ (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd) ≫
                    ((Z.toSchPseudofunctor.map uLoc).toFunctor.map (εOf b s).inv.fst ≫
                      (rPZ.naturality uLoc).inv.toNatTrans.app (sPOf b s))) = _
              simp only [Category.assoc]
            have hεi : (εOf b' (u.unop ≫ s)).inv.fst ≫ (εOf b' (u.unop ≫ s)).hom.fst = 𝟙 _ :=
              congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst (εOf b' (u.unop ≫ s)).inv_hom_id
            have hrhs : (εOf b' (u.unop ≫ s)).inv.fst ≫ (rPZ.app ⟨b'⟩).toFunctor.map hsnd.hom =
                (wZ.app ⟨b'⟩).toFunctor.map hfst.hom ≫
                (wZ.naturality uLoc).hom.toNatTrans.app cZ.snd ≫
                (Z.toSchPseudofunctor.map uLoc).toFunctor.map (εOf b s).inv.fst ≫
                (rPZ.naturality uLoc).inv.toNatTrans.app (sPOf b s) := by
              have h := congrArg ((εOf b' (u.unop ≫ s)).inv.fst ≫ ·) (hθ.trans hθ_fst)
              exact h.trans (by
                rw [← Category.assoc, hεi, Category.id_comp])
            exact hrhs.symm }

private theorem etale_iotaP_of_reps
    {Z T : StackInGroupoids.{u}} (qT : StackInGroupoids.Hom Z T)
    {S UT P WZ : Scheme.{u}}
    (uT : StackInGroupoids.Hom (schemeStack UT) T)
    (rT : StackInGroupoids.Hom (schemeStack S) T)
    (rPZ : StackInGroupoids.Hom (schemeStack P) Z)
    (toSpec : P ⟶ S)
    (αT : @Iso ((schemeStack P).toSchPseudofunctor ⟶ T.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (rPZ.vcomp qT) ((HodgeAtoms.schemeStackMap toSpec).vcomp rT))
    (hαT : ∀ b : Scheme.{u}ᵒᵖ,
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor ((schemeStack P).toSchPseudofunctor.obj ⟨b⟩)).obj
        ({ fst := (rPZ.app ⟨b⟩).toFunctor
           snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩) })).IsEquivalence)
    (wZ : StackInGroupoids.Hom (schemeStack WZ) Z)
    (RF : SpaceRep uT rT) (πF : EtalePresentation RF.space)
    (RZ : SpaceRep uT (wZ.vcomp qT)) (πZ : EtalePresentation RZ.space)
    (RPZ : SpaceRep wZ rPZ) (πPZ : EtalePresentation RPZ.space) :
    let g2 : πF.U ⟶ UT := yoneda.preimage (πF.a ≫ RF.toSource)
    let π : πZ.U ⟶ UT := yoneda.preimage (πZ.a ≫ RZ.toSource)
    let w1 : πPZ.U ⟶ WZ := yoneda.preimage (πPZ.a ≫ RPZ.toSource)
    let pWZ : πZ.U ⟶ WZ := yoneda.preimage (πZ.a ≫ RZ.toBase)
    let P2 : Scheme.{u} := Limits.pullback w1 pWZ
    let u2 : P2 ⟶ πZ.U := Limits.pullback.snd w1 pWZ
    let m2 : yoneda.obj P2 ⟶ RF.space := buildP2ToRF qT uT rT rPZ toSpec αT wZ RF RZ πZ RPZ πPZ
    let Ptilde : Scheme.{u} := πF.isEtaleAtlas.relativelyRepresentable.pullback m2
    let q3 : Ptilde ⟶ P2 := πF.isEtaleAtlas.relativelyRepresentable.snd m2
    let f3 : Ptilde ⟶ πF.U := πF.isEtaleAtlas.relativelyRepresentable.fst' m2
    ∀ (hcond3 : f3 ≫ g2 = (q3 ≫ u2) ≫ π),
      AlgebraicGeometry.Etale (Limits.pullback.lift f3 (q3 ≫ u2) hcond3) := by
  intro g2 π w1 pWZ P2 u2 m2 Ptilde q3 f3 hcond3
  let q2 : P2 ⟶ πPZ.U := Limits.pullback.fst w1 pWZ
  let Q : Scheme.{u} := Limits.pullback g2 π
  let p1 : Q ⟶ πF.U := Limits.pullback.fst g2 π
  let p2 : Q ⟶ πZ.U := Limits.pullback.snd g2 π
  let ιP : Ptilde ⟶ Q := Limits.pullback.lift f3 (q3 ≫ u2) hcond3
  let mQ : yoneda.obj Q ⟶ RPZ.space := buildQToRPZ qT uT rT rPZ toSpec αT hαT wZ RF πF RZ πZ RPZ
  let Ptilde' : Scheme.{u} := πPZ.isEtaleAtlas.relativelyRepresentable.pullback mQ
  let ιP' : Ptilde' ⟶ Q := πPZ.isEtaleAtlas.relativelyRepresentable.snd mQ
  let r1' : Ptilde' ⟶ πPZ.U := πPZ.isEtaleAtlas.relativelyRepresentable.fst' mQ
  have : AlgebraicGeometry.Etale ιP' := πPZ.isEtaleAtlas.etale_snd mQ
  let K (b : Scheme.{u}ᵒᵖ) :
      (schemeStack P).toSchPseudofunctor.obj ⟨b⟩ ⥤
      CategoryTheory.Limits.CategoricalPullback (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor ((schemeStack P).toSchPseudofunctor.obj ⟨b⟩)).obj
      ({ fst := (rPZ.app ⟨b⟩).toFunctor
         snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩) })
  letI (b : Scheme.{u}ᵒᵖ) : (K b).IsEquivalence := hαT b
  have heqW_of (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj P2).obj b) :
      (RZ.objOf (πZ.a.app b (s ≫ u2))).snd =
      (RPZ.objOf (πPZ.a.app b (s ≫ q2))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b).injective
    have hps : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b
        (RZ.objOf (πZ.a.app b (s ≫ u2))).snd = s ≫ u2 ≫ pWZ :=
      (RZ.toBase_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πZ.U ⟶ yoneda.obj WZ => η.app b (s ≫ u2))
          (yoneda.map_preimage (πZ.a ≫ RZ.toBase))
        exact h.symm.trans (by
          change (s ≫ u2) ≫ pWZ = s ≫ u2 ≫ pWZ
          exact Category.assoc _ _ _))
    have hws : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj WZ) b
        (RPZ.objOf (πPZ.a.app b (s ≫ q2))).fst = s ≫ q2 ≫ w1 :=
      (RPZ.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πPZ.U ⟶ yoneda.obj WZ => η.app b (s ≫ q2))
          (yoneda.map_preimage (πPZ.a ≫ RPZ.toSource))
        exact h.symm.trans (by
          change (s ≫ q2) ≫ w1 = s ≫ q2 ≫ w1
          exact Category.assoc _ _ _))
    rw [hps, hws]
    simp only [u2, q2, Limits.pullback.condition]
  have heqUT_of (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj Q).obj b) :
      (RZ.objOf (πZ.a.app b (s ≫ p2))).fst =
      (RF.objOf (πF.a.app b (s ≫ p1))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b).injective
    have hz : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
        (RZ.objOf (πZ.a.app b (s ≫ p2))).fst = s ≫ p2 ≫ π :=
      (RZ.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πZ.U ⟶ yoneda.obj UT => η.app b (s ≫ p2))
          (yoneda.map_preimage (πZ.a ≫ RZ.toSource))
        exact h.symm.trans (by
          change (s ≫ p2) ≫ π = s ≫ p2 ≫ π
          exact Category.assoc _ _ _))
    have hf : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
        (RF.objOf (πF.a.app b (s ≫ p1))).fst = s ≫ p1 ≫ g2 :=
      (RF.toSource_app b _).symm.trans (by
        have h := congrArg (fun η : yoneda.obj πF.U ⟶ yoneda.obj UT => η.app b (s ≫ p1))
          (yoneda.map_preimage (πF.a ≫ RF.toSource))
        exact h.symm.trans (by
          change (s ≫ p1) ≫ g2 = s ≫ p1 ≫ g2
          exact Category.assoc _ _ _))
    rw [hz, hf]
    simp only [p1, p2, Limits.pullback.condition]
  have hwF : yoneda.map f3 ≫ πF.a = yoneda.map q3 ≫ m2 := by
    rw [πF.isEtaleAtlas.relativelyRepresentable.map_fst']
    exact πF.isEtaleAtlas.relativelyRepresentable.w m2
  have hwQ : yoneda.map r1' ≫ πPZ.a = yoneda.map ιP' ≫ mQ := by
    rw [πPZ.isEtaleAtlas.relativelyRepresentable.map_fst']
    exact πPZ.isEtaleAtlas.relativelyRepresentable.w mQ
  have hsq_hom : yoneda.map (q3 ≫ q2) ≫ πPZ.a = yoneda.map ιP ≫ mQ := by
    apply NatTrans.ext; funext b; ext s
    have hZ_eq : (s ≫ ιP) ≫ p2 = (s ≫ q3) ≫ u2 := by
      rw [Category.assoc, Category.assoc]
      simp only [ιP, p2, Limits.pullback.lift_snd]
    have hF_eq : (s ≫ ιP) ≫ p1 = s ≫ f3 := by
      rw [Category.assoc]
      simp only [ιP, p1, Limits.pullback.lift_fst]
    let cZ := RZ.objOf (πZ.a.app b ((s ≫ q3) ≫ u2))
    let cP := RPZ.objOf (πPZ.a.app b ((s ≫ q3) ≫ q2))
    let cF := RF.objOf (πF.a.app b (s ≫ f3))
    let iso2 : (uT.app ⟨b⟩).toFunctor.obj cZ.fst ≅
        (rT.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) :=
      cZ.iso ≪≫
        (qT.app ⟨b⟩).toFunctor.mapIso
          ((wZ.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqW_of b (s ≫ q3))) ≪≫ cP.iso) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).app cP.snd
    let obj2 : CategoryTheory.Limits.CategoricalPullback (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
      { fst := cZ.fst
        snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd
        iso := iso2 }
    have hmF : πF.a.app b (s ≫ f3) = RF.pointOf obj2 :=
      congrArg (fun η : yoneda.obj Ptilde ⟶ RF.space => η.app b s) hwF
    haveI := RF.isEquivalence b
    let isoF : cF ≅ obj2 :=
      eqToIso (congrArg RF.objOf hmF) ≪≫ (RF.equiv b).asEquivalence.counitIso.app obj2
    let cZ_q := RZ.objOf (πZ.a.app b ((s ≫ ιP) ≫ p2))
    let cF_q := RF.objOf (πF.a.app b ((s ≫ ιP) ≫ p1))
    let hZq : cZ_q ≅ cZ := eqToIso (congrArg (fun k => RZ.objOf (πZ.a.app b k)) hZ_eq)
    let hFq : cF_q ≅ cF := eqToIso (congrArg (fun k => RF.objOf (πF.a.app b k)) hF_eq)
    let d_q : CategoryTheory.Limits.CategoricalPullback (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
      { fst := (wZ.app ⟨b⟩).toFunctor.obj cZ_q.snd
        snd := cF_q.snd
        iso := cZ_q.iso.symm ≪≫ (uT.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqUT_of b (s ≫ ιP))) ≪≫ cF_q.iso }
    let sP_q := (K b).inv.obj d_q
    let counit_q : (K b).obj sP_q ≅ d_q := (K b).asEquivalence.counitIso.app d_q
    let objQ_q : CategoryTheory.Limits.CategoricalPullback (wZ.app ⟨b⟩).toFunctor (rPZ.app ⟨b⟩).toFunctor :=
      { fst := cZ_q.snd
        snd := sP_q
        iso := { hom := counit_q.inv.fst, inv := counit_q.hom.fst
                 hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.inv_hom_id
                 inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.hom_inv_id } }
    have hdiscrUT : ∀ {x y : (schemeStack UT).toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y), p = q := by
      intro x y p q; rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
    let d_fst : (wZ.app ⟨b⟩).toFunctor.obj cZ_q.snd ≅ ((K b).obj cP.snd).fst :=
      (wZ.app ⟨b⟩).toFunctor.mapIso
        ({ hom := hZq.hom.snd, inv := hZq.inv.snd
           hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hZq.hom_inv_id
           inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hZq.inv_hom_id } ≪≫
          eqToIso (heqW_of b (s ≫ q3))) ≪≫ cP.iso
    let d_snd : cF_q.snd ≅ ((K b).obj cP.snd).snd :=
      { hom := hFq.hom.snd ≫ isoF.hom.snd, inv := isoF.inv.snd ≫ hFq.inv.snd
        hom_inv_id := by
          have hi : isoF.hom.snd ≫ isoF.inv.snd = 𝟙 _ :=
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd isoF.hom_inv_id
          have hf : hFq.hom.snd ≫ hFq.inv.snd = 𝟙 _ :=
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hFq.hom_inv_id
          have hcomp : ∀ {a₁ a₂ a₃ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
              (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (g' : a₃ ⟶ a₂) (f' : a₂ ⟶ a₁),
              g ≫ g' = 𝟙 a₂ → f ≫ f' = 𝟙 a₁ → (f ≫ g) ≫ g' ≫ f' = 𝟙 a₁ :=
            fun f g g' f' hg hf => by rw [Category.assoc, ← Category.assoc g g', hg, Category.id_comp, hf]
          exact hcomp _ _ _ _ hi hf
        inv_hom_id := by
          have hi : isoF.inv.snd ≫ isoF.hom.snd = 𝟙 _ :=
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd isoF.inv_hom_id
          have hf : hFq.inv.snd ≫ hFq.hom.snd = 𝟙 _ :=
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hFq.inv_hom_id
          have hcomp : ∀ {a₁ a₂ a₃ : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
              (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) (g' : a₃ ⟶ a₂) (f' : a₂ ⟶ a₁),
              g ≫ g' = 𝟙 a₂ → f ≫ f' = 𝟙 a₁ → (f ≫ g) ≫ g' ≫ f' = 𝟙 a₁ :=
            fun f g g' f' hg hf => by rw [Category.assoc, ← Category.assoc g g', hg, Category.id_comp, hf]
          exact hcomp _ _ _ _ hf hi }
    let d_to_K : d_q ≅ (K b).obj cP.snd :=
      CategoryTheory.Limits.CategoricalPullback.mkIso d_fst d_snd (by
        have hFq_w : (uT.app ⟨b⟩).toFunctor.map (hFq.hom.fst ≫ isoF.hom.fst) ≫
            obj2.iso.hom = cF_q.iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map (hFq.hom.snd ≫ isoF.hom.snd) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, isoF.hom.w,
            ← Category.assoc, hFq.hom.w, Category.assoc]
        have hZq_w : cZ_q.iso.hom ≫ (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) =
            (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ cZ.iso.hom := hZq.hom.w.symm
        have hUT_eq : eqToHom (heqUT_of b (s ≫ ιP)) ≫ (hFq.hom.fst ≫ isoF.hom.fst) = hZq.hom.fst :=
          hdiscrUT _ _
        have h2 : cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP))) ≫
            cF_q.iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map (hFq.hom.snd ≫ isoF.hom.snd) =
          cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ obj2.iso.hom := by
          have h := congrArg (fun x => cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP))) ≫ x) hFq_w.symm
          have hl : (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP))) ≫
                (uT.app ⟨b⟩).toFunctor.map (hFq.hom.fst ≫ isoF.hom.fst) =
              (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst :=
            (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg (uT.app ⟨b⟩).toFunctor.map hUT_eq)
          have hr : cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP))) ≫
                (uT.app ⟨b⟩).toFunctor.map (hFq.hom.fst ≫ isoF.hom.fst) ≫ obj2.iso.hom =
              cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ obj2.iso.hom := by
            rw [← Category.assoc ((uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP)))), hl]
          exact h.trans hr
        have hci : cZ_q.iso.inv ≫ cZ_q.iso.hom = 𝟙 _ := cZ_q.iso.inv_hom_id
        have h3 : cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ cZ.iso.hom =
            (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) := by
          have hcancel : ∀ {a₁ a₂ a₃ : T.toSchPseudofunctor.obj ⟨b⟩}
              (ci : a₁ ⟶ a₂) (ch : a₂ ⟶ a₁) (f : a₁ ⟶ a₃),
              ci ≫ ch = 𝟙 a₁ → ci ≫ ch ≫ f = f :=
            fun ci ch f h => by rw [← Category.assoc, h, Category.id_comp]
          exact (congrArg (cZ_q.iso.inv ≫ ·) hZq_w.symm).trans (hcancel _ _ _ hci)
        have hobj2 : obj2.iso.hom = cZ.iso.hom ≫
            (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ q3))) ≫ cP.iso.hom) ≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd := rfl
        have hL : (qT.app ⟨b⟩).toFunctor.map d_fst.hom ≫ ((K b).obj cP.snd).iso.hom =
            cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ obj2.iso.hom := by
          have hrhs : cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ obj2.iso.hom =
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) ≫
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ q3))) ≫ cP.iso.hom) ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).hom.app cP.snd := by
            have hassoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b⟩}
                (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
                f₁ ≫ f₂ ≫ f₃ ≫ f₄ = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ :=
              fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
            exact (hassoc _ _ _ _).trans (congrArg (· ≫ _) h3)
          have hdm : (qT.app ⟨b⟩).toFunctor.map d_fst.hom =
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) ≫
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ q3))) ≫ cP.iso.hom) :=
            (congrArg (qT.app ⟨b⟩).toFunctor.map
              ((congrArg (· ≫ cP.iso.hom) (CategoryTheory.Functor.map_comp _ _ _)).trans
                (Category.assoc _ _ _))).trans
              (CategoryTheory.Functor.map_comp _ _ _)
          rw [hdm, hrhs]
          exact Category.assoc _ _ _
        have htail_assoc : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b⟩}
            (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅),
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ :=
          fun f₁ f₂ f₃ f₄ => by simp only [Category.assoc]
        exact hL.trans (h2.symm.trans (htail_assoc _ _ _ _)))
    let θ : (K b).obj sP_q ≅ (K b).obj cP.snd := counit_q ≪≫ d_to_K
    let hsnd : sP_q ≅ cP.snd :=
      Functor.FullyFaithful.preimageIso (Functor.FullyFaithful.ofFullyFaithful (K b)) θ
    have hθ : (rPZ.app ⟨b⟩).toFunctor.map hsnd.hom = θ.hom.fst :=
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
        ((Functor.FullyFaithful.ofFullyFaithful (K b)).map_preimage θ.hom)
    let hfst : cZ_q.snd ≅ cP.fst :=
      { hom := hZq.hom.snd, inv := hZq.inv.snd
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hZq.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hZq.inv_hom_id } ≪≫
        eqToIso (heqW_of b (s ≫ q3))
    let isoRPZ : objQ_q ≅ cP :=
      CategoryTheory.Limits.CategoricalPullback.mkIso hfst hsnd (by
        rw [hθ]
        have hθ_fst : θ.hom.fst = counit_q.hom.fst ≫ ((wZ.app ⟨b⟩).toFunctor.map hfst.hom ≫ cP.iso.hom) := rfl
        rw [hθ_fst]
        have hci : counit_q.inv.fst ≫ counit_q.hom.fst = 𝟙 _ :=
          congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.inv_hom_id
        change (wZ.app ⟨b⟩).toFunctor.map hfst.hom ≫ cP.iso.hom =
          counit_q.inv.fst ≫ (counit_q.hom.fst ≫ (wZ.app ⟨b⟩).toFunctor.map hfst.hom ≫ cP.iso.hom)
        rw [← Category.assoc counit_q.inv.fst, hci, Category.id_comp])
    have heq_l : (yoneda.map (q3 ≫ q2) ≫ πPZ.a).app b s = πPZ.a.app b ((s ≫ q3) ≫ q2) := by
      change πPZ.a.app b (s ≫ q3 ≫ q2) = πPZ.a.app b ((s ≫ q3) ≫ q2)
      exact congrArg (πPZ.a.app b) (Category.assoc s q3 q2).symm
    have heq_r : (yoneda.map ιP ≫ mQ).app b s = RPZ.pointOf objQ_q := rfl
    exact heq_l.trans ((RPZ.pointOf_objOf (πPZ.a.app b ((s ≫ q3) ≫ q2))).symm.trans
      ((RPZ.pointOf_eq_iff.mpr ⟨isoRPZ.symm⟩).trans heq_r.symm))
  have hcond_inv : r1' ≫ w1 = (ιP' ≫ p2) ≫ pWZ := by
    apply yoneda.map_injective
    have hL : yoneda.map (r1' ≫ w1) = yoneda.map r1' ≫ πPZ.a ≫ RPZ.toSource := by
      rw [yoneda.map_comp]; exact congrArg (yoneda.map r1' ≫ ·) (yoneda.map_preimage _)
    have hR : yoneda.map ((ιP' ≫ p2) ≫ pWZ) = yoneda.map ιP' ≫ mQ ≫ RPZ.toSource := by
      apply NatTrans.ext; funext b; ext s
      change (s ≫ ιP' ≫ p2) ≫ pWZ = _
      dsimp only [mQ, buildQToRPZ, ConcreteCategory.comp_apply, TypeCat.hom_ofHom,
        NatTrans.comp_app, yoneda_map_app, Category.assoc]
      refine Eq.trans ?_ (RPZ.toSource_pointOf _).symm
      refine Eq.trans ?_ (RZ.toBase_app b _)
      have h := congrArg (fun η : yoneda.obj πZ.U ⟶ yoneda.obj WZ => η.app b ((s ≫ ιP') ≫ p2))
        (yoneda.map_preimage (πZ.a ≫ RZ.toBase))
      have hassoc_s : (s ≫ ιP' ≫ p2) ≫ pWZ = ((s ≫ ιP') ≫ p2) ≫ pWZ := by
        rw [Category.assoc s ιP' p2]
      exact hassoc_s.trans h
    have hmid : yoneda.map r1' ≫ πPZ.a ≫ RPZ.toSource = yoneda.map ιP' ≫ mQ ≫ RPZ.toSource := by
      rw [← Category.assoc, hwQ, Category.assoc]
    exact hL.trans (hmid.trans hR.symm)
  let lift2 : Ptilde' ⟶ P2 := Limits.pullback.lift r1' (ιP' ≫ p2) hcond_inv
  have hsq_inv : yoneda.map (ιP' ≫ p1) ≫ πF.a = yoneda.map lift2 ≫ m2 := by
    apply NatTrans.ext; funext b; ext s
    have hP_eq : (s ≫ lift2) ≫ q2 = s ≫ r1' := by
      rw [Category.assoc]; simp only [lift2, q2, Limits.pullback.lift_fst]
    have hZ_eq : (s ≫ lift2) ≫ u2 = (s ≫ ιP') ≫ p2 := by
      rw [Category.assoc, Category.assoc]; simp only [lift2, u2, Limits.pullback.lift_snd]
    let cZ_q := RZ.objOf (πZ.a.app b ((s ≫ ιP') ≫ p2))
    let cF_q := RF.objOf (πF.a.app b ((s ≫ ιP') ≫ p1))
    let d_q : CategoryTheory.Limits.CategoricalPullback (qT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
      { fst := (wZ.app ⟨b⟩).toFunctor.obj cZ_q.snd
        snd := cF_q.snd
        iso := cZ_q.iso.symm ≪≫ (uT.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqUT_of b (s ≫ ιP'))) ≪≫ cF_q.iso }
    let sP_q := (K b).inv.obj d_q
    let counit_q : (K b).obj sP_q ≅ d_q := (K b).asEquivalence.counitIso.app d_q
    let objQ_q : CategoryTheory.Limits.CategoricalPullback (wZ.app ⟨b⟩).toFunctor (rPZ.app ⟨b⟩).toFunctor :=
      { fst := cZ_q.snd
        snd := sP_q
        iso := { hom := counit_q.inv.fst, inv := counit_q.hom.fst
                 hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.inv_hom_id
                 inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.hom_inv_id } }
    have hmP : πPZ.a.app b (s ≫ r1') = RPZ.pointOf objQ_q :=
      congrArg (fun η : yoneda.obj Ptilde' ⟶ RPZ.space => η.app b s) hwQ
    haveI := RPZ.isEquivalence b
    let isoP : RPZ.objOf (πPZ.a.app b (s ≫ r1')) ≅ objQ_q :=
      eqToIso (congrArg RPZ.objOf hmP) ≪≫ (RPZ.equiv b).asEquivalence.counitIso.app objQ_q
    let cZ := RZ.objOf (πZ.a.app b ((s ≫ lift2) ≫ u2))
    let cP := RPZ.objOf (πPZ.a.app b ((s ≫ lift2) ≫ q2))
    let hZq : cZ ≅ cZ_q := eqToIso (congrArg (fun k => RZ.objOf (πZ.a.app b k)) hZ_eq)
    let hPq : cP ≅ RPZ.objOf (πPZ.a.app b (s ≫ r1')) :=
      eqToIso (congrArg (fun k => RPZ.objOf (πPZ.a.app b k)) hP_eq)
    let isoP' : cP ≅ objQ_q := hPq ≪≫ isoP
    let iso2 : (uT.app ⟨b⟩).toFunctor.obj cZ.fst ≅
        (rT.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd) :=
      cZ.iso ≪≫
        (qT.app ⟨b⟩).toFunctor.mapIso
          ((wZ.app ⟨b⟩).toFunctor.mapIso (eqToIso (heqW_of b (s ≫ lift2))) ≪≫ cP.iso) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αT ⟨b⟩)).app cP.snd
    let obj2 : CategoryTheory.Limits.CategoricalPullback (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
      { fst := cZ.fst
        snd := ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj cP.snd
        iso := iso2 }
    let hsndP : cP.snd ≅ sP_q :=
      { hom := isoP'.hom.snd, inv := isoP'.inv.snd
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd isoP'.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd isoP'.inv_hom_id }
    let hKiso : (K b).obj cP.snd ≅ d_q := (K b).mapIso hsndP ≪≫ counit_q
    let hfstF : cZ.fst ≅ cF_q.fst :=
      { hom := hZq.hom.fst, inv := hZq.inv.fst
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hZq.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hZq.inv_hom_id } ≪≫
        eqToIso (heqUT_of b (s ≫ ιP'))
    let hsndF : obj2.snd ≅ cF_q.snd :=
      { hom := hKiso.hom.snd, inv := hKiso.inv.snd
        hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hKiso.hom_inv_id
        inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd hKiso.inv_hom_id }
    let isoRF : obj2 ≅ cF_q :=
      CategoryTheory.Limits.CategoricalPullback.mkIso hfstF hsndF (by
        have hdiscrW : ∀ {x y : (schemeStack WZ).toSchPseudofunctor.obj ⟨b⟩} (p q : x ⟶ y), p = q := by
          intro x y p q; rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl
        have hWeq : eqToHom (heqW_of b (s ≫ lift2)) ≫ isoP'.hom.fst = hZq.hom.snd := hdiscrW _ _
        have hKfst : hKiso.hom.fst = cP.iso.inv ≫ (wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst := by
          have hw := isoP'.hom.w
          have hci : cP.iso.inv ≫ cP.iso.hom = 𝟙 _ := cP.iso.inv_hom_id
          have hce : counit_q.inv.fst ≫ counit_q.hom.fst = 𝟙 _ :=
            congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst counit_q.inv_hom_id
          have h1 : cP.iso.hom ≫ (rPZ.app ⟨b⟩).toFunctor.map isoP'.hom.snd ≫ counit_q.hom.fst =
              (wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst := by
            have h := congrArg (· ≫ counit_q.hom.fst) hw.symm
            have hL : (cP.iso.hom ≫ (rPZ.app ⟨b⟩).toFunctor.map isoP'.hom.snd) ≫ counit_q.hom.fst =
                cP.iso.hom ≫ (rPZ.app ⟨b⟩).toFunctor.map isoP'.hom.snd ≫ counit_q.hom.fst :=
              Category.assoc _ _ _
            have hR : ((wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst ≫ counit_q.inv.fst) ≫ counit_q.hom.fst =
                (wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst := by
              rw [Category.assoc, hce, Category.comp_id]
            exact hL.symm.trans (h.trans hR)
          have h2 := congrArg (cP.iso.inv ≫ ·) h1
          rw [← Category.assoc, hci, Category.id_comp] at h2
          exact h2
        have hKw : (qT.app ⟨b⟩).toFunctor.map hKiso.hom.fst ≫ d_q.iso.hom =
            ((K b).obj cP.snd).iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map hKiso.hom.snd :=
          hKiso.hom.w
        have hZhom : cZ.iso.hom ≫ (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) =
            (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ cZ_q.iso.hom := hZq.hom.w.symm
        have hci_q : cZ_q.iso.hom ≫ cZ_q.iso.inv = 𝟙 _ := cZ_q.iso.hom_inv_id
        have hLHS : (uT.app ⟨b⟩).toFunctor.map hfstF.hom ≫ cF_q.iso.hom =
            (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫
            (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom := by
          change (uT.app ⟨b⟩).toFunctor.map (hZq.hom.fst ≫ eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom = _
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
        have hRHS : obj2.iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map hsndF.hom =
            (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫
            (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom := by
          have h1 : obj2.iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map hsndF.hom =
              cZ.iso.hom ≫
                (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫
                ((K b).obj cP.snd).iso.hom ≫ (rT.app ⟨b⟩).toFunctor.map hKiso.hom.snd :=
            (Category.assoc _ _ _).trans (congrArg (cZ.iso.hom ≫ ·) (Category.assoc _ _ _))
          have h2 : (qT.app ⟨b⟩).toFunctor.map
                ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫
                (qT.app ⟨b⟩).toFunctor.map hKiso.hom.fst =
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd) := by
            refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg (qT.app ⟨b⟩).toFunctor.map ?_)
            have hmid := congrArg
              (((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫ ·) hKfst
            have hciP : cP.iso.hom ≫ cP.iso.inv = 𝟙 _ := cP.iso.hom_inv_id
            have hcancel :
                ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫
                  (cP.iso.inv ≫ (wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst) =
                (wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫
                  (wZ.app ⟨b⟩).toFunctor.map isoP'.hom.fst := by
              have hcancelP : ∀ {a₁ a₂ a₃ a₄ : Z.toSchPseudofunctor.obj ⟨b⟩}
                  (e : a₁ ⟶ a₂) (ch : a₂ ⟶ a₃) (ci : a₃ ⟶ a₂) (f : a₂ ⟶ a₄),
                  ch ≫ ci = 𝟙 a₂ → (e ≫ ch) ≫ ci ≫ f = e ≫ f :=
                fun e ch ci f h => by rw [Category.assoc, ← Category.assoc ch ci, h, Category.id_comp]
              exact hcancelP _ _ _ _ hciP
            exact hmid.trans (hcancel.trans
              ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                (congrArg (wZ.app ⟨b⟩).toFunctor.map hWeq)))
          have h3 : (cZ.iso.hom ≫ (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd)) ≫
                d_q.iso.hom =
              (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫
                (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom := by
            refine (congrArg (· ≫ d_q.iso.hom) hZhom).trans ?_
            have hr : ((uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫ cZ_q.iso.hom) ≫
                  (cZ_q.iso.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom) =
                (uT.app ⟨b⟩).toFunctor.map hZq.hom.fst ≫
                  (uT.app ⟨b⟩).toFunctor.map (eqToHom (heqUT_of b (s ≫ ιP'))) ≫ cF_q.iso.hom := by
              rw [Category.assoc, ← Category.assoc cZ_q.iso.hom cZ_q.iso.inv, hci_q, Category.id_comp]
            exact hr
          have h4 : cZ.iso.hom ≫
                (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫
                (qT.app ⟨b⟩).toFunctor.map hKiso.hom.fst ≫ d_q.iso.hom =
              (cZ.iso.hom ≫ (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map hZq.hom.snd)) ≫
                d_q.iso.hom := by
            have hwrap : ∀ {a₁ a₂ a₃ a₄ a₅ : T.toSchPseudofunctor.obj ⟨b⟩}
                (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (g : a₂ ⟶ a₄),
                f₂ ≫ f₃ = g → f₁ ≫ f₂ ≫ f₃ ≫ f₄ = (f₁ ≫ g) ≫ f₄ :=
              fun f₁ f₂ f₃ f₄ g h => by rw [← h]; simp only [Category.assoc]
            exact hwrap _ _ _ _ _ h2
          exact h1.trans ((congrArg (fun x => cZ.iso.hom ≫
              (qT.app ⟨b⟩).toFunctor.map ((wZ.app ⟨b⟩).toFunctor.map (eqToHom (heqW_of b (s ≫ lift2))) ≫ cP.iso.hom) ≫ x)
              hKw.symm).trans (h4.trans h3))
        exact hLHS.trans hRHS.symm)
    have heq_l : (yoneda.map (ιP' ≫ p1) ≫ πF.a).app b s = πF.a.app b ((s ≫ ιP') ≫ p1) := by
      change πF.a.app b (s ≫ ιP' ≫ p1) = πF.a.app b ((s ≫ ιP') ≫ p1)
      exact congrArg (πF.a.app b) (Category.assoc s ιP' p1).symm
    have heq_r : (yoneda.map lift2 ≫ m2).app b s = RF.pointOf obj2 := rfl
    exact heq_l.trans ((RF.pointOf_objOf (πF.a.app b ((s ≫ ιP') ≫ p1))).symm.trans
      ((RF.pointOf_eq_iff.mpr ⟨isoRF.symm⟩).trans heq_r.symm))
  let pbQ := πPZ.isEtaleAtlas.relativelyRepresentable.isPullback' mQ
  let pb2 := πF.isEtaleAtlas.relativelyRepresentable.isPullback' m2
  let hom : Ptilde ⟶ Ptilde' := yoneda.preimage (pbQ.lift (yoneda.map (q3 ≫ q2)) (yoneda.map ιP) hsq_hom)
  let inv : Ptilde' ⟶ Ptilde := yoneda.preimage (pb2.lift (yoneda.map (ιP' ≫ p1)) (yoneda.map lift2) hsq_inv)
  have hhom_r1 : hom ≫ r1' = q3 ≫ q2 :=
    yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_preimage]
      exact pbQ.lift_fst _ _ _)
  have hhom_ιP : hom ≫ ιP' = ιP :=
    yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_preimage]
      exact pbQ.lift_snd _ _ _)
  have hinv_f3 : inv ≫ f3 = ιP' ≫ p1 :=
    yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_preimage]
      exact pb2.lift_fst _ _ _)
  have hinv_q3 : inv ≫ q3 = lift2 :=
    yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_preimage]
      exact pb2.lift_snd _ _ _)
  have hhi : hom ≫ inv = 𝟙 Ptilde := by
    apply yoneda.map_injective
    apply pb2.hom_ext
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv_f3, ← yoneda.map_comp,
        ← Category.assoc, hhom_ιP, yoneda.map_id, Category.id_comp]
      change yoneda.map (ιP ≫ p1) = yoneda.map f3
      exact congrArg yoneda.map (Limits.pullback.lift_fst _ _ _)
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv_q3, yoneda.map_id, Category.id_comp,
        ← yoneda.map_comp]
      apply congrArg yoneda.map
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, hhom_r1]
      · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hhom_ιP]
        exact Limits.pullback.lift_snd f3 (q3 ≫ u2) hcond3
  have hih : inv ≫ hom = 𝟙 Ptilde' := by
    apply yoneda.map_injective
    apply pbQ.hom_ext
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hhom_r1, ← yoneda.map_comp,
        ← Category.assoc, hinv_q3, yoneda.map_id, Category.id_comp]
      change yoneda.map (lift2 ≫ q2) = yoneda.map r1'
      exact congrArg yoneda.map (Limits.pullback.lift_fst _ _ _)
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hhom_ιP, yoneda.map_id, Category.id_comp,
        ← yoneda.map_comp]
      apply congrArg yoneda.map
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, hinv_f3]
      · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, hinv_q3]
        exact Limits.pullback.lift_snd r1' (ιP' ≫ p2) hcond_inv
  have : IsIso hom := ⟨⟨inv, hhi, hih⟩⟩
  have : AlgebraicGeometry.Etale hom := inferInstance
  change AlgebraicGeometry.Etale ιP
  rw [← hhom_ιP]
  infer_instance

private theorem isReduced_of_surjective_of_isArtinianRing_of_isReduced
    {A B : Type u} [CommRing A] [CommRing B] [IsArtinianRing A] [_root_.IsReduced A]
    (f : A →+* B) (hf : Function.Surjective f) : _root_.IsReduced B := by
  classical
  let e : A ≃+* ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal :=
    (IsArtinianRing.equivPi A).toRingEquiv
  letI (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let I : Ideal (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    (RingHom.ker f).map e.toRingHom
  have hIrad : I.IsRadical := by
    intro x ⟨n, hn⟩
    let s : Finset (MaximalSpectrum A) :=
      Finset.univ.filter (fun m => ∀ y ∈ I, y m = 0)
    have hmem : ∀ z, z ∈ I ↔ ∀ m ∈ s, z m = 0 := by
      intro z
      constructor
      · intro hz m hm
        exact (Finset.mem_filter.mp hm).2 z hz
      · intro hz
        have hsingle : ∀ m, m ∉ s → Pi.single m (1 : A ⧸ m.asIdeal) ∈ I := by
          intro m hm
          have : ∃ y ∈ I, y m ≠ 0 := by
            by_contra h
            push Not at h
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
          obtain ⟨y, hyI, hym⟩ := this
          have hmul : Pi.single m (y m)⁻¹ * y = Pi.single m 1 := by
            funext j
            by_cases hj : j = m
            · subst hj; simp [inv_mul_cancel₀ hym]
            · simp [hj]
          rw [← hmul]
          exact I.mul_mem_left _ hyI
        have hdecomp : z = ∑ m ∈ Finset.univ.filter (· ∉ s),
            Pi.single m (z m) := by
          funext j
          simp only [Finset.sum_apply]
          by_cases hj : j ∈ s
          · rw [hz j hj]
            symm
            apply Finset.sum_eq_zero
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact Pi.single_eq_of_ne (fun h => by subst h; exact hm hj) _
          · rw [Finset.sum_eq_single j]
            · simp
            · intro m _ hm; exact Pi.single_eq_of_ne hm.symm _
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h
        rw [hdecomp]
        apply I.sum_mem
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have : Pi.single m (z m) =
            (Pi.single m (z m) : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) *
              Pi.single m 1 := by
          funext j
          by_cases hj : j = m
          · subst hj; simp
          · simp [hj]
        rw [this]
        exact I.mul_mem_left _ (hsingle m hm)
    refine (hmem x).mpr fun m hm => ?_
    have hpow : (x m) ^ n = 0 := by
      have := (hmem (x ^ n)).mp hn m hm
      simpa only [Pi.pow_apply] using this
    exact eq_zero_of_pow_eq_zero hpow
  constructor
  intro b ⟨n, hn⟩
  obtain ⟨a, rfl⟩ := hf b
  have ha : e a ^ n ∈ I := by
    change e a ^ n ∈ (RingHom.ker f).map e.toRingHom
    rw [← map_pow]
    exact Ideal.mem_map_of_mem e.toRingHom (by
      change f (a ^ n) = 0
      rw [map_pow]
      exact hn)
  have haI : e a ∈ I := hIrad ⟨n, ha⟩
  change e a ∈ (RingHom.ker f).map e.toRingHom at haI
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at haI
  obtain ⟨a', ha'ker, ha'eq⟩ := haI
  have : a' = a := e.injective ha'eq
  subst this
  exact ha'ker

private theorem isSeparable_of_isReduced_tensorProduct_self
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [_root_.IsReduced (TensorProduct K L L)] :
    Algebra.IsSeparable K L := by
  classical
  let E := separableClosure K L
  haveI : IsPurelyInseparable E L := inferInstance
  haveI : IsArtinianRing (TensorProduct K L L) :=
    IsArtinianRing.of_finite L (TensorProduct K L L)
  let q : TensorProduct K L L →ₐ[K] TensorProduct E L L :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := E) (S := E) (A := L) (B := L)).restrictScalars K)
      ((Algebra.TensorProduct.includeRight (R := E) (A := L) (B := L)).restrictScalars K)
      (fun _ _ => Commute.all _ _)
  have hqsurj : Function.Surjective q := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero q⟩
    | tmul a b =>
      refine ⟨TensorProduct.tmul K a b, ?_⟩
      simp [q]
    | add x y hx hy =>
      obtain ⟨ax, hax⟩ := hx
      obtain ⟨ay, hay⟩ := hy
      exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
  haveI : _root_.IsReduced (TensorProduct E L L) :=
    isReduced_of_surjective_of_isArtinianRing_of_isReduced q.toRingHom hqsurj
  have hrange : (algebraMap E L).range = ⊤ := by
    have : Nontrivial (TensorProduct E L L) := by
      have : Function.Injective (algebraMap E (TensorProduct E L L)) := by
        let μ : TensorProduct E L L →ₐ[E] L := Algebra.TensorProduct.lmul' E
        exact Function.Injective.of_comp (f := μ) (by
          have : (⇑μ ∘ ⇑(algebraMap E (TensorProduct E L L))) = ⇑(algebraMap E L) := by
            funext a; exact μ.commutes a
          rw [this]
          exact (algebraMap E L).injective)
      exact this.nontrivial
    rw [← top_le_iff]
    intro x _
    obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem E (ringExpChar E) x
    have : ExpChar (TensorProduct E L L) (ringExpChar E) :=
      expChar_of_injective_ringHom (algebraMap E _).injective (ringExpChar E)
    have hnil : (TensorProduct.tmul E (1 : L) x - TensorProduct.tmul E x (1 : L)) ^
        (ringExpChar E) ^ n = 0 := by
      rw [sub_pow_expChar_pow, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_pow, one_pow]
      obtain ⟨r, hr⟩ := hn
      rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
    have H : TensorProduct.tmul E (1 : L) x = TensorProduct.tmul E x (1 : L) :=
      sub_eq_zero.mp (IsNilpotent.eq_zero ⟨_, hnil⟩)
    by_cases h' : LinearIndependent E ![1, x]
    · have h := h'.linearIndepOn_id
      let S := h.extend (Set.subset_univ _)
      let a : S := ⟨1, h.subset_extend _ (by simp)⟩
      have ha : Module.Basis.extend h a = 1 := by simp [Module.Basis.extend_apply_self, a]
      let b : S := ⟨x, h.subset_extend _ (by simp)⟩
      have hb : Module.Basis.extend h b = x := by simp [Module.Basis.extend_apply_self, b]
      by_cases e : a = b
      · obtain rfl : (1 : L) = x := congrArg Subtype.val e
        exact ⟨1, map_one _⟩
      have hbad := DFunLike.congr_fun
        (congrArg ((Module.Basis.extend h).tensorProduct (Module.Basis.extend h)).repr H) (a, b)
      simp only [Module.Basis.tensorProduct_repr_tmul_apply, ← ha, ← hb, Module.Basis.repr_self,
        smul_eq_mul, Finsupp.single_apply, e, Ne.symm e, ↓reduceIte, mul_one, mul_zero,
        one_ne_zero] at hbad
    · rw [LinearIndependent.pair_iff] at h'
      simp only [not_forall, not_and, exists_prop] at h'
      obtain ⟨a, b, e, hab⟩ := h'
      have hbunit : IsUnit b := by
        rw [isUnit_iff_ne_zero]
        rintro rfl
        rw [zero_smul, ← Algebra.algebraMap_eq_smul_one, add_zero,
          (injective_iff_map_eq_zero' _).mp (algebraMap E L).injective] at e
        cases hab e rfl
      refine ⟨-hbunit.unit⁻¹ * a, ?_⟩
      rw [map_mul, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
        eq_neg_iff_add_eq_zero.mpr e, smul_neg, neg_smul, neg_neg, smul_smul,
        hbunit.val_inv_mul, one_smul]
  rw [← separableClosure.eq_top_iff]
  ext x
  have : x ∈ (algebraMap E L).range := by rw [hrange]; trivial
  obtain ⟨⟨y, hy⟩, rfl⟩ := this
  simpa using hy

private theorem isReduced_tensorProduct_self_of_baseChange_equiv_pi
    {K Ω R : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [CommRing R] [Algebra K R] [Module.Finite K R]
    {ι : Type u} [Finite ι]
    (e : TensorProduct K Ω R ≃ₐ[Ω] (ι → Ω)) :
    _root_.IsReduced (TensorProduct K R R) := by
  classical
  let ψ : TensorProduct K R R →ₐ[K] (ι × ι → Ω) :=
    Algebra.TensorProduct.lift
      { toFun := fun r p => e (TensorProduct.tmul K 1 r) p.1
        map_one' := by funext p; exact congrFun (map_one e) p.1
        map_mul' := by
          intro r s; funext p
          have : TensorProduct.tmul K (1 : Ω) (r * s) =
              TensorProduct.tmul K 1 r * TensorProduct.tmul K 1 s := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [this, map_mul]
          rfl
        map_zero' := by funext p; simp
        map_add' := by intro r s; funext p; rw [TensorProduct.tmul_add, map_add]; rfl
        commutes' := by
          intro k; funext p
          have : TensorProduct.tmul K (1 : Ω) (algebraMap K R k) =
              algebraMap Ω (TensorProduct K Ω R) (algebraMap K Ω k) := by
            change TensorProduct.tmul K (1 : Ω) (algebraMap K R k) =
              TensorProduct.tmul K (algebraMap K Ω k) 1
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rw [this, AlgEquiv.commutes]
          rfl }
      { toFun := fun r p => e (TensorProduct.tmul K 1 r) p.2
        map_one' := by funext p; exact congrFun (map_one e) p.2
        map_mul' := by
          intro r s; funext p
          have : TensorProduct.tmul K (1 : Ω) (r * s) =
              TensorProduct.tmul K 1 r * TensorProduct.tmul K 1 s := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [this, map_mul]
          rfl
        map_zero' := by funext p; simp
        map_add' := by intro r s; funext p; rw [TensorProduct.tmul_add, map_add]; rfl
        commutes' := by
          intro k; funext p
          have : TensorProduct.tmul K (1 : Ω) (algebraMap K R k) =
              algebraMap Ω (TensorProduct K Ω R) (algebraMap K Ω k) := by
            change TensorProduct.tmul K (1 : Ω) (algebraMap K R k) =
              TensorProduct.tmul K (algebraMap K Ω k) 1
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rw [this, AlgEquiv.commutes]
          rfl }
      (fun _ _ => Commute.all _ _)
  have hψinj : Function.Injective ψ := by
    let b := Module.Basis.ofVectorSpace K R
    have hb : ∀ x : TensorProduct K R R,
        (∀ i j, (b.tensorProduct b).repr x (i, j) = 0) → x = 0 := by
      intro x hx
      apply (b.tensorProduct b).repr.injective
      ext ⟨i, j⟩
      simpa using hx i j
    let θ : TensorProduct K R R →ₐ[K]
        TensorProduct Ω (TensorProduct K Ω R) (TensorProduct K Ω R) :=
      Algebra.TensorProduct.lift
        (((Algebra.TensorProduct.includeLeft (R := Ω) (S := Ω) (A := TensorProduct K Ω R)
            (B := TensorProduct K Ω R)).restrictScalars K).comp
          (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)))
        (((Algebra.TensorProduct.includeRight (R := Ω) (A := TensorProduct K Ω R)
            (B := TensorProduct K Ω R)).restrictScalars K).comp
          (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)))
        (fun _ _ => Commute.all _ _)
    let ec : TensorProduct Ω (TensorProduct K Ω R) (TensorProduct K Ω R) ≃ₐ[Ω]
        TensorProduct Ω (ι → Ω) (ι → Ω) :=
      Algebra.TensorProduct.congr e e
    have hfac : ∀ y : TensorProduct K R R, ∀ p : ι × ι,
        ψ y p =
          (TensorProduct.lift
            (LinearMap.mk₂ Ω (fun (u v : ι → Ω) => u p.1 * v p.2)
              (fun _ _ _ => by simp [add_mul])
              (fun _ _ _ => by simp [mul_assoc])
              (fun _ _ _ => by simp [mul_add])
              (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))) (ec (θ y)) := by
      intro y p
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul r s => simp [ψ, θ, ec]
      | add a c ha hc => simp [ha, hc]
    have hθinj : Function.Injective θ := by
      intro y₁ y₂ hy
      have hsub : θ (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
      apply sub_eq_zero.mp
      apply hb
      intro i j
      have hcoord := DFunLike.congr_fun
        (congrArg ((b.baseChange Ω).tensorProduct (b.baseChange Ω)).repr hsub) (i, j)
      have hmap_eq : ∀ z : TensorProduct K R R,
          ((b.baseChange Ω).tensorProduct (b.baseChange Ω)).repr (θ z) (i, j) =
            algebraMap K Ω ((b.tensorProduct b).repr z (i, j)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul r s =>
          simp only [θ, AlgHom.coe_comp, Algebra.TensorProduct.lift_tmul,
            Function.comp_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            Module.Basis.tensorProduct_repr_tmul_apply]
          have hbc : ∀ (x : R) (k : _),
              (b.baseChange Ω).repr (TensorProduct.tmul K (1 : Ω) x) k =
                algebraMap K Ω (b.repr x k) := by
            intro x k
            rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
          rw [hbc, hbc, smul_eq_mul, smul_eq_mul, map_mul]
        | add a c ha hc => simp [map_add, ha, hc]
      rw [hmap_eq, map_zero] at hcoord
      exact (algebraMap K Ω).injective (by rw [map_zero]; exact hcoord)
    letI : Fintype ι := Fintype.ofFinite ι
    have hpi : ∀ z : TensorProduct Ω (ι → Ω) (ι → Ω),
        (∀ p : ι × ι,
          (TensorProduct.lift
            (LinearMap.mk₂ Ω (fun (u v : ι → Ω) => u p.1 * v p.2)
              (fun _ _ _ => by simp [add_mul])
              (fun _ _ _ => by simp [mul_assoc])
              (fun _ _ _ => by simp [mul_add])
              (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))) z = 0) → z = 0 := by
      intro z hz
      let bp : Module.Basis ι Ω (ι → Ω) := Pi.basisFun Ω ι
      apply (bp.tensorProduct bp).repr.injective
      ext ⟨i, j⟩
      have heval : ∀ w : TensorProduct Ω (ι → Ω) (ι → Ω),
          (bp.tensorProduct bp).repr w (i, j) =
            (TensorProduct.lift
              (LinearMap.mk₂ Ω (fun (u v : ι → Ω) => u i * v j)
                (fun _ _ _ => by simp [add_mul])
                (fun _ _ _ => by simp [mul_assoc])
                (fun _ _ _ => by simp [mul_add])
                (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))) w := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          simp only [bp, Module.Basis.tensorProduct_repr_tmul_apply, Pi.basisFun_repr,
            smul_eq_mul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          ring
        | add a c ha hc => simp [map_add, ha, hc]
      rw [heval, hz (i, j)]
      rfl
    intro x y hxy
    have hsub : ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    apply sub_eq_zero.mp
    apply hθinj
    rw [map_zero]
    apply ec.injective
    rw [map_zero]
    apply hpi
    intro p
    rw [← hfac (x - y) p, hsub]
    rfl
  exact ⟨fun x hx => hψinj (by rw [map_zero]; exact (hx.map ψ).eq_zero)⟩

private theorem isEtale_of_finite_of_baseChange_equiv_pi
    {K Ω R : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [CommRing R] [Algebra K R] [Module.Finite K R]
    {ι : Type u} [Finite ι]
    (e : TensorProduct K Ω R ≃ₐ[Ω] (ι → Ω)) :
    Algebra.Etale K R := by
  classical
  have : _root_.IsReduced (TensorProduct K R R) :=
    isReduced_tensorProduct_self_of_baseChange_equiv_pi e
  have : IsArtinianRing (TensorProduct K R R) :=
    IsArtinianRing.of_finite K (TensorProduct K R R)
  have : _root_.IsReduced R := by
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)) := by
      let b := Module.Basis.ofVectorSpace K R
      intro r s hrs
      have hsub : TensorProduct.tmul K (1 : Ω) (r - s) = 0 := by
        rw [TensorProduct.tmul_sub]
        exact sub_eq_zero.mpr hrs
      apply sub_eq_zero.mp
      apply b.repr.injective
      ext k
      have hcoord := DFunLike.congr_fun (congrArg (b.baseChange Ω).repr hsub) k
      rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, map_zero] at hcoord
      exact (algebraMap K Ω).injective (by simpa only [Finsupp.zero_apply, map_zero] using hcoord)
    exact ⟨fun r hr => hinj (by
      rw [map_zero]
      exact e.injective (by
        rw [map_zero]
        exact (hr.map (e.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := R)).toRingHom)).eq_zero))⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  letI (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let eR : R ≃ₐ[K] ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
    AlgEquiv.ofCommutes (e := (IsArtinianRing.equivPi R).toRingEquiv) (fun k => by funext m; rfl)
  exact (Algebra.Etale.iff_exists_algEquiv_prod (K := K) (A := R)).mpr
    ⟨MaximalSpectrum R, inferInstance, fun m => R ⧸ m.asIdeal, inferInstance, inferInstance, eR,
      fun m => by
        let q : TensorProduct K R R →ₐ[K] TensorProduct K (R ⧸ m.asIdeal) (R ⧸ m.asIdeal) :=
          Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K m.asIdeal) (Ideal.Quotient.mkₐ K m.asIdeal)
        have hqsurj : Function.Surjective q := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul a b =>
            obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
            obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
            exact ⟨TensorProduct.tmul K ra rb, rfl⟩
          | add x y hx hy =>
            obtain ⟨ax, hax⟩ := hx
            obtain ⟨ay, hay⟩ := hy
            exact ⟨ax + ay, by rw [map_add, hax, hay]⟩
        have : _root_.IsReduced (TensorProduct K (R ⧸ m.asIdeal) (R ⧸ m.asIdeal)) :=
          isReduced_of_surjective_of_isArtinianRing_of_isReduced q.toRingHom hqsurj
        have : Module.Finite K (R ⧸ m.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m.asIdeal).toLinearMap
            Ideal.Quotient.mk_surjective
        exact ⟨inferInstance, isSeparable_of_isReduced_tensorProduct_self⟩⟩

private theorem isOpenImmersion_fromSpecResidueField_of_isFinite_isReduced
    {κ : Type u} [Field κ] {V : Scheme.{u}} [IsAffine V]
    (f : V ⟶ Spec (CommRingCat.of κ)) [IsFinite f] [AlgebraicGeometry.IsReduced V]
    (y : V) :
    AlgebraicGeometry.IsOpenImmersion (V.fromSpecResidueField y) := by
  classical
  let R := Γ(V, ⊤)
  letI : Algebra κ R :=
    ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ f.appTop).hom.toAlgebra
  have hfinR : Module.Finite κ R := by
    have hf : (f.app ⊤).hom.Finite :=
      ((AlgebraicGeometry.isFinite_iff f).mp inferInstance).2 ⊤ (isAffineOpen_top _)
    have hinv_surj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom :=
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of κ)).inv).mp
        inferInstance).2
    have hfg : ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ f.appTop).hom.Finite :=
      RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ hinv_surj)
    exact hfg
  have : IsArtinianRing R := IsArtinianRing.of_finite κ R
  have : _root_.IsReduced R := inferInstance
  letI (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let e : R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
    (IsArtinianRing.equivPi R).toRingEquiv
  let yS : Spec R := V.isoSpec.hom.base y
  have hyMax : yS.asIdeal.IsMaximal :=
    IsArtinianRing.isMaximal_of_isPrime yS.asIdeal
  let m₀ : MaximalSpectrum R := ⟨yS.asIdeal, hyMax⟩
  let idem : R := e.symm (Pi.single m₀ 1)
  haveI : IsLocalization.Away idem (R ⧸ m₀.asIdeal) := by
    refine
      { map_units := ?_
        surj := ?_
        exists_of_eq := ?_ }
    · intro ⟨v, k, hk⟩
      have hvk : v = idem ^ k := hk.symm
      change IsUnit (Ideal.Quotient.mk m₀.asIdeal v)
      rw [hvk, map_pow]
      have hidem : Ideal.Quotient.mk m₀.asIdeal idem = 1 := by
        have h : e idem m₀ = (Pi.single m₀ (1 : R ⧸ m₀.asIdeal) : ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal) m₀ :=
          congrFun (e.apply_symm_apply (Pi.single m₀ (1 : R ⧸ m₀.asIdeal))) m₀
        rw [Pi.single_eq_same] at h
        have hdef : e idem m₀ = Ideal.Quotient.mk m₀.asIdeal idem := rfl
        exact hdef.symm.trans h
      rw [hidem, one_pow]
      exact isUnit_one
    · intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨(r, ⟨1, Submonoid.one_mem _⟩), ?_⟩
      simp
    · intro x y hxy
      have hdiff : x - y ∈ m₀.asIdeal := Ideal.Quotient.eq.mp hxy
      refine ⟨⟨idem, 1, pow_one idem⟩, ?_⟩
      change idem * x = idem * y
      rw [← sub_eq_zero, ← mul_sub]
      apply e.injective
      rw [map_zero, map_mul]
      funext m
      have he : e idem = Pi.single m₀ 1 := e.apply_symm_apply _
      rw [Pi.mul_apply, he]
      by_cases hm : m = m₀
      · subst hm
        rw [Pi.single_eq_same, one_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hdiff
      · rw [Pi.single_eq_of_ne hm, zero_mul]
        rfl
  let i : Spec (CommRingCat.of (R ⧸ m₀.asIdeal)) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m₀.asIdeal))
  have : AlgebraicGeometry.IsOpenImmersion i :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (R := R) (S := R ⧸ m₀.asIdeal) idem
  let g : Spec (CommRingCat.of (R ⧸ m₀.asIdeal)) ⟶ V := i ≫ V.isoSpec.inv
  let x₀ : Spec (CommRingCat.of (R ⧸ m₀.asIdeal)) := IsLocalRing.closedPoint (R ⧸ m₀.asIdeal)
  have hy_eq : g.base x₀ = y := by
    have hi : i.base x₀ = yS := by
      apply PrimeSpectrum.ext
      ext r
      change Ideal.Quotient.mk m₀.asIdeal r ∈
        IsLocalRing.maximalIdeal (R ⧸ m₀.asIdeal) ↔ r ∈ m₀.asIdeal
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    change V.isoSpec.inv.base (i.base x₀) = y
    rw [hi]
    change (V.isoSpec.hom ≫ V.isoSpec.inv).base y = y
    rw [V.isoSpec.hom_inv_id]; rfl
  have hres_iso : IsIso ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).residue x₀) := by
    have hbot :
        IsLocalRing.maximalIdeal ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).presheaf.stalk x₀) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp (by
        have heq := (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of (R ⧸ m₀.asIdeal)))
        exact heq.commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField (R ⧸ m₀.asIdeal)))
    refine (ConcreteCategory.isIso_iff_bijective
      ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).residue x₀)).mpr
      ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b hab
    have hmem :
        a - b ∈ IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).presheaf.stalk x₀) :=
      Ideal.Quotient.eq.mp hab
    rw [hbot, Ideal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hfrom_iso : IsIso ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).fromSpecResidueField x₀) := by
    change IsIso (Spec.map ((Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).residue x₀) ≫
      (Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).fromSpecStalk x₀)
    rw [← AlgebraicGeometry.Spec_stalkClosedPointIso]
    infer_instance
  have hfac :
      V.fromSpecResidueField y =
        Spec.map (V.residueFieldCongr hy_eq).hom ≫
          Spec.map (inv (g.residueFieldMap x₀)) ≫
            (Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).fromSpecResidueField x₀ ≫ g := by
    have hmap :=
      AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g x₀
    have h1 :
        V.fromSpecResidueField (g.base x₀) =
          Spec.map (inv (g.residueFieldMap x₀)) ≫
            (Spec (CommRingCat.of (R ⧸ m₀.asIdeal))).fromSpecResidueField x₀ ≫ g := by
      rw [← hmap, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id,
        Category.id_comp]
    rw [← h1]
    exact (AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField hy_eq).symm
  rw [hfac]
  infer_instance

private theorem isSeparable_of_etale_self_pullback
    {κ : Type u} [Field κ] {F UT : Scheme.{u}}
    (g1 : F ⟶ Spec (CommRingCat.of κ)) (g2 : F ⟶ UT)
    [AlgebraicGeometry.Etale g1]
    (hF_field : ∀ y : F, IsField (F.presheaf.stalk y))
    (hUT_field : ∀ y : F, IsField (UT.presheaf.stalk (g2.base y)))
    (hself : AlgebraicGeometry.Etale (Limits.pullback.fst g2 g2))
    (y : F) :
    letI : Algebra (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y) :=
      (g2.stalkMap y).hom.toAlgebra
    Algebra.IsSeparable (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y) := by
  classical
  -- Step 1: `jF : Spec κ(y) ⟶ F` is an open immersion.
  have hjF_open : AlgebraicGeometry.IsOpenImmersion (F.fromSpecResidueField y) := by
    obtain ⟨V, hVaff, hyV, -⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
    have : IsAffine V.toScheme := hVaff
    have : AlgebraicGeometry.Etale (V.ι ≫ g1) := inferInstance
    have : IsFinite (V.ι ≫ g1) :=
      Stacks.AlgebraicGeometry.isFinite_of_isAffine_of_etale_over_field (f := V.ι ≫ g1)
    have : AlgebraicGeometry.IsReduced V.toScheme :=
      Stacks.AlgebraicGeometry.isReduced_of_etale (V.ι ≫ g1)
    let yV : V.toScheme := ⟨y, hyV⟩
    have hV_open : AlgebraicGeometry.IsOpenImmersion (V.toScheme.fromSpecResidueField yV) :=
      isOpenImmersion_fromSpecResidueField_of_isFinite_isReduced (V.ι ≫ g1) yV
    have hmap := AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField V.ι yV
    have : AlgebraicGeometry.IsOpenImmersion (F.fromSpecResidueField (V.ι.base yV)) := by
      have : F.fromSpecResidueField (V.ι.base yV) =
          Spec.map (inv (V.ι.residueFieldMap yV)) ≫
            V.toScheme.fromSpecResidueField yV ≫ V.ι := by
        rw [← hmap, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id,
          Category.id_comp]
      rw [this]
      infer_instance
    exact this
  let u : UT := g2.base y
  let jF : Spec (F.residueField y) ⟶ F := F.fromSpecResidueField y
  let jU : Spec (UT.residueField u) ⟶ UT := UT.fromSpecResidueField u
  have : Mono jU := by
    have hdesc :
        Mono (Limits.Sigma.desc (fun z : ({u} : Set UT) => UT.fromSpecResidueField z.val)) :=
      Stacks.AlgebraicGeometry.mono_sigmaDesc_fromSpecResidueField UT {u}
    have hι :
        Limits.Sigma.ι (fun z : ({u} : Set UT) => Spec (UT.residueField z.val)) ⟨u, rfl⟩ ≫
          Limits.Sigma.desc (fun z : ({u} : Set UT) => UT.fromSpecResidueField z.val) = jU :=
      Limits.Sigma.ι_comp_desc _ _
    rw [← hι]
    infer_instance
  let φ : UT.residueField u ⟶ F.residueField y := g2.residueFieldMap y
  -- Step 2: `S := Spec κ(y) ×_{UT} Spec κ(y)` is étale over `Spec κ(y)`.
  let P1 : Scheme.{u} := Limits.pullback g2 (jF ≫ g2)
  let p1_snd : P1 ⟶ Spec (F.residueField y) := Limits.pullback.snd g2 (jF ≫ g2)
  have hP1_et : AlgebraicGeometry.Etale p1_snd := by
    let eP1 : P1 ≅ Limits.pullback jF (Limits.pullback.fst g2 g2) :=
      Limits.pullbackSymmetry g2 (jF ≫ g2) ≪≫ (Limits.pullbackRightPullbackFstIso g2 g2 jF).symm
    have hp_eq : p1_snd = eP1.hom ≫ Limits.pullback.fst jF (Limits.pullback.fst g2 g2) := by
      simp [eP1, p1_snd]
    rw [hp_eq]
    infer_instance
  let S : Scheme.{u} := Limits.pullback (jF ≫ g2) (jF ≫ g2)
  let s_to_P1 : S ⟶ P1 :=
    Limits.pullback.map (jF ≫ g2) (jF ≫ g2) g2 (jF ≫ g2) jF (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  have hs_open : AlgebraicGeometry.IsOpenImmersion s_to_P1 := by
    let eS : S ≅ Limits.pullback jF (Limits.pullback.fst g2 (jF ≫ g2)) :=
      (Limits.pullbackRightPullbackFstIso g2 (jF ≫ g2) jF).symm
    have hs_eq : s_to_P1 = eS.hom ≫ Limits.pullback.snd jF (Limits.pullback.fst g2 (jF ≫ g2)) := by
      ext <;> simp [eS, s_to_P1]
    rw [hs_eq]
    infer_instance
  let s_snd : S ⟶ Spec (F.residueField y) := Limits.pullback.snd (jF ≫ g2) (jF ≫ g2)
  have hs_snd_eq : s_snd = s_to_P1 ≫ p1_snd := by simp [s_snd, s_to_P1, p1_snd]
  have hs_et : AlgebraicGeometry.Etale s_snd := by
    rw [hs_snd_eq]
    infer_instance
  -- Step 3: Since `jU` is mono, `S ≅ Spec κ(y) ×_{Spec κ(u)} Spec κ(y) ≅ Spec (κ(y) ⊗_{κ(u)} κ(y))`.
  have hcomp_eq : Spec.map φ ≫ jU = jF ≫ g2 :=
    AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g2 y
  letI : Algebra (UT.residueField u) (F.residueField y) := φ.hom.toAlgebra
  let T : Scheme.{u} := Spec (CommRingCat.of
    (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y)))
  let inl : F.residueField y ⟶ CommRingCat.of
      (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y)) :=
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := UT.residueField u) (S := UT.residueField u)
        (A := F.residueField y) (B := F.residueField y)).toRingHom
  let inr : F.residueField y ⟶ CommRingCat.of
      (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y)) :=
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := UT.residueField u)
        (A := F.residueField y) (B := F.residueField y)).toRingHom
  let t_snd : T ⟶ Spec (F.residueField y) := Spec.map inr
  have hpush : CategoryTheory.IsPushout φ φ inl inr := by
    have hcond : φ ≫ inl = φ ≫ inr := by
      apply CommRingCat.hom_ext
      ext r
      change (algebraMap (UT.residueField u) (F.residueField y) r) ⊗ₜ[UT.residueField u] 1 =
        1 ⊗ₜ[UT.residueField u] (algebraMap (UT.residueField u) (F.residueField y) r)
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
    let desc (s : Limits.PushoutCocone φ φ) :
        CommRingCat.of
          (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y)) ⟶ s.pt :=
      letI : Algebra (UT.residueField u) s.pt := (φ ≫ s.inl).hom.toAlgebra
      CommRingCat.ofHom (Algebra.TensorProduct.lift
        ({ toRingHom := s.inl.hom, commutes' := fun _ => rfl } :
          F.residueField y →ₐ[UT.residueField u] s.pt)
        ({ toRingHom := s.inr.hom, commutes' := fun r =>
            congrArg (fun m => m r) s.condition.symm } :
          F.residueField y →ₐ[UT.residueField u] s.pt)
        (fun _ _ => Commute.all _ _)).toRingHom
    refine CategoryTheory.IsPushout.of_isColimit
      (Limits.PushoutCocone.IsColimit.mk hcond desc (fun s => ?_) (fun s => ?_)
        (fun s m hm1 hm2 => ?_))
    · apply CommRingCat.hom_ext; refine RingHom.ext fun a => ?_
      letI : Algebra (UT.residueField u) s.pt := (φ ≫ s.inl).hom.toAlgebra
      change (desc s) (a ⊗ₜ[UT.residueField u] 1) = s.inl a
      simp [desc]
    · apply CommRingCat.hom_ext; refine RingHom.ext fun b => ?_
      letI : Algebra (UT.residueField u) s.pt := (φ ≫ s.inl).hom.toAlgebra
      change (desc s) (1 ⊗ₜ[UT.residueField u] b) = s.inr b
      simp [desc]
    · apply CommRingCat.hom_ext; refine RingHom.ext fun z => ?_
      letI : Algebra (UT.residueField u) s.pt := (φ ≫ s.inl).hom.toAlgebra
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        have ha := congrArg (fun q => q a) hm1
        have hb := congrArg (fun q => q b) hm2
        have ht : a ⊗ₜ[UT.residueField u] b =
            (a ⊗ₜ[UT.residueField u] (1 : F.residueField y)) *
              ((1 : F.residueField y) ⊗ₜ[UT.residueField u] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change m (a ⊗ₜ[UT.residueField u] b) = (desc s) (a ⊗ₜ[UT.residueField u] b)
        rw [ht, map_mul, map_mul]
        have hda : (desc s) (a ⊗ₜ[UT.residueField u] (1 : F.residueField y)) = s.inl a := by
          simp [desc]
        have hdb : (desc s) ((1 : F.residueField y) ⊗ₜ[UT.residueField u] b) = s.inr b := by
          simp [desc]
        rw [hda, hdb]
        exact congrArg₂ (· * ·) ha hb
      | add x y hx hy =>
        simp only [map_add, hx, hy]
  have hpb_T : IsPullback (Spec.map inl) t_snd (Spec.map φ) (Spec.map φ) :=
    AlgebraicGeometry.isPullback_SpecMap_of_isPushout φ φ inl inr hpush
  let e1 : S ≅ Limits.pullback (Spec.map φ) (Spec.map φ) :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst (jF ≫ g2) (jF ≫ g2))
        (Limits.pullback.snd (jF ≫ g2) (jF ≫ g2))
        (by
          rw [← cancel_mono jU, Category.assoc, Category.assoc, hcomp_eq]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst (Spec.map φ) (Spec.map φ))
        (Limits.pullback.snd (Spec.map φ) (Spec.map φ))
        (by
          rw [← hcomp_eq, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ jU) Limits.pullback.condition)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  let eST : S ≅ T := e1 ≪≫ hpb_T.isoPullback.symm
  haveI ht_et : AlgebraicGeometry.Etale t_snd := by
    have ht_eq : t_snd = eST.inv ≫ s_snd := by
      have h : eST.hom ≫ t_snd = s_snd := by
        dsimp [eST, e1, t_snd, s_snd]
        simp
      rw [← h, Iso.inv_hom_id_assoc]
    rw [ht_eq]
    infer_instance
  -- Step 4: `κ(y) ⊗_{κ(u)} κ(y)` is finite over `κ(y)` and reduced, so `κ(y)` is finite separable over `κ(u)`.
  have ht_fin : IsFinite t_snd :=
    @Stacks.AlgebraicGeometry.isFinite_of_isAffine_of_etale_over_field (F.residueField y) _
      T t_snd inferInstance ht_et
  have ht_red : AlgebraicGeometry.IsReduced T :=
    @Stacks.AlgebraicGeometry.isReduced_of_etale T (Spec (F.residueField y)) t_snd ht_et inferInstance
  have hfin_inr : inr.hom.Finite := by
    have hf : (t_snd.app ⊤).hom.Finite :=
      ((AlgebraicGeometry.isFinite_iff t_snd).mp ht_fin).2 ⊤ (isAffineOpen_top _)
    have hsurj_inv : Function.Surjective (Scheme.ΓSpecIso (F.residueField y)).inv.hom :=
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (F.residueField y)).inv).mp
        inferInstance).2
    let R_T : CommRingCat.{u} := CommRingCat.of
      (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y))
    have hsurj_hom : Function.Surjective (Scheme.ΓSpecIso R_T).hom.hom :=
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso R_T).hom).mp inferInstance).2
    have hcomp := RingHom.Finite.comp (RingHom.Finite.of_surjective _ hsurj_hom)
      (RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ hsurj_inv))
    have heq_map :
        ((Scheme.ΓSpecIso (F.residueField y)).inv ≫ t_snd.app ⊤ ≫
          (Scheme.ΓSpecIso R_T).hom).hom = inr.hom := by
      simp [t_snd]
    exact heq_map ▸ hcomp
  have hfin_KL : Module.Finite (UT.residueField u) (F.residueField y) := by
    let K := UT.residueField u
    let L := F.residueField y
    have hfin_left_rh : inl.hom.Finite := by
      have hcomm_surj :
          Function.Surjective (Algebra.TensorProduct.comm K L L).toRingEquiv.toRingHom :=
        (Algebra.TensorProduct.comm K L L).surjective
      have heq :
          inl.hom = (Algebra.TensorProduct.comm K L L).toRingEquiv.toRingHom.comp inr.hom := by
        ext x; rfl
      rw [heq]
      exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ hcomm_surj) hfin_inr
    have hfin_left : Module.Finite L (TensorProduct K L L) :=
      (RingHom.finite_algebraMap (A := L) (B := TensorProduct K L L)).mp hfin_left_rh
    let b := Module.Basis.ofVectorSpace K L
    let bL := b.baseChange L
    obtain ⟨s, hs⟩ := hfin_left.fg_top
    let Tfin : Finset _ := s.biUnion (fun t => (bL.repr t).support)
    have hsub : ∀ i, i ∈ Tfin := by
      intro i
      have hmem : (1 : L) ⊗ₜ[K] b i ∈ Submodule.span L (s : Set (TensorProduct K L L)) := by
        rw [hs]; exact Submodule.mem_top
      have hsup : (bL.repr ((1 : L) ⊗ₜ[K] b i)).support ⊆ Tfin := by
        refine Submodule.span_induction (fun t ht => ?_) ?_ ?_ ?_ hmem
        · intro j hj
          exact Finset.mem_biUnion.mpr ⟨t, ht, hj⟩
        · simp
        · intro x y _ _ hx hy j hj
          rw [map_add] at hj
          exact (Finset.mem_union.mp (Finsupp.support_add hj)).elim (hx ·) (hy ·)
        · intro r x _ hx j hj
          have hnz : (bL.repr (r • x)) j ≠ 0 := Finsupp.mem_support_iff.mp hj
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hnz
          exact hx (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hnz))
      have hi_mem : i ∈ (bL.repr ((1 : L) ⊗ₜ[K] b i)).support := by
        rw [Finsupp.mem_support_iff, Module.Basis.baseChange_repr_tmul, b.repr_self,
          Finsupp.single_eq_same, Algebra.smul_def, map_one, mul_one]
        exact one_ne_zero
      exact hsup hi_mem
    have : Finite (Module.Basis.ofVectorSpaceIndex K L) :=
      Finite.of_injective (fun i => (⟨i, hsub i⟩ : Tfin)) (fun _ _ h => congrArg Subtype.val h)
    exact Module.Finite.of_basis b
  have hred_tp :
      _root_.IsReduced
        (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y)) :=
    let R_T : CommRingCat.{u} := CommRingCat.of
      (TensorProduct (UT.residueField u) (F.residueField y) (F.residueField y))
    Stacks.isReduced_of_ringEquiv (Scheme.ΓSpecIso R_T).commRingCatIsoToRingEquiv.symm
      (inferInstance : _root_.IsReduced Γ(Spec R_T, ⊤))
  have hsep_res : Algebra.IsSeparable (UT.residueField u) (F.residueField y) :=
    isSeparable_of_isReduced_tensorProduct_self
  -- Step 5: Transfer along the residue-field isomorphisms `O_{UT, u} ≅ κ(u)` and `O_{F, y} ≅ κ(y)`.
  have hresU_iso : IsIso (UT.residue u) := by
    have hbot : IsLocalRing.maximalIdeal (UT.presheaf.stalk u) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp (hUT_field y)
    refine (ConcreteCategory.isIso_iff_bijective (UT.residue u)).mpr
      ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b hab
    have hmem : a - b ∈ IsLocalRing.maximalIdeal (UT.presheaf.stalk u) :=
      Ideal.Quotient.eq.mp hab
    rw [hbot, Ideal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hresF_iso : IsIso (F.residue y) := by
    have hbot : IsLocalRing.maximalIdeal (F.presheaf.stalk y) = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp (hF_field y)
    refine (ConcreteCategory.isIso_iff_bijective (F.residue y)).mpr
      ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b hab
    have hmem : a - b ∈ IsLocalRing.maximalIdeal (F.presheaf.stalk y) :=
      Ideal.Quotient.eq.mp hab
    rw [hbot, Ideal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  let eU : UT.presheaf.stalk u ≃+* UT.residueField u :=
    (asIso (UT.residue u)).commRingCatIsoToRingEquiv
  let eF : F.presheaf.stalk y ≃+* F.residueField y :=
    (asIso (F.residue y)).commRingCatIsoToRingEquiv
  have hcomm : ∀ x : UT.presheaf.stalk u, eF (g2.stalkMap y x) = φ (eU x) := by
    intro x
    exact congrArg (fun m => m x) (AlgebraicGeometry.Scheme.residue_residueFieldMap g2 y).symm
  letI : Algebra (UT.presheaf.stalk u) (F.presheaf.stalk y) := (g2.stalkMap y).hom.toAlgebra
  letI : Field (UT.presheaf.stalk u) := (hUT_field y).toField
  letI : Field (F.presheaf.stalk y) := (hF_field y).toField
  have hfin_stalk : Module.Finite (UT.presheaf.stalk u) (F.presheaf.stalk y) := by
    obtain ⟨s, hs⟩ := hfin_KL.fg_top
    refine ⟨⟨s.image eF.symm, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have hmem : eF x ∈ Submodule.span (UT.residueField u) (s : Set (F.residueField y)) := by
      rw [hs]; exact Submodule.mem_top
    have hx : ∀ z ∈ Submodule.span (UT.residueField u) (s : Set (F.residueField y)),
        eF.symm z ∈ Submodule.span (UT.presheaf.stalk u)
          (s.image eF.symm : Set (F.presheaf.stalk y)) := by
      intro z hz
      refine Submodule.span_induction (fun t ht => ?_) ?_ ?_ ?_ hz
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eF.symm ht))
      · simp only [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        simp only [map_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have : eF.symm (r • a) = eU.symm r • eF.symm a := by
          apply eF.injective
          rw [eF.apply_symm_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
            eF.apply_symm_apply]
          change φ r * a = eF (g2.stalkMap y (eU.symm r)) * a
          rw [hcomm, eU.apply_symm_apply]
        rw [this]; exact Submodule.smul_mem _ _ ha
    simpa only [eF.symm_apply_apply] using hx (eF x) hmem
  refine ⟨fun x => ?_⟩
  have hsep_x : IsSeparable (UT.residueField u) (eF x) :=
    hsep_res.isSeparable' (eF x)
  have hmin : minpoly (UT.residueField u) (eF x) =
      (minpoly (UT.presheaf.stalk u) x).map eU.toRingHom := by
    apply (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
    · have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := UT.presheaf.stalk u) x)
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eU).toMulEquiv).mpr hirr
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hsq : (algebraMap (UT.residueField u) (F.residueField y)).comp eU.toRingHom =
          eF.toRingHom.comp (algebraMap (UT.presheaf.stalk u) (F.presheaf.stalk y)) := by
        ext r; exact (hcomm r).symm
      rw [hsq]
      have hev := Polynomial.hom_eval₂ (minpoly (UT.presheaf.stalk u) x)
        (algebraMap (UT.presheaf.stalk u) (F.presheaf.stalk y)) eF.toRingHom x
      change Polynomial.eval₂
          (eF.toRingHom.comp (algebraMap (UT.presheaf.stalk u) (F.presheaf.stalk y)))
          (eF.toRingHom x) (minpoly (UT.presheaf.stalk u) x) = 0
      rw [← hev]
      change eF (Polynomial.aeval x (minpoly (UT.presheaf.stalk u) x)) = 0
      rw [minpoly.aeval, map_zero]
    · exact (minpoly.monic (Algebra.IsIntegral.isIntegral (R := UT.presheaf.stalk u) x)).map _
  exact (Polynomial.separable_map eU.toRingHom).mp (hmin ▸ hsep_x)

/-- If a finite-dimensional `Ω`-algebra `B` admits `|G|` distinct `Ω`-algebra
homomorphisms to `Ω` and `finrank Ω B ≤ |G|`, then CRT gives `B ≃ₐ[Ω] (G → Ω)`. -/
private noncomputable def algEquivPiOfInjectiveEval
    {Ω B G : Type*} [Field Ω] [CommRing B] [Algebra Ω B] [Fintype G]
    (hfin : Module.Finite Ω B)
    (ev : G → (B →ₐ[Ω] Ω))
    (hinj : Function.Injective ev)
    (hdim : Module.finrank Ω B ≤ Fintype.card G) :
    B ≃ₐ[Ω] (G → Ω) := by
  classical
  let φ : B →ₐ[Ω] (G → Ω) := AlgHom.pi ev
  have hsurj : Function.Surjective φ := by
    let I : G → Ideal B := fun g => RingHom.ker (ev g).toRingHom
    have hcop : Pairwise (Function.onFun IsCoprime I) := by
      intro g₁ g₂ hne
      have hev_ne : ev g₁ ≠ ev g₂ := fun h => hne (hinj h)
      have ⟨x, hx⟩ : ∃ x : B, ev g₁ x ≠ ev g₂ x := by
        by_contra h
        push Not at h
        exact hev_ne (AlgHom.ext h)
      have hm1 : (I g₁).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (ev g₁).toRingHom fun c =>
          ⟨algebraMap Ω B c, (ev g₁).commutes c⟩
      have hm2 : (I g₂).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (ev g₂).toRingHom fun c =>
          ⟨algebraMap Ω B c, (ev g₂).commutes c⟩
      have hneI : I g₁ ≠ I g₂ := by
        intro hI
        have hmem1 : x - algebraMap Ω B (ev g₁ x) ∈ I g₁ := by
          change ev g₁ (x - algebraMap Ω B (ev g₁ x)) = 0
          rw [map_sub, (ev g₁).commutes]
          exact sub_self (ev g₁ x)
        rw [hI] at hmem1
        have hmem2 : ev g₂ x - ev g₁ x = 0 := by
          simpa [I, map_sub, (ev g₂).commutes] using hmem1
        exact hx (sub_eq_zero.mp hmem2).symm
      exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hm1 hm2 hneI)
    let hcrt := Ideal.quotientInfRingEquivPiQuotient I hcop
    intro f
    let q : ∀ g : G, B ⧸ I g := fun g => Ideal.Quotient.mk (I g) (algebraMap Ω B (f g))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (hcrt.symm q)
    refine ⟨b, funext fun g => ?_⟩
    have hq_eq : Ideal.Quotient.mk (I g) b = q g := by
      have h := congrFun (hcrt.apply_symm_apply q) g
      rw [← hb] at h
      exact (Ideal.quotientInfRingEquivPiQuotient_mk_apply hcop b g).symm.trans h
    have hmem : b - algebraMap Ω B (f g) ∈ I g := Ideal.Quotient.eq.mp hq_eq
    have hev0 : ev g (b - algebraMap Ω B (f g)) = 0 := hmem
    rw [map_sub, (ev g).commutes, sub_eq_zero] at hev0
    exact hev0
  have hbij : Function.Bijective φ := by
    have hlin_surj : Function.Surjective φ.toLinearMap := hsurj
    have hle : Module.finrank Ω (G → Ω) ≤ Module.finrank Ω B :=
      LinearMap.finrank_le_finrank_of_surjective hlin_surj
    have hcard : Module.finrank Ω (G → Ω) = Fintype.card G := Module.finrank_pi Ω
    have heq : Module.finrank Ω B = Module.finrank Ω (G → Ω) :=
      le_antisymm (hdim.trans_eq hcard.symm) hle
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hlin_surj |>
      fun hinj' => ⟨hinj', hsurj⟩
  exact AlgEquiv.ofBijective φ hbij

/-- If `B` is an Artinian `R`-algebra and `κ` is a field with `R →+* κ` having every
element of `κ` of the form `r / s` with `s` mapping to a nonzero element of `κ`, then
`b ↦ b ⊗ 1 : B → B ⊗_R κ` is surjective. -/
private theorem surjective_baseChange_residueField_of_isArtinianRing
    {R B κ : Type*} [CommRing R] [CommRing B] [Field κ]
    [Algebra R B] [Algebra R κ] [IsArtinianRing B]
    (hfrac : ∀ c : κ, ∃ r s : R, algebraMap R κ s ≠ 0 ∧
      c * algebraMap R κ s = algebraMap R κ r) :
    Function.Surjective (fun b : B => b ⊗ₜ[R] (1 : κ)) := by
  classical
  letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  obtain ⟨d, hd⟩ := IsArtinianRing.isNilpotent_nilradical B
  have hnil : nilradical B = ⨅ m : MaximalSpectrum B, m.asIdeal := by
    rw [nilradical_eq_sInf]
    exact le_antisymm
      (le_iInf fun m => sInf_le m.isMaximal.isPrime)
      (le_sInf fun P hP => by
        haveI : P.IsPrime := hP
        have hPm : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
        exact iInf_le (fun m : MaximalSpectrum B => m.asIdeal) ⟨P, hPm⟩)
  let I : MaximalSpectrum B → Ideal B := fun m => m.asIdeal ^ d
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro m₁ m₂ hne
    have hm : IsCoprime m₁.asIdeal m₂.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne m₁.isMaximal m₂.isMaximal
          (fun h => hne (MaximalSpectrum.ext h)))
    exact hm.pow
  have hinf_bot : ⨅ m : MaximalSpectrum B, I m = ⊥ := by
    have hprod_le : (∏ m : MaximalSpectrum B, m.asIdeal) ^ d ≤ nilradical B ^ d := by
      apply Ideal.pow_right_mono
      rw [hnil]
      exact Ideal.prod_le_inf.trans (by simp [Finset.inf_eq_iInf])
    rw [hd, Ideal.zero_eq_bot, le_bot_iff] at hprod_le
    have hinf_eq_prod : ∏ m : MaximalSpectrum B, I m = ⨅ m : MaximalSpectrum B, I m := by
      have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
        (fun i _ j _ hij => hcop hij)
      simpa only [Finset.mem_univ, iInf_true] using h
    rw [← hinf_eq_prod]
    have hpow_prod : (∏ m : MaximalSpectrum B, m.asIdeal) ^ d = ∏ m : MaximalSpectrum B, I m :=
      (Finset.prod_pow Finset.univ d (fun m : MaximalSpectrum B => m.asIdeal)).symm
    exact hpow_prod ▸ hprod_le
  let e : B ≃+* ∀ m : MaximalSpectrum B, B ⧸ I m :=
    ((Ideal.quotEquivOfEq hinf_bot).trans (RingEquiv.quotientBot B)).symm.trans
      (Ideal.quotientInfRingEquivPiQuotient I hcop)
  have he_apply : ∀ (b : B) (m : MaximalSpectrum B), e b m = Ideal.Quotient.mk (I m) b := by
    intro b m
    exact Ideal.quotientInfRingEquivPiQuotient_mk_apply hcop b m
  have hunit_of_notMem : ∀ (m : MaximalSpectrum B) (a : B),
      a ∉ m.asIdeal → IsUnit (Ideal.Quotient.mk (I m) a) := by
    intro m a ha
    have hcop_a : Ideal.span {a} ⊔ m.asIdeal = ⊤ := by
      by_contra hne
      have hle : m.asIdeal ≤ Ideal.span {a} ⊔ m.asIdeal := le_sup_right
      have heq := m.isMaximal.eq_of_le hne hle
      exact ha (heq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    have hcop_pow : IsCoprime (Ideal.span {a}) (I m) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hcop_a).pow_right
    obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop_pow
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (I m) c) ?_
    rw [← map_mul, mul_comm a c]
    have hsub : c * a - 1 ∈ I m := by
      have : c * a - 1 = -y := by linear_combination hxy
      rw [this]
      exact (I m).neg_mem hy
    simpa only [map_one] using Ideal.Quotient.eq.mpr hsub
  have hstep_div : ∀ (b : B) (s : R), algebraMap R κ s ≠ 0 →
      ∃ b' : B, b' ⊗ₜ[R] (1 : κ) = b ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by
    intro b s hs
    let u_fn : ∀ m : MaximalSpectrum B, B ⧸ I m := fun m =>
      if hm : algebraMap R B s ∈ m.asIdeal then 0
      else ((hunit_of_notMem m (algebraMap R B s) hm).unit⁻¹ : (B ⧸ I m)ˣ)
    let bad_fn : ∀ m : MaximalSpectrum B, B ⧸ I m := fun m =>
      if algebraMap R B s ∈ m.asIdeal then 1 else 0
    let u : B := e.symm u_fn
    let bad : B := e.symm bad_fn
    have hus : u * algebraMap R B s = 1 - bad := by
      apply e.injective
      funext m
      rw [map_mul, map_sub, map_one, Pi.mul_apply, Pi.sub_apply]
      have hu : e u m = u_fn m := congrFun (e.apply_symm_apply u_fn) m
      have hbad : e bad m = bad_fn m := congrFun (e.apply_symm_apply bad_fn) m
      rw [hu, hbad]
      by_cases hm : algebraMap R B s ∈ m.asIdeal
      · simp [u_fn, bad_fn, hm]
      · simp only [u_fn, bad_fn, hm, ↓reduceDIte, ↓reduceIte, sub_zero]
        have hs_eq : e (algebraMap R B s) m = Ideal.Quotient.mk (I m) (algebraMap R B s) :=
          he_apply (algebraMap R B s) m
        rw [hs_eq]
        exact Units.inv_mul (hunit_of_notMem m (algebraMap R B s) hm).unit
    have hbad_nil : bad * (algebraMap R B s) ^ d = 0 := by
      apply e.injective
      funext m
      rw [map_mul, map_pow, map_zero, Pi.mul_apply]
      have hbad : e bad m = bad_fn m := congrFun (e.apply_symm_apply bad_fn) m
      rw [hbad]
      by_cases hm : algebraMap R B s ∈ m.asIdeal
      · simp only [bad_fn, hm, ↓reduceIte, one_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm d)
      · simp [bad_fn, hm]
    have hbad_zero : (b * bad) ⊗ₜ[R] (algebraMap R κ s)⁻¹ = 0 := by
      have hs_d : algebraMap R κ (s ^ d) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero d hs
      calc (b * bad) ⊗ₜ[R] (algebraMap R κ s)⁻¹
          = (b * bad) ⊗ₜ[R] (algebraMap R κ (s ^ d) * (algebraMap R κ (s ^ d))⁻¹ *
              (algebraMap R κ s)⁻¹) := by rw [mul_inv_cancel₀ hs_d, one_mul]
        _ = (b * bad) ⊗ₜ[R] (s ^ d • ((algebraMap R κ (s ^ d))⁻¹ * (algebraMap R κ s)⁻¹)) := by
              rw [Algebra.smul_def, mul_assoc]
        _ = (s ^ d • (b * bad)) ⊗ₜ[R] ((algebraMap R κ (s ^ d))⁻¹ * (algebraMap R κ s)⁻¹) := by
              exact (TensorProduct.smul_tmul (s ^ d) (b * bad) _).symm
        _ = (b * (bad * (algebraMap R B s) ^ d)) ⊗ₜ[R]
              ((algebraMap R κ (s ^ d))⁻¹ * (algebraMap R κ s)⁻¹) := by
              congr 1; rw [Algebra.smul_def, map_pow]; ring
        _ = 0 := by rw [hbad_nil, mul_zero, TensorProduct.zero_tmul]
    refine ⟨b * u, ?_⟩
    calc (b * u) ⊗ₜ[R] (1 : κ)
        = (b * u) ⊗ₜ[R] (algebraMap R κ s * (algebraMap R κ s)⁻¹) := by
            rw [mul_inv_cancel₀ hs]
      _ = (b * u) ⊗ₜ[R] (s • (algebraMap R κ s)⁻¹) := by rw [Algebra.smul_def]
      _ = (s • (b * u)) ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by
            exact (TensorProduct.smul_tmul s (b * u) _).symm
      _ = (b * (u * algebraMap R B s)) ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by
            congr 1; rw [Algebra.smul_def]; ring
      _ = (b * (1 - bad)) ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by rw [hus]
      _ = b ⊗ₜ[R] (algebraMap R κ s)⁻¹ - (b * bad) ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by
            rw [mul_sub, mul_one, TensorProduct.sub_tmul]
      _ = b ⊗ₜ[R] (algebraMap R κ s)⁻¹ := by rw [hbad_zero, sub_zero]
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    obtain ⟨r, s, hs, hc⟩ := hfrac c
    have hc_eq : c = algebraMap R κ r * (algebraMap R κ s)⁻¹ := by
      rw [← hc, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    obtain ⟨b', hb'⟩ := hstep_div (r • b) s hs
    refine ⟨b', hb'.trans ?_⟩
    rw [TensorProduct.smul_tmul, hc_eq, Algebra.smul_def]
  | add x y hx hy =>
    obtain ⟨bx, hbx⟩ := hx
    obtain ⟨by_, hby⟩ := hy
    exact ⟨bx + by_, (TensorProduct.add_tmul bx by_ (1 : κ)).trans (congrArg₂ (· + ·) hbx hby)⟩

/-- For a finite scheme `D` over `Spec κ` (`κ = κ(a)`) with a morphism `pA : D ⟶ A`,
the fiber `D_a := D ×_A Spec κ` is affine and finite over `Spec κ` (via `fst ≫ gD`)
with `finrank κ Γ(D_a, ⊤) ≤ finrank κ Γ(D, ⊤)`. -/
private theorem finrank_fiber_le_of_isFinite_over_field
    {A D : Scheme.{u}} (a : A) (pA : D ⟶ A)
    (gD : D ⟶ Spec (CommRingCat.of (A.residueField a))) [IsFinite gD] :
    let D_a : Scheme.{u} := Limits.pullback pA (A.fromSpecResidueField a)
    let pr1 : D_a ⟶ Spec (CommRingCat.of (A.residueField a)) :=
      Limits.pullback.fst pA (A.fromSpecResidueField a) ≫ gD
    letI : Algebra (A.residueField a) Γ(D, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ gD.app ⊤).hom.toAlgebra
    letI : Algebra (A.residueField a) Γ(D_a, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ pr1.app ⊤).hom.toAlgebra
    IsAffine D_a ∧ IsFinite pr1 ∧
      Module.finrank (A.residueField a) Γ(D_a, ⊤) ≤
        Module.finrank (A.residueField a) Γ(D, ⊤) := by
  classical
  let κ := A.residueField a
  let D_a : Scheme.{u} := Limits.pullback pA (A.fromSpecResidueField a)
  let pr1 : D_a ⟶ Spec (CommRingCat.of κ) :=
    Limits.pullback.fst pA (A.fromSpecResidueField a) ≫ gD
  letI : Algebra κ Γ(D, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ gD.app ⊤).hom.toAlgebra
  letI : Algebra κ Γ(D_a, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ pr1.app ⊤).hom.toAlgebra
  have hD_aff : IsAffine D := isAffine_of_isAffineHom gD
  have hfin_D : Module.Finite κ Γ(D, ⊤) := by
    have hf : (gD.app ⊤).hom.Finite :=
      ((AlgebraicGeometry.isFinite_iff gD).mp inferInstance).2 ⊤ (isAffineOpen_top _)
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom :=
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of κ)).inv).mp
        inferInstance).2
    exact RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ hsurj)
  have hArt_D : IsArtinianRing Γ(D, ⊤) := IsArtinianRing.of_finite κ Γ(D, ⊤)
  -- Pick an affine open `U_A ⊆ A` containing `a`.
  obtain ⟨UA, hUAaff, haUA, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ a)
  let DU : D.Opens := pA ⁻¹ᵁ UA
  -- Construct an idempotent `fid ∈ Γ(D, ⊤)` such that `DU = D.basicOpen fid`.
  have hex_idem : ∃ fid : Γ(D, ⊤), IsIdempotentElem fid ∧ DU = D.basicOpen fid := by
    letI : IsArtinianRing Γ(D, ⊤) := hArt_D
    letI : Fintype (MaximalSpectrum Γ(D, ⊤)) := Fintype.ofFinite _
    obtain ⟨d, hd⟩ := IsArtinianRing.isNilpotent_nilradical Γ(D, ⊤)
    have hnil : nilradical Γ(D, ⊤) = ⨅ m : MaximalSpectrum Γ(D, ⊤), m.asIdeal := by
      rw [nilradical_eq_sInf]
      exact le_antisymm
        (le_iInf fun m => sInf_le m.isMaximal.isPrime)
        (le_sInf fun P hP => by
          haveI : P.IsPrime := hP
          exact iInf_le (fun m : MaximalSpectrum Γ(D, ⊤) => m.asIdeal)
            ⟨P, IsArtinianRing.isMaximal_of_isPrime P⟩)
    let I : MaximalSpectrum Γ(D, ⊤) → Ideal Γ(D, ⊤) := fun m => m.asIdeal ^ d
    have hcop : Pairwise (Function.onFun IsCoprime I) := by
      intro m₁ m₂ hne
      exact (Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne m₁.isMaximal m₂.isMaximal
          (fun h => hne (MaximalSpectrum.ext h)))).pow
    have hinf_bot : ⨅ m : MaximalSpectrum Γ(D, ⊤), I m = ⊥ := by
      have hprod_le : (∏ m : MaximalSpectrum Γ(D, ⊤), m.asIdeal) ^ d ≤
          nilradical Γ(D, ⊤) ^ d := by
        apply Ideal.pow_right_mono
        rw [hnil]
        exact Ideal.prod_le_inf.trans (by simp [Finset.inf_eq_iInf])
      rw [hd, Ideal.zero_eq_bot, le_bot_iff] at hprod_le
      have hinf_eq_prod : ∏ m : MaximalSpectrum Γ(D, ⊤), I m =
          ⨅ m : MaximalSpectrum Γ(D, ⊤), I m := by
        have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
          (fun i _ j _ hij => hcop hij)
        simpa only [Finset.mem_univ, iInf_true] using h
      rw [← hinf_eq_prod]
      have hpow_prod : (∏ m : MaximalSpectrum Γ(D, ⊤), m.asIdeal) ^ d =
          ∏ m : MaximalSpectrum Γ(D, ⊤), I m :=
        (Finset.prod_pow Finset.univ d (fun m : MaximalSpectrum Γ(D, ⊤) => m.asIdeal)).symm
      exact hpow_prod ▸ hprod_le
    let e : Γ(D, ⊤) ≃+* ∀ m : MaximalSpectrum Γ(D, ⊤), Γ(D, ⊤) ⧸ I m :=
      ((Ideal.quotEquivOfEq hinf_bot).trans (RingEquiv.quotientBot Γ(D, ⊤))).symm.trans
        (Ideal.quotientInfRingEquivPiQuotient I hcop)
    let fid : Γ(D, ⊤) := e.symm (fun m =>
      if D.isoSpec.inv.base ⟨m.asIdeal, m.isMaximal.isPrime⟩ ∈ DU then 1 else 0)
    have hfid_idem : IsIdempotentElem fid := by
      apply e.injective
      funext m
      rw [map_mul, Pi.mul_apply, e.apply_symm_apply]
      by_cases hm : D.isoSpec.inv.base ⟨m.asIdeal, m.isMaximal.isPrime⟩ ∈ DU <;> simp [hm]
    have hbasic : DU = D.basicOpen fid := by
      ext x
      let xS : Spec Γ(D, ⊤) := D.isoSpec.hom.base x
      have hx_max : xS.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime xS.asIdeal
      let m : MaximalSpectrum Γ(D, ⊤) := ⟨xS.asIdeal, hx_max⟩
      have hx_eq : D.isoSpec.inv.base ⟨m.asIdeal, m.isMaximal.isPrime⟩ = x := by
        change (D.isoSpec.hom ≫ D.isoSpec.inv).base x = x
        rw [D.isoSpec.hom_inv_id]; rfl
      have hmem_basic : x ∈ D.basicOpen fid ↔ fid ∉ m.asIdeal := by
        have hpre := (isAffineOpen_top D).fromSpec_preimage_basicOpen fid
        have heq_x : (isAffineOpen_top D).fromSpec.base xS = x := by
          rw [IsAffineOpen.fromSpec_top]
          change (D.isoSpec.hom ≫ D.isoSpec.inv).base x = x
          rw [D.isoSpec.hom_inv_id]; rfl
        have hmem1 : xS ∈ (isAffineOpen_top D).fromSpec ⁻¹ᵁ D.basicOpen fid ↔
            x ∈ D.basicOpen fid := by
          change (isAffineOpen_top D).fromSpec.base xS ∈ D.basicOpen fid ↔ x ∈ D.basicOpen fid
          rw [heq_x]
        rw [← hmem1, hpre]
        exact Iff.rfl
      change x ∈ DU ↔ x ∈ D.basicOpen fid
      rw [hmem_basic]
      have hdef : Ideal.Quotient.mk (I m) fid =
          (if D.isoSpec.inv.base ⟨m.asIdeal, m.isMaximal.isPrime⟩ ∈ DU then 1 else 0) :=
        (Ideal.quotientInfRingEquivPiQuotient_mk_apply hcop fid m).symm.trans
          (congrFun (e.apply_symm_apply _) m)
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
        subst hd_eq
        have htop : (⊤ : Ideal Γ(D, ⊤)) = 0 := by simpa only [pow_zero, Ideal.one_eq_top] using hd
        have h10 : (1 : Γ(D, ⊤)) = 0 := by
          have : (1 : Γ(D, ⊤)) ∈ (0 : Ideal Γ(D, ⊤)) := htop ▸ Submodule.mem_top
          exact Ideal.mem_bot.mp this
        exact m.isMaximal.ne_top
          (Ideal.eq_top_of_isUnit_mem m.asIdeal (h10.symm ▸ m.asIdeal.zero_mem) isUnit_one)
      have hI_ne_top : I m ≠ ⊤ := fun htop =>
        m.isMaximal.ne_top (eq_top_iff.mpr (htop ▸ Ideal.pow_le_self hd_pos.ne'))
      by_cases hm : D.isoSpec.inv.base ⟨m.asIdeal, m.isMaximal.isPrime⟩ ∈ DU
      · simp only [hx_eq] at hm
        refine ⟨fun _ => ?_, fun _ => hm⟩
        intro hfid_mem
        have hpow_zero : (Ideal.Quotient.mk (I m) fid) ^ d = 0 := by
          rw [← map_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hfid_mem d)
        simp only [hm, hx_eq, ↓reduceIte] at hdef
        rw [hdef, one_pow] at hpow_zero
        exact hI_ne_top (Ideal.eq_top_of_isUnit_mem _
          (Ideal.Quotient.eq_zero_iff_mem.mp hpow_zero) isUnit_one)
      · simp only [hx_eq] at hm
        refine ⟨fun h => False.elim (hm h), fun h => False.elim (h ?_)⟩
        simp only [hm, hx_eq, ↓reduceIte] at hdef
        have hmemI : fid ∈ I m := Ideal.Quotient.eq_zero_iff_mem.mp hdef
        exact Ideal.pow_le_self hd_pos.ne' hmemI
    exact ⟨fid, hfid_idem, hbasic⟩
  obtain ⟨fid, hfid_idem, hDU_eq⟩ := hex_idem
  have hDU_aff : IsAffineOpen DU := hDU_eq ▸ (isAffineOpen_top D).basicOpen fid
  have hres_surj : Function.Surjective (D.presheaf.map (homOfLE (le_top : DU ≤ ⊤)).op).hom := by
    let : IsAffine D := hD_aff
    have hsurj_b : Function.Surjective
        (D.presheaf.map (homOfLE (le_top : D.basicOpen fid ≤ ⊤)).op).hom := by
      letI : Algebra Γ(D, ⊤) Γ(D, D.basicOpen fid) :=
        Scheme.algebra_section_section_basicOpen fid
      haveI : IsLocalization.Away fid Γ(D, D.basicOpen fid) :=
        (isAffineOpen_top D).isLocalization_basicOpen fid
      intro z
      obtain ⟨⟨r, ⟨v, k, hk⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers fid) z
      have hvk : v = fid ^ k := hk.symm
      refine ⟨r, ?_⟩
      have hfid_unit : IsUnit (algebraMap Γ(D, ⊤) Γ(D, D.basicOpen fid) fid) :=
        IsLocalization.Away.algebraMap_isUnit fid
      have hfid_one : algebraMap Γ(D, ⊤) Γ(D, D.basicOpen fid) fid = 1 := by
        apply hfid_unit.mul_left_cancel
        rw [mul_one, ← map_mul, hfid_idem.eq]
      have hpow_one : algebraMap Γ(D, ⊤) Γ(D, D.basicOpen fid) (fid ^ k) = 1 := by
        rw [map_pow, hfid_one, one_pow]
      have : z * 1 = algebraMap Γ(D, ⊤) Γ(D, D.basicOpen fid) r := by
        rw [← hpow_one, ← hvk]; exact hz
      have hres_eq : (D.presheaf.map (homOfLE (le_top : D.basicOpen fid ≤ ⊤)).op).hom r =
          algebraMap Γ(D, ⊤) Γ(D, D.basicOpen fid) r := rfl
      rw [hres_eq]
      simpa only [mul_one] using this.symm
    have htr : ∀ (U V : D.Opens) (hUV : U = V) (hU : U ≤ ⊤) (hV : V ≤ ⊤),
        Function.Surjective (D.presheaf.map (homOfLE hV).op).hom →
        Function.Surjective (D.presheaf.map (homOfLE hU).op).hom := by
      rintro U _ rfl _ _ h; exact h
    exact htr DU (D.basicOpen fid) hDU_eq le_top le_top hsurj_b
  -- Express `D_a ≅ DU ×_{UA} Spec κ ≅ Spec (Γ(DU, ⊤) ⊗_{Γ(UA, ⊤)} κ)`.
  let : IsAffine UA.toScheme := hUAaff
  let : IsAffine DU.toScheme := hDU_aff
  let aUA : UA.toScheme := ⟨a, haUA⟩
  have hres_iso : IsIso (UA.ι.residueFieldMap aUA) := by
    let ψ : UA.toScheme.residueField aUA ⟶ A.residueField (UA.ι.base aUA) :=
      CommRingCat.ofHom (IsLocalRing.ResidueField.map (inv (UA.ι.stalkMap aUA)).hom)
    have hψ : UA.toScheme.residue aUA ≫ ψ =
        inv (UA.ι.stalkMap aUA) ≫ A.residue (UA.ι.base aUA) :=
      CommRingCat.hom_ext (IsLocalRing.ResidueField.map_comp_residue (inv (UA.ι.stalkMap aUA)).hom)
    refine ⟨ψ, ?_, ?_⟩
    · rw [← cancel_epi (A.residue (UA.ι.base aUA)), ← Category.assoc,
        Scheme.residue_residueFieldMap, Category.assoc, hψ, IsIso.hom_inv_id_assoc,
        Category.comp_id]
    · rw [← cancel_epi (UA.toScheme.residue aUA), ← Category.assoc, hψ, Category.assoc,
        Scheme.residue_residueFieldMap, IsIso.inv_hom_id_assoc, Category.comp_id]
  have ha_eq : UA.ι.base aUA = a := rfl
  let eRes : A.residueField a ≅ UA.toScheme.residueField aUA :=
    (A.residueFieldCongr ha_eq.symm).symm ≪≫ @asIso _ _ _ _ (UA.ι.residueFieldMap aUA) hres_iso
  let jUA : Spec (CommRingCat.of κ) ⟶ UA.toScheme :=
    Spec.map eRes.inv ≫ UA.toScheme.fromSpecResidueField aUA
  have hjUA_eq : jUA ≫ UA.ι = A.fromSpecResidueField a := by
    let eMap : A.residueField (UA.ι.base aUA) ≅ UA.toScheme.residueField aUA :=
      @asIso _ _ _ _ (UA.ι.residueFieldMap aUA) hres_iso
    have h1 : jUA ≫ UA.ι =
        Spec.map (A.residueFieldCongr ha_eq.symm).hom ≫
          Spec.map eMap.inv ≫ (UA.toScheme.fromSpecResidueField aUA ≫ UA.ι) := by
      change (Spec.map (eMap.inv ≫ (A.residueFieldCongr ha_eq.symm).hom) ≫
        UA.toScheme.fromSpecResidueField aUA) ≫ UA.ι = _
      rw [Category.assoc]
      exact congrArg (· ≫ (UA.toScheme.fromSpecResidueField aUA ≫ UA.ι))
        (Spec.map_comp eMap.inv (A.residueFieldCongr ha_eq.symm).hom)
    rw [h1, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField UA.ι aUA]
    have h2 : Spec.map eMap.inv ≫ Spec.map (UA.ι.residueFieldMap aUA) = 𝟙 _ := by
      rw [← Spec.map_comp]
      have hih : UA.ι.residueFieldMap aUA ≫ eMap.inv = 𝟙 _ := eMap.hom_inv_id
      rw [hih, Spec.map_id]
    have h3 :
        Spec.map eMap.inv ≫
          Spec.map (UA.ι.residueFieldMap aUA) ≫ A.fromSpecResidueField (UA.ι.base aUA) =
        A.fromSpecResidueField (UA.ι.base aUA) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans (Category.id_comp _)
    exact (congrArg (Spec.map (A.residueFieldCongr ha_eq.symm).hom ≫ ·) h3).trans
      (Scheme.residueFieldCongr_fromSpecResidueField ha_eq)
  let pAU : DU.toScheme ⟶ UA.toScheme := pA.resLE UA DU le_rfl
  have hpAU_eq : pAU ≫ UA.ι = DU.ι ≫ pA := Scheme.Hom.resLE_comp_ι pA le_rfl
  let fst_DU : D_a ⟶ DU.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.lift DU.ι (Limits.pullback.fst pA (A.fromSpecResidueField a))
      (by
        intro z hz
        obtain ⟨w, rfl⟩ := hz
        rw [Scheme.Opens.range_ι]
        change pA.base ((Limits.pullback.fst pA (A.fromSpecResidueField a)).base w) ∈ UA
        have hcond := congrArg (fun k : D_a ⟶ A => k.base w) Limits.pullback.condition
        change pA.base ((Limits.pullback.fst pA (A.fromSpecResidueField a)).base w) =
          (A.fromSpecResidueField a).base ((Limits.pullback.snd pA (A.fromSpecResidueField a)).base w)
          at hcond
        rw [hcond]
        have hj : ∀ x : Spec (CommRingCat.of κ),
            (A.fromSpecResidueField a).base x ∈ Set.range UA.ι.base := by
          intro x
          rw [← hjUA_eq]
          exact ⟨jUA.base x, rfl⟩
        have hmem := hj ((Limits.pullback.snd pA (A.fromSpecResidueField a)).base w)
        rwa [Scheme.Opens.range_ι] at hmem)
  have hfst_DU_eq : fst_DU ≫ DU.ι = Limits.pullback.fst pA (A.fromSpecResidueField a) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  let eDa : D_a ≅ Limits.pullback pAU jUA :=
    { hom := Limits.pullback.lift fst_DU (Limits.pullback.snd pA (A.fromSpecResidueField a))
        (by
          rw [← cancel_mono UA.ι, Category.assoc, Category.assoc, hpAU_eq, hjUA_eq,
            ← Category.assoc, hfst_DU_eq]
          exact Limits.pullback.condition)
      inv := Limits.pullback.map pAU jUA pA (A.fromSpecResidueField a) DU.ι (𝟙 _) UA.ι
        hpAU_eq (by rw [Category.id_comp, hjUA_eq])
      hom_inv_id := by
        ext
        · simp [hfst_DU_eq]
        · simp
      inv_hom_id := by
        ext
        · rw [← cancel_mono DU.ι]; simp [hfst_DU_eq]
        · simp }
  let φ_DU : Γ(UA.toScheme, ⊤) ⟶ Γ(DU.toScheme, ⊤) := pAU.appTop
  let φ_κ : Γ(UA.toScheme, ⊤) ⟶ CommRingCat.of κ :=
    jUA.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of κ)).hom
  letI : Algebra Γ(UA.toScheme, ⊤) Γ(DU.toScheme, ⊤) := φ_DU.hom.toAlgebra
  letI : Algebra Γ(UA.toScheme, ⊤) κ := φ_κ.hom.toAlgebra
  let R_PB : CommRingCat.{u} := CommRingCat.of (TensorProduct Γ(UA.toScheme, ⊤) Γ(DU.toScheme, ⊤) κ)
  let inl : Γ(DU.toScheme, ⊤) ⟶ R_PB :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := Γ(UA.toScheme, ⊤))
      (S := Γ(UA.toScheme, ⊤)) (A := Γ(DU.toScheme, ⊤)) (B := κ)).toRingHom
  let inr : CommRingCat.of κ ⟶ R_PB :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := Γ(UA.toScheme, ⊤))
      (A := Γ(DU.toScheme, ⊤)) (B := κ)).toRingHom
  have hpush : CategoryTheory.IsPushout φ_DU φ_κ inl inr := by
    have hcond : φ_DU ≫ inl = φ_κ ≫ inr := by
      apply CommRingCat.hom_ext; refine RingHom.ext fun r => ?_
      change (algebraMap Γ(UA.toScheme, ⊤) Γ(DU.toScheme, ⊤) r) ⊗ₜ[Γ(UA.toScheme, ⊤)] (1 : κ) =
        (1 : Γ(DU.toScheme, ⊤)) ⊗ₜ[Γ(UA.toScheme, ⊤)] (algebraMap Γ(UA.toScheme, ⊤) κ r)
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
    let desc (s : Limits.PushoutCocone φ_DU φ_κ) : R_PB ⟶ s.pt :=
      letI : Algebra Γ(UA.toScheme, ⊤) s.pt := (φ_DU ≫ s.inl).hom.toAlgebra
      CommRingCat.ofHom (Algebra.TensorProduct.lift
        ({ toRingHom := s.inl.hom, commutes' := fun _ => rfl } :
          Γ(DU.toScheme, ⊤) →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        ({ toRingHom := s.inr.hom, commutes' := fun r =>
            congrArg (fun m => m r) s.condition.symm } :
          κ →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        (fun _ _ => Commute.all _ _)).toRingHom
    have hdx : ∀ (s : Limits.PushoutCocone φ_DU φ_κ) (x : Γ(DU.toScheme, ⊤)),
        (desc s) (x ⊗ₜ[Γ(UA.toScheme, ⊤)] (1 : κ)) = s.inl x := by
      intro s x
      letI : Algebra Γ(UA.toScheme, ⊤) s.pt := (φ_DU ≫ s.inl).hom.toAlgebra
      change (Algebra.TensorProduct.lift
        ({ toRingHom := s.inl.hom, commutes' := fun _ => rfl } :
          Γ(DU.toScheme, ⊤) →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        ({ toRingHom := s.inr.hom, commutes' := fun r =>
            congrArg (fun m => m r) s.condition.symm } :
          κ →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        (fun _ _ => Commute.all _ _)) (x ⊗ₜ[Γ(UA.toScheme, ⊤)] (1 : κ)) = s.inl x
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
    have hdc : ∀ (s : Limits.PushoutCocone φ_DU φ_κ) (c : κ),
        (desc s) ((1 : Γ(DU.toScheme, ⊤)) ⊗ₜ[Γ(UA.toScheme, ⊤)] c) = s.inr c := by
      intro s c
      letI : Algebra Γ(UA.toScheme, ⊤) s.pt := (φ_DU ≫ s.inl).hom.toAlgebra
      change (Algebra.TensorProduct.lift
        ({ toRingHom := s.inl.hom, commutes' := fun _ => rfl } :
          Γ(DU.toScheme, ⊤) →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        ({ toRingHom := s.inr.hom, commutes' := fun r =>
            congrArg (fun m => m r) s.condition.symm } :
          κ →ₐ[Γ(UA.toScheme, ⊤)] s.pt)
        (fun _ _ => Commute.all _ _)) ((1 : Γ(DU.toScheme, ⊤)) ⊗ₜ[Γ(UA.toScheme, ⊤)] c) =
        s.inr c
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
    refine CategoryTheory.IsPushout.of_isColimit
      (Limits.PushoutCocone.IsColimit.mk hcond desc
        (fun s => CommRingCat.hom_ext (RingHom.ext fun x => hdx s x))
        (fun s => CommRingCat.hom_ext (RingHom.ext fun c => hdc s c))
        (fun s m hm1 hm2 => CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
    induction z using TensorProduct.inductionOn with
    | tmul x c =>
      have hx := congrArg (fun q => q x) hm1
      have hc := congrArg (fun q => q c) hm2
      have ht : x ⊗ₜ[Γ(UA.toScheme, ⊤)] c =
          (x ⊗ₜ[Γ(UA.toScheme, ⊤)] (1 : κ)) * ((1 : Γ(DU.toScheme, ⊤)) ⊗ₜ[Γ(UA.toScheme, ⊤)] c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change m (x ⊗ₜ[Γ(UA.toScheme, ⊤)] c) = (desc s) (x ⊗ₜ[Γ(UA.toScheme, ⊤)] c)
      rw [ht, map_mul, map_mul, hdx s x, hdc s c]
      exact congrArg₂ (· * ·) hx hc
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  have hpb_spec : IsPullback
      (Spec.map inl ≫ DU.toScheme.isoSpec.inv)
      (Spec.map inr)
      pAU jUA := by
    have h1 := AlgebraicGeometry.isPullback_SpecMap_of_isPushout φ_DU φ_κ inl inr hpush
    refine IsPullback.of_iso h1 (Iso.refl _) DU.toScheme.isoSpec.symm
      (Iso.refl _) UA.toScheme.isoSpec.symm
      (by simp) (by simp) ?_ ?_
    · change Spec.map pAU.appTop ≫ UA.toScheme.isoSpec.inv = DU.toScheme.isoSpec.inv ≫ pAU
      rw [← cancel_mono UA.toScheme.isoSpec.hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, ← cancel_epi DU.toScheme.isoSpec.hom,
        Iso.hom_inv_id_assoc]
      exact Scheme.isoSpec_hom_naturality pAU
    · change Spec.map (jUA.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of κ)).hom) ≫
          UA.toScheme.isoSpec.inv = jUA
      rw [Spec.map_comp, Category.assoc, ← cancel_mono UA.toScheme.isoSpec.hom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← cancel_epi (Spec.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv),
        ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
      change Spec.map jUA.appTop = Spec.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ jUA ≫ UA.toScheme.isoSpec.hom
      rw [← cancel_epi (Spec.map (Scheme.ΓSpecIso (CommRingCat.of κ)).hom)]
      simp only [← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
      have hnat := Scheme.isoSpec_hom_naturality jUA
      rw [Iso.inv_hom_id, Spec.map_id, Category.id_comp, Spec.map_comp, ← hnat]
      exact congrArg (· ≫ Spec.map jUA.appTop) (Scheme.isoSpec_Spec_hom (CommRingCat.of κ)).symm
  let eDa_spec : D_a ≅ Spec R_PB := eDa ≪≫ hpb_spec.isoPullback.symm
  have hDa_aff : IsAffine D_a := isAffine_of_isAffineHom eDa_spec.hom
  have hfrac : ∀ c : κ, ∃ r s : Γ(UA.toScheme, ⊤),
      φ_κ.hom s ≠ 0 ∧ c * φ_κ.hom s = φ_κ.hom r := by
    intro c
    let c' : UA.toScheme.residueField aUA := eRes.hom c
    obtain ⟨st, hst⟩ := Ideal.Quotient.mk_surjective c'
    let aS : Spec Γ(UA.toScheme, ⊤) :=
      (isAffineOpen_top UA.toScheme).primeIdealOf ⟨aUA, Set.mem_univ _⟩
    have hgerm_surj : ∀ z : UA.toScheme.presheaf.stalk aUA,
        ∃ r s : Γ(UA.toScheme, ⊤), s ∉ aS.asIdeal ∧
          UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) s * z =
            UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) r := by
      letI : Algebra Γ(UA.toScheme, ⊤) (UA.toScheme.presheaf.stalk aUA) :=
        (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _)).hom.toAlgebra
      haveI : IsLocalization.AtPrime (UA.toScheme.presheaf.stalk aUA) aS.asIdeal :=
        (isAffineOpen_top UA.toScheme).isLocalization_stalk ⟨aUA, Set.mem_univ _⟩
      intro z
      obtain ⟨⟨r, ⟨s, hs⟩⟩, hz⟩ := IsLocalization.surj aS.asIdeal.primeCompl z
      exact ⟨r, s, hs, by rw [mul_comm]; exact hz⟩
    obtain ⟨r, s, hs, hrz⟩ := hgerm_surj st
    have hmap_eq : ∀ t : Γ(UA.toScheme, ⊤),
        φ_κ.hom t =
          eRes.inv (UA.toScheme.residue aUA (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) t)) := by
      intro t
      have h1 : φ_κ = UA.toScheme.Γevaluation aUA ≫ eRes.inv := by
        change (Spec.map eRes.inv ≫ UA.toScheme.fromSpecResidueField aUA).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of κ)).hom = _
        rw [Scheme.Hom.comp_appTop, Category.assoc]
        have hspec_app : (Spec.map eRes.inv).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of κ)).hom =
            (Scheme.ΓSpecIso (UA.toScheme.residueField aUA)).hom ≫ eRes.inv := by
          rw [← Iso.inv_comp_eq, ← Category.assoc,
            ← Scheme.ΓSpecIso_inv_naturality eRes.inv, Category.assoc]
          exact congrArg (eRes.inv ≫ ·) (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of κ))) |>.trans
            (Category.comp_id _)
        rw [hspec_app, ← Category.assoc]
        congr 1
        simp only [Scheme.Γevaluation, Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
          Category.assoc]
        have hres_app : (Spec.map (UA.toScheme.residue aUA)).appTop ≫
            (Scheme.ΓSpecIso (UA.toScheme.residueField aUA)).hom =
            (Scheme.ΓSpecIso (UA.toScheme.presheaf.stalk aUA)).hom ≫ UA.toScheme.residue aUA := by
          rw [← Iso.inv_comp_eq, ← Category.assoc,
            ← Scheme.ΓSpecIso_inv_naturality (UA.toScheme.residue aUA), Category.assoc]
          exact congrArg (UA.toScheme.residue aUA ≫ ·)
            (Iso.inv_hom_id (Scheme.ΓSpecIso (UA.toScheme.residueField aUA))) |>.trans
            (Category.comp_id _)
        rw [hres_app, ← Category.assoc]
        change ((UA.toScheme.fromSpecStalk aUA).appTop ≫
          (Scheme.ΓSpecIso (UA.toScheme.presheaf.stalk aUA)).hom) ≫ UA.toScheme.residue aUA =
          UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) ≫ UA.toScheme.residue aUA
        congr 1
        have hf : UA.toScheme.fromSpecStalk aUA =
            Spec.map (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _)) ≫
              UA.toScheme.isoSpec.inv := by
          refine (IsAffineOpen.fromSpecStalk_eq _ (isAffineOpen_top UA.toScheme)
            aUA _ (Set.mem_univ aUA)).trans ?_
          rw [IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpec_top]
        rw [hf, Scheme.Hom.comp_appTop, Category.assoc]
        have hspec_g : (Spec.map (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _))).appTop ≫
            (Scheme.ΓSpecIso (UA.toScheme.presheaf.stalk aUA)).hom =
            (Scheme.ΓSpecIso Γ(UA.toScheme, ⊤)).hom ≫
              UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) := by
          rw [← Iso.inv_comp_eq, ← Category.assoc,
            ← Scheme.ΓSpecIso_inv_naturality (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _)),
            Category.assoc]
          exact congrArg (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) ≫ ·)
            (Iso.inv_hom_id (Scheme.ΓSpecIso (UA.toScheme.presheaf.stalk aUA))) |>.trans
            (Category.comp_id _)
        rw [hspec_g, ← Category.assoc]
        have hinv_g : UA.toScheme.isoSpec.inv.appTop ≫
            (Scheme.ΓSpecIso Γ(UA.toScheme, ⊤)).hom = 𝟙 _ := by
          have hc : UA.toScheme.isoSpec.inv.appTop ≫ UA.toScheme.isoSpec.hom.appTop = 𝟙 _ := by
            rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
          have hh : UA.toScheme.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(UA.toScheme, ⊤)).hom := by
            simp [Scheme.isoSpec]
          rwa [hh] at hc
        rw [hinv_g, Category.id_comp]
      exact congrArg (fun m => m t) h1
    refine ⟨r, s, ?_, ?_⟩
    · rw [hmap_eq s]
      intro h0
      have h0' : UA.toScheme.residue aUA (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) s) = 0 := by
        have := congrArg (fun x => eRes.hom x) h0
        simpa [Iso.inv_hom_id_apply] using this
      have hmem : UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) s ∈
          IsLocalRing.maximalIdeal (UA.toScheme.presheaf.stalk aUA) :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0'
      have hunit : IsUnit (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _) s) := by
        letI : Algebra Γ(UA.toScheme, ⊤) (UA.toScheme.presheaf.stalk aUA) :=
          (UA.toScheme.presheaf.germ ⊤ aUA (Set.mem_univ _)).hom.toAlgebra
        haveI : IsLocalization.AtPrime (UA.toScheme.presheaf.stalk aUA) aS.asIdeal :=
          (isAffineOpen_top UA.toScheme).isLocalization_stalk ⟨aUA, Set.mem_univ _⟩
        exact IsLocalization.map_units (UA.toScheme.presheaf.stalk aUA)
          (⟨s, hs⟩ : aS.asIdeal.primeCompl)
      exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) hmem
    · rw [hmap_eq s, hmap_eq r]
      have hst' : eRes.inv (UA.toScheme.residue aUA st) = c := by
        have hst1 : UA.toScheme.residue aUA st = eRes.hom c := hst
        rw [hst1]
        exact congrArg (fun m => m c) eRes.hom_inv_id
      rw [← hst', ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm, hrz]
  let eDU_top : Γ(D, DU) ≅ Γ(DU.toScheme, ⊤) := DU.topIso.symm
  have hres_DU_surj : Function.Surjective
      ((D.presheaf.map (homOfLE (le_top : DU ≤ ⊤)).op ≫ eDU_top.hom).hom) :=
    ((ConcreteCategory.isIso_iff_bijective eDU_top.hom).mp inferInstance).2.comp hres_surj
  have hArt_DU : IsArtinianRing Γ(DU.toScheme, ⊤) :=
    Function.Surjective.isArtinianRing hres_DU_surj
  have hsurj_tp : Function.Surjective (fun b : Γ(DU.toScheme, ⊤) =>
      b ⊗ₜ[Γ(UA.toScheme, ⊤)] (1 : κ)) :=
    surjective_baseChange_residueField_of_isArtinianRing hfrac
  have hda_app_iso : IsIso eDa_spec.hom.appTop :=
    ⟨eDa_spec.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, eDa_spec.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, eDa_spec.hom_inv_id, Scheme.Hom.id_appTop]⟩
  let eSec : R_PB ≃+* Γ(D_a, ⊤) :=
    ((Scheme.ΓSpecIso R_PB).symm ≪≫
      @asIso _ _ _ _ eDa_spec.hom.appTop hda_app_iso).commRingCatIsoToRingEquiv
  let q_map : Γ(D, ⊤) →+* Γ(D_a, ⊤) :=
    (eSec.toRingHom.comp inl.hom).comp
      (D.presheaf.map (homOfLE (le_top : DU ≤ ⊤)).op ≫ eDU_top.hom).hom
  have hq_surj : Function.Surjective q_map :=
    eSec.surjective.comp (hsurj_tp.comp hres_DU_surj)
  have hq_comm : ∀ c : κ, q_map (algebraMap κ Γ(D, ⊤) c) = algebraMap κ Γ(D_a, ⊤) c := by
    intro c
    have hcomp :
        (Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ gD.appTop ≫
          D.presheaf.map (homOfLE (le_top : DU ≤ ⊤)).op ≫ eDU_top.hom ≫ inl ≫
          (Scheme.ΓSpecIso R_PB).inv ≫ eDa_spec.hom.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ pr1.appTop := by
      have hfac : eDa_spec.hom ≫ (Spec.map inl ≫ DU.toScheme.isoSpec.inv) ≫ DU.ι ≫ gD = pr1 := by
        have h1 : eDa_spec.hom ≫ Spec.map inl ≫ DU.toScheme.isoSpec.inv =
            eDa.hom ≫ Limits.pullback.fst pAU jUA := by
          simp [eDa_spec]
        rw [← Category.assoc, ← Category.assoc, h1, Category.assoc eDa.hom]
        have h2 : eDa.hom ≫ Limits.pullback.fst pAU jUA ≫ DU.ι =
            Limits.pullback.fst pA (A.fromSpecResidueField a) := by
          simp [eDa, hfst_DU_eq]
        rw [h2]
      rw [← hfac]
      simp only [Scheme.Hom.comp_appTop, Category.assoc]
      congr 2
      have hDU_app : DU.ι.appTop = D.presheaf.map (homOfLE (le_top : DU ≤ ⊤)).op ≫ eDU_top.hom := by
        simp only [Scheme.Hom.appTop, Scheme.Opens.ι_app, eDU_top, Iso.symm_hom,
          Scheme.Opens.topIso_inv]
        exact (congrArg D.presheaf.map (Subsingleton.elim _ _)).trans (D.presheaf.map_comp _ _)
      rw [hDU_app, Category.assoc]
      congr 1
      have hinv_app : DU.toScheme.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(DU.toScheme, ⊤)).inv := by
        have hcomp_id : DU.toScheme.isoSpec.inv.appTop ≫ DU.toScheme.isoSpec.hom.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
        have hhom_app : DU.toScheme.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(DU.toScheme, ⊤)).hom := by
          simp [Scheme.isoSpec]
        rw [hhom_app] at hcomp_id
        exact (Iso.eq_comp_inv (Scheme.ΓSpecIso Γ(DU.toScheme, ⊤))).mpr
          (by simpa only [Category.id_comp] using hcomp_id)
      have hspec_app : (Spec.map inl).appTop =
          (Scheme.ΓSpecIso Γ(DU.toScheme, ⊤)).hom ≫ inl ≫ (Scheme.ΓSpecIso R_PB).inv := by
        rw [← Iso.inv_comp_eq, Scheme.ΓSpecIso_inv_naturality inl]
      rw [hinv_app, hspec_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg (fun m => m c) hcomp
  let q_lin : Γ(D, ⊤) →ₗ[κ] Γ(D_a, ⊤) :=
    ({ toRingHom := q_map, commutes' := hq_comm } : Γ(D, ⊤) →ₐ[κ] Γ(D_a, ⊤)).toLinearMap
  have hfin_Da : Module.Finite κ Γ(D_a, ⊤) := Module.Finite.of_surjective q_lin hq_surj
  have hDa_fin : IsFinite pr1 := by
    have h1 : IsFinite (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ pr1.appTop)) :=
      (IsFinite.SpecMap_iff _).mpr ((RingHom.finite_algebraMap (A := κ) (B := Γ(D_a, ⊤))).mpr hfin_Da)
    have hpr1_eq : D_a.isoSpec.hom ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv ≫ pr1.appTop) = pr1 := by
      rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality pr1]
      simp [Category.assoc]
    rw [← hpr1_eq]
    infer_instance
  have hDa_le : Module.finrank κ Γ(D_a, ⊤) ≤ Module.finrank κ Γ(D, ⊤) :=
    LinearMap.finrank_le_finrank_of_surjective (f := q_lin) hq_surj
  exact ⟨hDa_aff, hDa_fin, hDa_le⟩

private noncomputable def buildFDToRF
    {T_st Y' : StackInGroupoids.{u}}
    {UT Sκ A D : Scheme.{u}}
    (fromSpec : Sκ ⟶ A)
    (uT : StackInGroupoids.Hom (schemeStack UT) T_st)
    (rT : StackInGroupoids.Hom (schemeStack Sκ) T_st)
    (ιT : StackInGroupoids.Hom T_st Y')
    (hιT_ff : ∀ b : Scheme.{u}ᵒᵖ, (ιT.app ⟨b⟩).toFunctor.FullyFaithful)
    (rA : StackInGroupoids.Hom (schemeStack A) Y')
    (erT : @Iso ((schemeStack Sκ).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (rT.vcomp ιT) ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (RF : SpaceRep uT rT) (πF : EtalePresentation RF.space)
    (R_D : SpaceRep rA ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (eD : yoneda.obj D ≅ R_D.space)
    (eT : ∀ b : Scheme.{u}ᵒᵖ,
      (rT.app ⟨b⟩).toFunctor ⋙ (ιT.app ⟨b⟩).toFunctor ≅
        (((HodgeAtoms.schemeStackMap fromSpec).vcomp rA).app ⟨b⟩).toFunctor)
    (heT_eq : ∀ b : Scheme.{u}ᵒᵖ,
      eT b = Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp erT ⟨b⟩)) :
    yoneda.obj (Limits.pullback (yoneda.preimage (πF.a ≫ RF.toBase))
      (Limits.pullback.fst (yoneda.preimage (eD.hom ≫ R_D.toSource)) fromSpec ≫
        yoneda.preimage (eD.hom ≫ R_D.toBase))) ⟶ RF.space :=
  let rAκ : StackInGroupoids.Hom (schemeStack Sκ) Y' :=
    (HodgeAtoms.schemeStackMap fromSpec).vcomp rA
  let F : Scheme.{u} := πF.U
  let g1 : F ⟶ Sκ := yoneda.preimage (πF.a ≫ RF.toBase)
  let gD : D ⟶ Sκ := yoneda.preimage (eD.hom ≫ R_D.toBase)
  let pA : D ⟶ A := yoneda.preimage (eD.hom ≫ R_D.toSource)
  let D_a : Scheme.{u} := Limits.pullback pA fromSpec
  let fst_Da : D_a ⟶ D := Limits.pullback.fst pA fromSpec
  let snd_Da : D_a ⟶ Sκ := Limits.pullback.snd pA fromSpec
  let pr1 : D_a ⟶ Sκ := fst_Da ≫ gD
  let FD : Scheme.{u} := Limits.pullback g1 pr1
  let f1 : FD ⟶ F := Limits.pullback.fst g1 pr1
  let d1 : FD ⟶ D_a := Limits.pullback.snd g1 pr1
  have he_hi : ∀ (b : Scheme.{u}ᵒᵖ) (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (eT b).hom.app q ≫ (eT b).inv.app q =
        𝟙 ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q)) :=
    fun b q => congrArg (fun η => η.app q) (eT b).hom_inv_id
  have he_ih : ∀ (b : Scheme.{u}ᵒᵖ) (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (eT b).inv.app q ≫ (eT b).hom.app q = 𝟙 ((rAκ.app ⟨b⟩).toFunctor.obj q) :=
    fun b q => congrArg (fun η => η.app q) (eT b).inv_hom_id
  have hdisc_hom_eq : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro S b x y f g; rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl
  have hdisc_eq : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}, (x ⟶ y) → x = y :=
    fun f => ULift.ext (Discrete.ext (Discrete.eq_of_hom f))
  have hdisc_eqToHom : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (f : x ⟶ y) (h : x = y),
      f = eqToHom h := fun f h => hdisc_hom_eq f (eqToHom h)
  have hmap_eqToHom_rA : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
      (rA.app ⟨b⟩).toFunctor.map (eqToHom h) =
        eqToHom (congrArg (rA.app ⟨b⟩).toFunctor.obj h) := by
    intro b x y h; subst h; simp
  have hmap_eqToHom_rAκ : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
      (rAκ.app ⟨b⟩).toFunctor.map (eqToHom h) =
        eqToHom (congrArg (rAκ.app ⟨b⟩).toFunctor.obj h) := by
    intro b x y h; subst h; simp
  have hmap_iso_RF : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (x : CategoryTheory.Limits.CategoricalPullback
        (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj x).iso.hom =
        (uT.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
        (T_st.toSchPseudofunctor.map v.toLoc).toFunctor.map x.iso.hom ≫
        (rT.naturality v.toLoc).inv.toNatTrans.app x.snd := by
    intro b b' v x
    erw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  have hmap_iso_RD : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (x : CategoryTheory.Limits.CategoricalPullback
        (rA.app ⟨b⟩).toFunctor (rAκ.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} rA rAκ v).obj x).iso.hom =
        (rA.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map x.iso.hom ≫
        (rAκ.naturality v.toLoc).inv.toNatTrans.app x.snd := by
    intro b b' v x
    erw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  have hrAκ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (rAκ.naturality v.toLoc).hom.toNatTrans.app q =
        (rA.app ⟨b'⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap fromSpec).naturality v.toLoc).hom.toNatTrans.app q) ≫
        (rA.naturality v.toLoc).hom.toNatTrans.app
          (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj q) := by
    intro b b' v q
    change (𝟙 _ ≫ (rA.app ⟨b'⟩).toFunctor.map
        (((HodgeAtoms.schemeStackMap fromSpec).naturality v.toLoc).hom.toNatTrans.app q) ≫
      𝟙 _ ≫ (rA.naturality v.toLoc).hom.toNatTrans.app _ ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have herT_hom_nat : ∀ {b' : Scheme.{u}ᵒᵖ}
      {q₁ q₂ : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b'⟩} (f : q₁ ⟶ q₂),
      (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map f) ≫
        (eT b').hom.app q₂ =
      (eT b').hom.app q₁ ≫ (rAκ.app ⟨b'⟩).toFunctor.map f :=
    fun f => (eT _).hom.naturality f
  have herT_inv_nat : ∀ {b' : Scheme.{u}ᵒᵖ}
      {q₁ q₂ : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b'⟩} (f : q₁ ⟶ q₂),
      (rAκ.app ⟨b'⟩).toFunctor.map f ≫ (eT b').inv.app q₂ =
      (eT b').inv.app q₁ ≫
        (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map f) :=
    fun f => (eT _).inv.naturality f
  have herT_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      ((eT b').hom.app (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)) ≫
        (rAκ.naturality v.toLoc).hom.toNatTrans.app q =
      (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
        (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).hom.app q) := by
    intro b b' v q
    rw [heT_eq b', heT_eq b]
    have hα := congrArg (fun η => η.toNatTrans.app q) (erT.hom.as.naturality v.toLoc)
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hL : ((schemeStack Sκ).toSchPseudofunctor.map v.toLoc ◁ erT.hom.as.app ⟨b'⟩ ≫
          (rAκ.naturality v.toLoc).hom).toNatTrans.app q =
        (erT.hom.as.app ⟨b'⟩).toNatTrans.app
          (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q) ≫
        (rAκ.naturality v.toLoc).hom.toNatTrans.app q := rfl
    have hR : (((rT.vcomp ιT).naturality v.toLoc).hom ≫
          erT.hom.as.app ⟨b⟩ ▷ Y'.toSchPseudofunctor.map v.toLoc).toNatTrans.app q =
        (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
        (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((erT.hom.as.app ⟨b⟩).toNatTrans.app q) := by
      change (𝟙 _ ≫ (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
          𝟙 _ ≫ (ιT.naturality v.toLoc).hom.toNatTrans.app _ ≫ 𝟙 _) ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map
          ((erT.hom.as.app ⟨b⟩).toNatTrans.app q) = _
      simp only [Category.id_comp, Category.comp_id, Category.assoc]
    exact hL.symm.trans (hα.trans hR)
  have herT_nat_inv : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (rAκ.naturality v.toLoc).hom.toNatTrans.app q ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).inv.app q) =
      ((eT b').inv.app (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)) ≫
        (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
        (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) := by
    intro b b' v q
    apply (cancel_epi ((eT b').hom.app
      (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q))).mp
    rw [← Category.assoc, herT_nat v q]
    have hl := he_hi b' (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)
    have hr : (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).hom.app q) ≫
        (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).inv.app q) =
        𝟙 ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.obj
          ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q))) :=
      ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp _ _).symm.trans
        ((congrArg (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map (he_hi b q)).trans
          ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map_id _))
    simp only [Category.assoc, hr]
    erw [Category.comp_id]
    rw [← Category.assoc ((eT b').hom.app _), hl]
    erw [Category.id_comp]
  let obj_m_qF (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).symm ((s ≫ f1) ≫ g1)
  let obj_m_qD (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).symm ((s ≫ d1) ≫ snd_Da)
  have obj_m_hL (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s) =
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).injective
    have hl : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b
        (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) =
        ((s ≫ d1) ≫ snd_Da) ≫ fromSpec := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply _
    rw [hl]
    have h1 : ((s ≫ d1) ≫ snd_Da) ≫ fromSpec = ((s ≫ d1) ≫ fst_Da) ≫ pA := by
      dsimp only [snd_Da, fst_Da]
      rw [Category.assoc, Category.assoc]
      exact congrArg ((s ≫ d1) ≫ ·) (Limits.pullback.condition (f := pA) (g := fromSpec)).symm
    rw [h1]
    exact ((R_D.toSource_app b (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).symm.trans (by
      have h := congrArg (fun η => η.app b ((s ≫ d1) ≫ fst_Da))
        (yoneda.map_preimage (eD.hom ≫ R_D.toSource))
      exact h.symm)).symm
  have obj_m_hR (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).snd = obj_m_qF b s := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
    rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).apply_symm_apply]
    have hbD : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).snd =
        ((s ≫ d1) ≫ fst_Da) ≫ gD :=
      (R_D.toBase_app b (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).symm.trans (by
        have h := congrArg (fun η => η.app b ((s ≫ d1) ≫ fst_Da))
          (yoneda.map_preimage (eD.hom ≫ R_D.toBase))
        exact h.symm)
    refine hbD.trans ?_
    rw [Category.assoc, Category.assoc]
    exact congrArg (s ≫ ·) (Limits.pullback.condition (f := g1) (g := pr1)).symm
  let obj_m_iso_eq (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (rAκ.app ⟨b⟩).toFunctor.obj (obj_m_qD b s) ≅
        (rAκ.app ⟨b⟩).toFunctor.obj (obj_m_qF b s) :=
    (rA.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_hL b s)) ≪≫
      (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).iso ≪≫
      (rAκ.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_hR b s))
  have obj_m_iso_eq_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (obj_m_iso_eq b s).hom =
        (rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s)) ≫
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).iso.hom ≫
        (rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s)) := rfl
  let obj_m_iso_rT (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (rT.app ⟨b⟩).toFunctor.obj (obj_m_qF b s) ≅
        (rT.app ⟨b⟩).toFunctor.obj (obj_m_qD b s) :=
    (hιT_ff b).preimageIso
      ((eT b).app (obj_m_qF b s) ≪≫ (obj_m_iso_eq b s).symm ≪≫
        ((eT b).app (obj_m_qD b s)).symm)
  have obj_m_iso_rT_map (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (ιT.app ⟨b⟩).toFunctor.map (obj_m_iso_rT b s).hom =
        (eT b).hom.app (obj_m_qF b s) ≫
        (obj_m_iso_eq b s).inv ≫
        (eT b).inv.app (obj_m_qD b s) :=
    (hιT_ff b).map_preimage _
  have obj_m_qF_eq (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (RF.objOf (πF.a.app b (s ≫ f1))).snd = obj_m_qF b s := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
    exact (RF.toBase_app b _).symm.trans (by
      have h := congrArg (fun η => η.app b (s ≫ f1))
        (yoneda.map_preimage (πF.a ≫ RF.toBase))
      exact h.symm)
  let obj_m (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      CategoryTheory.Limits.CategoricalPullback (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    { fst := (RF.objOf (πF.a.app b (s ≫ f1))).fst
      snd := obj_m_qD b s
      iso := (RF.objOf (πF.a.app b (s ≫ f1))).iso ≪≫
        (rT.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_qF_eq b s)) ≪≫
        obj_m_iso_rT b s }
  have obj_m_iso_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (obj_m b s).iso.hom =
        (RF.objOf (πF.a.app b (s ≫ f1))).iso.hom ≫
        (rT.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_qF_eq b s)) ≫
        (obj_m_iso_rT b s).hom := rfl
  { app := fun b => TypeCat.ofHom fun s => RF.pointOf (obj_m b s)
    naturality := fun b b' v => by
        ext s
        change RF.pointOf (obj_m b' (v.unop ≫ s)) = RF.space.map v (RF.pointOf (obj_m b s))
        rw [← RF.pointOf_restrict v (obj_m b s)]
        apply RF.pointOf_eq_iff.mpr
        let vLoc := v.toLoc
        let xF := RF.objOf (πF.a.app b (s ≫ f1))
        let xF' := RF.objOf (πF.a.app b' ((v.unop ≫ s) ≫ f1))
        let xD := R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))
        let xD' := R_D.objOf (eD.hom.app b' (((v.unop ≫ s) ≫ d1) ≫ fst_Da))
        have hmapF : πF.a.app b' ((v.unop ≫ s) ≫ f1) =
            RF.space.map v (πF.a.app b (s ≫ f1)) := by
          have hn := congrArg (fun η : (yoneda.obj F).obj b ⟶ RF.space.obj b' => η (s ≫ f1))
            (πF.a.naturality v)
          exact (congrArg (πF.a.app b') (Category.assoc v.unop s f1)).trans hn
        have hmapD : eD.hom.app b' (((v.unop ≫ s) ≫ d1) ≫ fst_Da) =
            R_D.space.map v (eD.hom.app b ((s ≫ d1) ≫ fst_Da)) := by
          have hn := congrArg
              (fun η : (yoneda.obj D).obj b ⟶ R_D.space.obj b' => η ((s ≫ d1) ≫ fst_Da))
              (eD.hom.naturality v)
          exact (congrArg (eD.hom.app b') (by
            change (((v.unop ≫ s) ≫ d1) ≫ fst_Da) = v.unop ≫ ((s ≫ d1) ≫ fst_Da)
            simp only [Category.assoc])).trans hn
        let hnatF : xF' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj xF :=
          eqToIso (congrArg RF.objOf hmapF) ≪≫ (RF.naturality v).app ⟨⟨πF.a.app b (s ≫ f1)⟩⟩
        let hnatD : xD' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} rA rAκ v).obj xD :=
          eqToIso (congrArg R_D.objOf hmapD) ≪≫
            (R_D.naturality v).app ⟨⟨eD.hom.app b ((s ≫ d1) ≫ fst_Da)⟩⟩
        let hfst : xF'.fst ≅
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj (obj_m b s)).fst :=
          { hom := hnatF.hom.fst, inv := hnatF.inv.fst
            hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
              hnatF.hom_inv_id
            inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst
              hnatF.inv_hom_id }
        have hsnd_eq : obj_m_qD b' (v.unop ≫ s) =
            ((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.obj (obj_m_qD b s) := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b').injective
          change ((v.unop ≫ s) ≫ d1) ≫ snd_Da = v.unop ≫ ((s ≫ d1) ≫ snd_Da)
          simp only [Category.assoc]
        have hqF_v : obj_m_qF b' (v.unop ≫ s) =
            ((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.obj (obj_m_qF b s) := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b').injective
          change ((v.unop ≫ s) ≫ f1) ≫ g1 = v.unop ≫ ((s ≫ f1) ≫ g1)
          simp only [Category.assoc]
        refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso hfst (eqToIso hsnd_eq) ?_⟩
        erw [hmap_iso_RF v (obj_m b s)]
        have hF_w := hnatF.hom.w
        erw [hmap_iso_RF v xF] at hF_w
        have hF_w' : (uT.app ⟨b'⟩).toFunctor.map hnatF.hom.fst ≫
              (uT.naturality vLoc).hom.toNatTrans.app xF.fst ≫
              (T_st.toSchPseudofunctor.map vLoc).toFunctor.map xF.iso.hom =
            xF'.iso.hom ≫ (rT.app ⟨b'⟩).toFunctor.map hnatF.hom.snd ≫
              (rT.naturality vLoc).hom.toNatTrans.app xF.snd := by
          have hinv : (rT.naturality vLoc).inv.toNatTrans.app xF.snd ≫
              (rT.naturality vLoc).hom.toNatTrans.app xF.snd = 𝟙 _ :=
            congrArg (fun η => η.toNatTrans.app xF.snd) (rT.naturality vLoc).inv_hom_id
          have h := congrArg (· ≫ (rT.naturality vLoc).hom.toNatTrans.app xF.snd) hF_w
          exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans (h.trans (Category.assoc _ _ _))
        have hD_w := hnatD.hom.w
        erw [hmap_iso_RD v xD] at hD_w
        have hD_w' : (rA.app ⟨b'⟩).toFunctor.map hnatD.hom.fst ≫
              (rA.naturality vLoc).hom.toNatTrans.app xD.fst ≫
              (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom =
            xD'.iso.hom ≫ (rAκ.app ⟨b'⟩).toFunctor.map hnatD.hom.snd ≫
              (rAκ.naturality vLoc).hom.toNatTrans.app xD.snd := by
          have hinv : (rAκ.naturality vLoc).inv.toNatTrans.app xD.snd ≫
              (rAκ.naturality vLoc).hom.toNatTrans.app xD.snd = 𝟙 _ :=
            congrArg (fun η => η.toNatTrans.app xD.snd) (rAκ.naturality vLoc).inv_hom_id
          have h := congrArg (· ≫ (rAκ.naturality vLoc).hom.toNatTrans.app xD.snd) hD_w
          exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans (h.trans (Category.assoc _ _ _))
        have hiso_eq_nat :
            (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
              (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s) ≫
              (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).hom =
            (obj_m_iso_eq b' (v.unop ≫ s)).hom ≫
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) ≫
              (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) := by
          have hnat_rA :
              (rA.app ⟨b'⟩).toFunctor.map
                  (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_m_hL b s))) ≫
                (rA.naturality vLoc).hom.toNatTrans.app xD.fst =
              (rA.naturality vLoc).hom.toNatTrans.app
                  (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s))) :=
            (rA.naturality vLoc).hom.toNatTrans.naturality (eqToHom (obj_m_hL b s))
          have hnat_rAκ :
              (rAκ.app ⟨b'⟩).toFunctor.map
                  (((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_m_hR b s))) ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) =
              (rAκ.naturality vLoc).hom.toNatTrans.app xD.snd ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) :=
            (rAκ.naturality vLoc).hom.toNatTrans.naturality (eqToHom (obj_m_hR b s))
          have hA_comm :
              ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                ((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                  (obj_m_qD b s) ≫
                ((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                  (eqToHom (obj_m_hL b s)) =
              eqToHom (obj_m_hL b' (v.unop ≫ s)) ≫ hnatD.hom.fst := hdisc_hom_eq _ _
          have hS_comm :
              hnatD.hom.snd ≫
                ((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                  (eqToHom (obj_m_hR b s)) =
              eqToHom (obj_m_hR b' (v.unop ≫ s)) ≫ eqToHom hqF_v := hdisc_hom_eq _ _
          have h1 : (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                    (obj_m_qD b s)) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_m_hL b s))) =
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_hL b' (v.unop ≫ s))) ≫
                (rA.app ⟨b'⟩).toFunctor.map hnatD.hom.fst :=
            (congrArg _ ((rA.app ⟨b'⟩).toFunctor.map_comp _ _).symm).trans
              (((rA.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
                ((congrArg (rA.app ⟨b'⟩).toFunctor.map hA_comm).trans
                  ((rA.app ⟨b'⟩).toFunctor.map_comp _ _)))
          have h2 : (rAκ.app ⟨b'⟩).toFunctor.map hnatD.hom.snd ≫
                (rAκ.app ⟨b'⟩).toFunctor.map
                  (((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_m_hR b s))) =
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_hR b' (v.unop ≫ s))) ≫
                (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) :=
            ((rAκ.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
              ((congrArg (rAκ.app ⟨b'⟩).toFunctor.map hS_comm).trans
                ((rAκ.app ⟨b'⟩).toFunctor.map_comp _ _))
          have hYmap : (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).hom =
              (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s))) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) :=
            (congrArg (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq_hom b s)).trans
              (((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).trans
                (congrArg (_ ≫ ·) ((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _)))
          have hstep1 :
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).hom =
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                    (obj_m_qD b s)) ≫
                ((rA.naturality vLoc).hom.toNatTrans.app
                    (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) ≫
                  (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                    ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s)))) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) := by
            refine congrArg ((rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫ ·) ?_
            refine (congrArg₂ (· ≫ ·) (hrAκ_nat v (obj_m_qD b s)) hYmap).trans ?_
            exact (Category.assoc _ _ _).trans
              (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
          have hstep2 :
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                    (obj_m_qD b s)) ≫
                ((rA.naturality vLoc).hom.toNatTrans.app
                    (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) ≫
                  (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                    ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s)))) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) =
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_hL b' (v.unop ≫ s))) ≫
                ((rA.app ⟨b'⟩).toFunctor.map hnatD.hom.fst ≫
                  (rA.naturality vLoc).hom.toNatTrans.app xD.fst ≫
                  (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) := by
            have h' := congrArg (fun t =>
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                    (obj_m_qD b s)) ≫
                t ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s)))) hnat_rA.symm
            refine h'.trans ?_
            have hre : ∀ {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Y'.toSchPseudofunctor.obj ⟨b'⟩}
                (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (f₃ : c₃ ⟶ c₄) (f₄ : c₄ ⟶ c₅)
                (f₅ : c₅ ⟶ c₆) (f₆ : c₆ ⟶ c₇)
                {d : Y'.toSchPseudofunctor.obj ⟨b'⟩} (g₁ : c₁ ⟶ d) (g₂ : d ⟶ c₄),
                f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ →
                f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ f₅ ≫ f₆ = g₁ ≫ (g₂ ≫ f₄ ≫ f₅) ≫ f₆ := by
              intro c₁ c₂ c₃ c₄ c₅ c₆ c₇ f₁ f₂ f₃ f₄ f₅ f₆ d g₁ g₂ heq
              calc f₁ ≫ f₂ ≫ (f₃ ≫ f₄) ≫ f₅ ≫ f₆
                  = (f₁ ≫ f₂ ≫ f₃) ≫ (f₄ ≫ f₅) ≫ f₆ := by simp only [Category.assoc]
                _ = (g₁ ≫ g₂) ≫ (f₄ ≫ f₅) ≫ f₆ := congrArg (· ≫ _) heq
                _ = g₁ ≫ (g₂ ≫ f₄ ≫ f₅) ≫ f₆ := by simp only [Category.assoc]
            exact hre _ _ _ _ _ _ _ _ h1
          have hstep3 :
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_hL b' (v.unop ≫ s))) ≫
                ((rA.app ⟨b'⟩).toFunctor.map hnatD.hom.fst ≫
                  (rA.naturality vLoc).hom.toNatTrans.app xD.fst ≫
                  (Y'.toSchPseudofunctor.map vLoc).toFunctor.map xD.iso.hom) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s))) =
              (obj_m_iso_eq b' (v.unop ≫ s)).hom ≫
                (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) := by
            have h' := congrArg (fun t =>
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_hL b' (v.unop ≫ s))) ≫
                t ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s)))) hD_w'
            refine h'.trans ?_
            have hre : ∀ {c₁ c₂ c₃ c₄ c₅ c₆ : Y'.toSchPseudofunctor.obj ⟨b'⟩}
                (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (f₃ : c₃ ⟶ c₄) (f₄ : c₄ ⟶ c₅)
                (f₅ : c₅ ⟶ c₆) {e : Y'.toSchPseudofunctor.obj ⟨b'⟩}
                (k₁ : c₄ ⟶ e) (k₂ : e ⟶ c₆)
                {d : Y'.toSchPseudofunctor.obj ⟨b'⟩} (g₁ : c₃ ⟶ d) (g₂ : d ⟶ e),
                k₁ ≫ k₂ = f₄ ≫ f₅ →
                f₃ ≫ k₁ = g₁ ≫ g₂ →
                f₁ ≫ (f₂ ≫ f₃ ≫ f₄) ≫ f₅ = (f₁ ≫ f₂ ≫ g₁) ≫ g₂ ≫ k₂ := by
              intro c₁ c₂ c₃ c₄ c₅ c₆ f₁ f₂ f₃ f₄ f₅ e k₁ k₂ d g₁ g₂ hk hg
              calc f₁ ≫ (f₂ ≫ f₃ ≫ f₄) ≫ f₅
                  = f₁ ≫ f₂ ≫ f₃ ≫ (f₄ ≫ f₅) := by simp only [Category.assoc]
                _ = f₁ ≫ f₂ ≫ f₃ ≫ (k₁ ≫ k₂) := congrArg (f₁ ≫ f₂ ≫ f₃ ≫ ·) hk.symm
                _ = f₁ ≫ f₂ ≫ (f₃ ≫ k₁) ≫ k₂ := by simp only [Category.assoc]
                _ = f₁ ≫ f₂ ≫ (g₁ ≫ g₂) ≫ k₂ := congrArg (f₁ ≫ f₂ ≫ · ≫ k₂) hg
                _ = (f₁ ≫ f₂ ≫ g₁) ≫ g₂ ≫ k₂ := by simp only [Category.assoc]
            exact (hre _ _ _ _ _ _ _ _ _ hnat_rAκ h2).trans
              (congrArg (· ≫ _) (obj_m_iso_eq_hom b' (v.unop ≫ s)).symm)
          exact hstep1.trans (hstep2.trans hstep3)
        have hiso_rT_nat :
            (rT.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) ≫
              (rT.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) ≫
              (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_rT b s).hom =
            (obj_m_iso_rT b' (v.unop ≫ s)).hom ≫
              (rT.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
              (rT.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s) := by
          apply (hιT_ff b').map_injective
          apply (cancel_mono ((ιT.naturality vLoc).hom.toNatTrans.app
            ((rT.app ⟨b⟩).toFunctor.obj (obj_m_qD b s)))).mp
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          have hnat_ιT :
              (ιT.app ⟨b'⟩).toFunctor.map
                  ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_rT b s).hom) ≫
                (ιT.naturality vLoc).hom.toNatTrans.app
                  ((rT.app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) =
              (ιT.naturality vLoc).hom.toNatTrans.app
                  ((rT.app ⟨b⟩).toFunctor.obj (obj_m_qF b s)) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((ιT.app ⟨b⟩).toFunctor.map (obj_m_iso_rT b s).hom) :=
            (ιT.naturality vLoc).hom.toNatTrans.naturality (obj_m_iso_rT b s).hom
          rw [hnat_ιT, obj_m_iso_rT_map b', obj_m_iso_rT_map b]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          rw [reassoc_of% (herT_nat v (obj_m_qF b s)).symm,
            reassoc_of% (herT_hom_nat (eqToHom hqF_v)),
            reassoc_of% (herT_inv_nat (eqToHom hsnd_eq)).symm,
            ← herT_nat_inv v (obj_m_qD b s)]
          have hmid_eq :
              (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).inv =
              (obj_m_iso_eq b' (v.unop ≫ s)).inv ≫
                (rAκ.app ⟨b'⟩).toFunctor.map (eqToHom hsnd_eq) ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s) := by
            apply (cancel_epi (obj_m_iso_eq b' (v.unop ≫ s)).hom).mp
            apply (cancel_mono ((Y'.toSchPseudofunctor.map vLoc).toFunctor.map
              (obj_m_iso_eq b s).hom)).mp
            simp only [Category.assoc]
            have h1 : (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).inv ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_eq b s).hom = 𝟙 _ :=
              ((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).symm.trans
                ((congrArg (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  (obj_m_iso_eq b s).inv_hom_id).trans
                  ((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_id _))
            rw [h1]
            erw [Category.comp_id]
            rw [Iso.hom_inv_id_assoc]
            exact hiso_eq_nat.symm
          rw [reassoc_of% hmid_eq]
        apply (cancel_mono ((rT.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s))).mp
        have hrinv : (rT.naturality vLoc).inv.toNatTrans.app (obj_m_qD b s) ≫
            (rT.naturality vLoc).hom.toNatTrans.app (obj_m_qD b s) = 𝟙 _ :=
          congrArg (fun η => η.toNatTrans.app (obj_m_qD b s)) (rT.naturality vLoc).inv_hom_id
        refine (comp_assoc_inv_cancel _ _ _ _ _ hrinv).trans ?_
        have hTmap : (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m b s).iso.hom =
            (T_st.toSchPseudofunctor.map vLoc).toFunctor.map xF.iso.hom ≫
            (T_st.toSchPseudofunctor.map vLoc).toFunctor.map
              ((rT.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_qF_eq b s))) ≫
            (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_rT b s).hom :=
          (congrArg (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_m_iso_hom b s)).trans
            (((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).trans
              (congrArg (_ ≫ ·) ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _)))
        have hnat_rT :
            (rT.app ⟨b'⟩).toFunctor.map
                (((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                  (eqToHom (obj_m_qF_eq b s))) ≫
              (rT.naturality vLoc).hom.toNatTrans.app (obj_m_qF b s) =
            (rT.naturality vLoc).hom.toNatTrans.app xF.snd ≫
              (T_st.toSchPseudofunctor.map vLoc).toFunctor.map
                ((rT.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_qF_eq b s))) :=
          (rT.naturality vLoc).hom.toNatTrans.naturality (eqToHom (obj_m_qF_eq b s))
        have hS_F : hnatF.hom.snd ≫
              ((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                (eqToHom (obj_m_qF_eq b s)) =
            eqToHom (obj_m_qF_eq b' (v.unop ≫ s)) ≫ eqToHom hqF_v := hdisc_hom_eq _ _
        have hS_F' : (rT.app ⟨b'⟩).toFunctor.map hnatF.hom.snd ≫
              (rT.app ⟨b'⟩).toFunctor.map
                (((schemeStack Sκ).toSchPseudofunctor.map vLoc).toFunctor.map
                  (eqToHom (obj_m_qF_eq b s))) =
            (rT.app ⟨b'⟩).toFunctor.map (eqToHom (obj_m_qF_eq b' (v.unop ≫ s))) ≫
              (rT.app ⟨b'⟩).toFunctor.map (eqToHom hqF_v) :=
          ((rT.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
            ((congrArg (rT.app ⟨b'⟩).toFunctor.map hS_F).trans
              ((rT.app ⟨b'⟩).toFunctor.map_comp _ _))
        have hre_m : ∀ {c₁ c₂ c₃ c₄ c₅ c₆ : T_st.toSchPseudofunctor.obj ⟨b'⟩}
            (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (f₃ : c₃ ⟶ c₄) (f₄ : c₄ ⟶ c₅) (f₅ : c₅ ⟶ c₆)
            {d₁ d₂ d₃ d₄ d₅ d₆ : T_st.toSchPseudofunctor.obj ⟨b'⟩}
            (g₁ : c₁ ⟶ d₁) (g₂ : d₁ ⟶ d₂) (g₃ : d₂ ⟶ d₃) (g₄ : d₃ ⟶ d₄) (g₅ : d₄ ⟶ c₆)
            (k₁ : d₁ ⟶ d₅) (k₂ : d₅ ⟶ c₄) (m₁ : d₅ ⟶ d₆) (m₂ : d₆ ⟶ c₅) (n₁ : d₂ ⟶ d₆),
            f₁ ≫ f₂ ≫ f₃ = g₁ ≫ k₁ ≫ k₂ →
            m₁ ≫ m₂ = k₂ ≫ f₄ →
            k₁ ≫ m₁ = g₂ ≫ n₁ →
            n₁ ≫ m₂ ≫ f₅ = g₃ ≫ g₄ ≫ g₅ →
            f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = ((g₁ ≫ g₂ ≫ g₃) ≫ g₄) ≫ g₅ := by
          intro c₁ c₂ c₃ c₄ c₅ c₆ f₁ f₂ f₃ f₄ f₅ d₁ d₂ d₃ d₄ d₅ d₆
            g₁ g₂ g₃ g₄ g₅ k₁ k₂ m₁ m₂ n₁ h1 h2 h3 h4
          calc f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅
              = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅ := by simp only [Category.assoc]
            _ = (g₁ ≫ k₁ ≫ k₂) ≫ f₄ ≫ f₅ := congrArg (· ≫ f₄ ≫ f₅) h1
            _ = g₁ ≫ k₁ ≫ (k₂ ≫ f₄) ≫ f₅ := by simp only [Category.assoc]
            _ = g₁ ≫ k₁ ≫ (m₁ ≫ m₂) ≫ f₅ := congrArg (fun t => g₁ ≫ k₁ ≫ t ≫ f₅) h2.symm
            _ = g₁ ≫ (k₁ ≫ m₁) ≫ m₂ ≫ f₅ := by simp only [Category.assoc]
            _ = g₁ ≫ (g₂ ≫ n₁) ≫ m₂ ≫ f₅ := congrArg (fun t => g₁ ≫ t ≫ m₂ ≫ f₅) h3
            _ = g₁ ≫ g₂ ≫ (n₁ ≫ m₂ ≫ f₅) := by simp only [Category.assoc]
            _ = g₁ ≫ g₂ ≫ (g₃ ≫ g₄ ≫ g₅) := congrArg (fun t => g₁ ≫ g₂ ≫ t) h4
            _ = ((g₁ ≫ g₂ ≫ g₃) ≫ g₄) ≫ g₅ := by simp only [Category.assoc]
        exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hTmap)).trans
          (hre_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF_w' hnat_rT hS_F' hiso_rT_nat) }

private noncomputable def buildFFToRD
    {T_st Y' : StackInGroupoids.{u}}
    {UT Sκ A : Scheme.{u}}
    (fromSpec : Sκ ⟶ A)
    (uT : StackInGroupoids.Hom (schemeStack UT) T_st)
    (rT : StackInGroupoids.Hom (schemeStack Sκ) T_st)
    (ιT : StackInGroupoids.Hom T_st Y')
    (rA : StackInGroupoids.Hom (schemeStack A) Y')
    (erT : @Iso ((schemeStack Sκ).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (rT.vcomp ιT) ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (RF : SpaceRep uT rT) (πF : EtalePresentation RF.space)
    (R_D : SpaceRep rA ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (eT : ∀ b : Scheme.{u}ᵒᵖ,
      (rT.app ⟨b⟩).toFunctor ⋙ (ιT.app ⟨b⟩).toFunctor ≅
        (((HodgeAtoms.schemeStackMap fromSpec).vcomp rA).app ⟨b⟩).toFunctor)
    (heT_eq : ∀ b : Scheme.{u}ᵒᵖ,
      eT b = Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp erT ⟨b⟩)) :
    yoneda.obj (Limits.pullback (yoneda.preimage (πF.a ≫ RF.toSource))
      (yoneda.preimage (πF.a ≫ RF.toSource))) ⟶ R_D.space :=
    let rAκ : StackInGroupoids.Hom (schemeStack Sκ) Y' :=
      (HodgeAtoms.schemeStackMap fromSpec).vcomp rA
    let F : Scheme.{u} := πF.U
    let g1 : F ⟶ Sκ := yoneda.preimage (πF.a ≫ RF.toBase)
    let g2 : F ⟶ UT := yoneda.preimage (πF.a ≫ RF.toSource)
    let p1 : Limits.pullback g2 g2 ⟶ F := Limits.pullback.fst g2 g2
    let p2 : Limits.pullback g2 g2 ⟶ F := Limits.pullback.snd g2 g2
    have he_hi : ∀ (b : Scheme.{u}ᵒᵖ) (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
        (eT b).hom.app q ≫ (eT b).inv.app q =
          𝟙 ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q)) :=
      fun b q => congrArg (fun η => η.app q) (eT b).hom_inv_id
    have hdisc_hom_eq : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
      intro S b x y f g; rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl
    have hmap_iso_RF : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (x : CategoryTheory.Limits.CategoricalPullback
          (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj x).iso.hom =
          (uT.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
          (T_st.toSchPseudofunctor.map v.toLoc).toFunctor.map x.iso.hom ≫
          (rT.naturality v.toLoc).inv.toNatTrans.app x.snd := by
      intro b b' v x
      erw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
    have hmap_iso_RD : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (x : CategoryTheory.Limits.CategoricalPullback
          (rA.app ⟨b⟩).toFunctor (rAκ.app ⟨b⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} rA rAκ v).obj x).iso.hom =
          (rA.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map x.iso.hom ≫
          (rAκ.naturality v.toLoc).inv.toNatTrans.app x.snd := by
      intro b b' v x
      erw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
    have hrAκ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
        (rAκ.naturality v.toLoc).hom.toNatTrans.app q =
          (rA.app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap fromSpec).naturality v.toLoc).hom.toNatTrans.app q) ≫
          (rA.naturality v.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj q) := by
      intro b b' v q
      change (𝟙 _ ≫ (rA.app ⟨b'⟩).toFunctor.map
          (((HodgeAtoms.schemeStackMap fromSpec).naturality v.toLoc).hom.toNatTrans.app q) ≫
        𝟙 _ ≫ (rA.naturality v.toLoc).hom.toNatTrans.app _ ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have herT_hom_nat : ∀ {b' : Scheme.{u}ᵒᵖ}
        {q₁ q₂ : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b'⟩} (f : q₁ ⟶ q₂),
        (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map f) ≫
          (eT b').hom.app q₂ =
        (eT b').hom.app q₁ ≫ (rAκ.app ⟨b'⟩).toFunctor.map f :=
      fun f => (eT _).hom.naturality f
    have herT_inv_nat : ∀ {b' : Scheme.{u}ᵒᵖ}
        {q₁ q₂ : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b'⟩} (f : q₁ ⟶ q₂),
        (rAκ.app ⟨b'⟩).toFunctor.map f ≫ (eT b').inv.app q₂ =
        (eT b').inv.app q₁ ≫
          (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map f) :=
      fun f => (eT _).inv.naturality f
    have herT_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
        ((eT b').hom.app (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)) ≫
          (rAκ.naturality v.toLoc).hom.toNatTrans.app q =
        (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
          (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).hom.app q) := by
      intro b b' v q
      rw [heT_eq b', heT_eq b]
      have hα := congrArg (fun η => η.toNatTrans.app q) (erT.hom.as.naturality v.toLoc)
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have hL : ((schemeStack Sκ).toSchPseudofunctor.map v.toLoc ◁ erT.hom.as.app ⟨b'⟩ ≫
            (rAκ.naturality v.toLoc).hom).toNatTrans.app q =
          (erT.hom.as.app ⟨b'⟩).toNatTrans.app
            (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q) ≫
          (rAκ.naturality v.toLoc).hom.toNatTrans.app q := rfl
      have hR : (((rT.vcomp ιT).naturality v.toLoc).hom ≫
            erT.hom.as.app ⟨b⟩ ▷ Y'.toSchPseudofunctor.map v.toLoc).toNatTrans.app q =
          (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
          (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((erT.hom.as.app ⟨b⟩).toNatTrans.app q) := by
        change (𝟙 _ ≫ (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
            𝟙 _ ≫ (ιT.naturality v.toLoc).hom.toNatTrans.app _ ≫ 𝟙 _) ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((erT.hom.as.app ⟨b⟩).toNatTrans.app q) = _
        simp only [Category.id_comp, Category.comp_id, Category.assoc]
      exact hL.symm.trans (hα.trans hR)
    have herT_nat_inv : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
        (rAκ.naturality v.toLoc).hom.toNatTrans.app q ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).inv.app q) =
        ((eT b').inv.app (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)) ≫
          (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality v.toLoc).hom.toNatTrans.app q) ≫
          (ιT.naturality v.toLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj q) := by
      intro b b' v q
      apply (cancel_epi ((eT b').hom.app
        (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q))).mp
      rw [← Category.assoc, herT_nat v q]
      have hl := he_hi b' (((schemeStack Sκ).toSchPseudofunctor.map v.toLoc).toFunctor.obj q)
      have hr : (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).hom.app q) ≫
          (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map ((eT b).inv.app q) =
          𝟙 ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.obj
            ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q))) :=
        ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp _ _).symm.trans
          ((congrArg (Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map (he_hi b q)).trans
            ((Y'.toSchPseudofunctor.map v.toLoc).toFunctor.map_id _))
      simp only [Category.assoc, hr]
      erw [Category.comp_id]
      rw [← Category.assoc ((eT b').hom.app _), hl]
      erw [Category.id_comp]
    have obj_kD_h12 (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (RF.objOf (πF.a.app b (s ≫ p2))).fst = (RF.objOf (πF.a.app b (s ≫ p1))).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b).injective
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
          (RF.objOf (πF.a.app b (s ≫ p1))).fst = (s ≫ p1) ≫ g2 :=
        (RF.toSource_app b (πF.a.app b (s ≫ p1))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p1))
            (yoneda.map_preimage (πF.a ≫ RF.toSource))
          exact h.symm)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
          (RF.objOf (πF.a.app b (s ≫ p2))).fst = (s ≫ p2) ≫ g2 :=
        (RF.toSource_app b (πF.a.app b (s ≫ p2))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p2))
            (yoneda.map_preimage (πF.a ≫ RF.toSource))
          exact h.symm)
      rw [h2, h1, Category.assoc, Category.assoc]
      exact congrArg (s ≫ ·) Limits.pullback.condition.symm
    let obj_kD_iso_t (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (rT.app ⟨b⟩).toFunctor.obj (RF.objOf (πF.a.app b (s ≫ p2))).snd ≅
          (rT.app ⟨b⟩).toFunctor.obj (RF.objOf (πF.a.app b (s ≫ p1))).snd :=
      (RF.objOf (πF.a.app b (s ≫ p2))).iso.symm ≪≫
        (uT.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_kD_h12 b s)) ≪≫
        (RF.objOf (πF.a.app b (s ≫ p1))).iso
    have obj_kD_iso_t_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (obj_kD_iso_t b s).hom =
          (RF.objOf (πF.a.app b (s ≫ p2))).iso.inv ≫
          (uT.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_h12 b s)) ≫
          (RF.objOf (πF.a.app b (s ≫ p1))).iso.hom := rfl
    have obj_kD_hA2 (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).symm
          (((s ≫ p2) ≫ g1) ≫ fromSpec) =
        ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj
          (RF.objOf (πF.a.app b (s ≫ p2))).snd := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).injective
      rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply]
      have hb2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
          (RF.objOf (πF.a.app b (s ≫ p2))).snd = (s ≫ p2) ≫ g1 :=
        (RF.toBase_app b (πF.a.app b (s ≫ p2))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p2))
            (yoneda.map_preimage (πF.a ≫ RF.toBase))
          exact h.symm)
      have hr : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b
          (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj
            (RF.objOf (πF.a.app b (s ≫ p2))).snd) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
            (RF.objOf (πF.a.app b (s ≫ p2))).snd) ≫ fromSpec := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply _
      rw [hr, hb2]
    let obj_kD (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        CategoryTheory.Limits.CategoricalPullback
          (rA.app ⟨b⟩).toFunctor (rAκ.app ⟨b⟩).toFunctor :=
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).symm
          (((s ≫ p2) ≫ g1) ≫ fromSpec)
        snd := (RF.objOf (πF.a.app b (s ≫ p1))).snd
        iso := (rA.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_kD_hA2 b s)) ≪≫
          ((eT b).app (RF.objOf (πF.a.app b (s ≫ p2))).snd).symm ≪≫
          (ιT.app ⟨b⟩).toFunctor.mapIso (obj_kD_iso_t b s) ≪≫
          (eT b).app (RF.objOf (πF.a.app b (s ≫ p1))).snd }
    have obj_kD_iso_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (obj_kD b s).iso.hom =
          (rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_hA2 b s)) ≫
          (eT b).inv.app (RF.objOf (πF.a.app b (s ≫ p2))).snd ≫
          (ιT.app ⟨b⟩).toFunctor.map (obj_kD_iso_t b s).hom ≫
          (eT b).hom.app (RF.objOf (πF.a.app b (s ≫ p1))).snd := rfl
    { app := fun b => TypeCat.ofHom fun s => R_D.pointOf (obj_kD b s)
      naturality := fun b b' v => by
          ext s
          change R_D.pointOf (obj_kD b' (v.unop ≫ s)) =
            R_D.space.map v (R_D.pointOf (obj_kD b s))
          rw [← R_D.pointOf_restrict v (obj_kD b s)]
          apply R_D.pointOf_eq_iff.mpr
          let vLoc := v.toLoc
          let x1 := RF.objOf (πF.a.app b (s ≫ p1))
          let x1' := RF.objOf (πF.a.app b' ((v.unop ≫ s) ≫ p1))
          let x2 := RF.objOf (πF.a.app b (s ≫ p2))
          let x2' := RF.objOf (πF.a.app b' ((v.unop ≫ s) ≫ p2))
          have hmap1 : πF.a.app b' ((v.unop ≫ s) ≫ p1) =
              RF.space.map v (πF.a.app b (s ≫ p1)) := by
            have hn := congrArg
              (fun η : (yoneda.obj F).obj b ⟶ RF.space.obj b' => η (s ≫ p1))
              (πF.a.naturality v)
            exact (congrArg (πF.a.app b') (Category.assoc v.unop s p1)).trans hn
          have hmap2 : πF.a.app b' ((v.unop ≫ s) ≫ p2) =
              RF.space.map v (πF.a.app b (s ≫ p2)) := by
            have hn := congrArg
              (fun η : (yoneda.obj F).obj b ⟶ RF.space.obj b' => η (s ≫ p2))
              (πF.a.naturality v)
            exact (congrArg (πF.a.app b') (Category.assoc v.unop s p2)).trans hn
          let hnat1 : x1' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj x1 :=
            eqToIso (congrArg RF.objOf hmap1) ≪≫ (RF.naturality v).app ⟨⟨πF.a.app b (s ≫ p1)⟩⟩
          let hnat2 : x2' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} uT rT v).obj x2 :=
            eqToIso (congrArg RF.objOf hmap2) ≪≫ (RF.naturality v).app ⟨⟨πF.a.app b (s ≫ p2)⟩⟩
          have hfst_eq : (obj_kD b' (v.unop ≫ s)).fst =
              ((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.obj (obj_kD b s).fst := by
            apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b').injective
            change (((v.unop ≫ s) ≫ p2) ≫ g1) ≫ fromSpec = v.unop ≫ (((s ≫ p2) ≫ g1) ≫ fromSpec)
            simp only [Category.assoc]
          let hsnd : x1'.snd ≅
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} rA rAκ v).obj (obj_kD b s)).snd :=
            { hom := hnat1.hom.snd, inv := hnat1.inv.snd
              hom_inv_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd
                hnat1.hom_inv_id
              inv_hom_id := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd
                hnat1.inv_hom_id }
          refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (eqToIso hfst_eq) hsnd ?_⟩
          erw [hmap_iso_RD v (obj_kD b s)]
          have h1_w := hnat1.hom.w
          erw [hmap_iso_RF v x1] at h1_w
          have h1_w' : (uT.app ⟨b'⟩).toFunctor.map hnat1.hom.fst ≫
                (uT.naturality vLoc).hom.toNatTrans.app x1.fst ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x1.iso.hom =
              x1'.iso.hom ≫ (rT.app ⟨b'⟩).toFunctor.map hnat1.hom.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x1.snd := by
            have hinv : (rT.naturality vLoc).inv.toNatTrans.app x1.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x1.snd = 𝟙 _ :=
              congrArg (fun η => η.toNatTrans.app x1.snd) (rT.naturality vLoc).inv_hom_id
            have h := congrArg (· ≫ (rT.naturality vLoc).hom.toNatTrans.app x1.snd) h1_w
            exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans
              (h.trans (Category.assoc _ _ _))
          have h2_w := hnat2.hom.w
          erw [hmap_iso_RF v x2] at h2_w
          have h2_w' : (uT.app ⟨b'⟩).toFunctor.map hnat2.hom.fst ≫
                (uT.naturality vLoc).hom.toNatTrans.app x2.fst ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.hom =
              x2'.iso.hom ≫ (rT.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x2.snd := by
            have hinv : (rT.naturality vLoc).inv.toNatTrans.app x2.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x2.snd = 𝟙 _ :=
              congrArg (fun η => η.toNatTrans.app x2.snd) (rT.naturality vLoc).inv_hom_id
            have h := congrArg (· ≫ (rT.naturality vLoc).hom.toNatTrans.app x2.snd) h2_w
            exact (comp_assoc_inv_cancel _ _ _ _ _ hinv).symm.trans
              (h.trans (Category.assoc _ _ _))
          have h2_w_inv : (rT.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x2.snd ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.inv =
              x2'.iso.inv ≫ (uT.app ⟨b'⟩).toFunctor.map hnat2.hom.fst ≫
                (uT.naturality vLoc).hom.toNatTrans.app x2.fst := by
            have hx_inv : (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.hom ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.inv = 𝟙 _ :=
              ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).symm.trans
                ((congrArg (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.hom_inv_id).trans
                  ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_id _))
            have hre_inv : ∀ {c₁ c₂ c₃ c₄ d₁ d₂ : T_st.toSchPseudofunctor.obj ⟨b'⟩}
                (f₁ : c₁ ⟶ c₂) (g₁ : c₂ ⟶ c₃) (x : c₃ ⟶ c₄) (xi : c₄ ⟶ c₃)
                (k : c₁ ⟶ d₁) (ki : d₁ ⟶ c₁) (f₂ : d₁ ⟶ d₂) (g₂ : d₂ ⟶ c₄),
                f₁ ≫ g₁ ≫ x = k ≫ f₂ ≫ g₂ →
                x ≫ xi = 𝟙 c₃ →
                ki ≫ k = 𝟙 d₁ →
                f₂ ≫ g₂ ≫ xi = ki ≫ f₁ ≫ g₁ := by
              intro c₁ c₂ c₃ c₄ d₁ d₂ f₁ g₁ x xi k ki f₂ g₂ h hx hk
              calc f₂ ≫ g₂ ≫ xi
                  = 𝟙 _ ≫ f₂ ≫ g₂ ≫ xi := (Category.id_comp _).symm
                _ = (ki ≫ k) ≫ f₂ ≫ g₂ ≫ xi := congrArg (· ≫ _) hk.symm
                _ = ki ≫ (k ≫ f₂ ≫ g₂) ≫ xi := by simp only [Category.assoc]
                _ = ki ≫ (f₁ ≫ g₁ ≫ x) ≫ xi := congrArg (fun t => ki ≫ t ≫ xi) h.symm
                _ = ki ≫ f₁ ≫ g₁ ≫ (x ≫ xi) := by simp only [Category.assoc]
                _ = ki ≫ f₁ ≫ g₁ ≫ 𝟙 _ := congrArg (fun t => ki ≫ f₁ ≫ g₁ ≫ t) hx
                _ = ki ≫ f₁ ≫ g₁ := by simp only [Category.comp_id]
            exact hre_inv _ _ _ _ _ _ _ _ h2_w' hx_inv x2'.iso.inv_hom_id
          have hiso_t_nat :
              (rT.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x2.snd ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_t b s).hom =
              (obj_kD_iso_t b' (v.unop ≫ s)).hom ≫
                (rT.app ⟨b'⟩).toFunctor.map hnat1.hom.snd ≫
                (rT.naturality vLoc).hom.toNatTrans.app x1.snd := by
            have hTmap : (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_t b s).hom =
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x2.iso.inv ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((uT.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_h12 b s))) ≫
                (T_st.toSchPseudofunctor.map vLoc).toFunctor.map x1.iso.hom :=
              (congrArg (T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_t_hom b s)).trans
                (((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).trans
                  (congrArg (_ ≫ ·) ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _)))
            have hnat_uT :
                (uT.app ⟨b'⟩).toFunctor.map
                    (((schemeStack UT).toSchPseudofunctor.map vLoc).toFunctor.map
                      (eqToHom (obj_kD_h12 b s))) ≫
                  (uT.naturality vLoc).hom.toNatTrans.app x1.fst =
                (uT.naturality vLoc).hom.toNatTrans.app x2.fst ≫
                  (T_st.toSchPseudofunctor.map vLoc).toFunctor.map
                    ((uT.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_h12 b s))) :=
              (uT.naturality vLoc).hom.toNatTrans.naturality (eqToHom (obj_kD_h12 b s))
            have hUT_comm : hnat2.hom.fst ≫
                  ((schemeStack UT).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_kD_h12 b s)) =
                eqToHom (obj_kD_h12 b' (v.unop ≫ s)) ≫ hnat1.hom.fst := hdisc_hom_eq _ _
            have hUT_comm' : (uT.app ⟨b'⟩).toFunctor.map hnat2.hom.fst ≫
                  (uT.app ⟨b'⟩).toFunctor.map
                    (((schemeStack UT).toSchPseudofunctor.map vLoc).toFunctor.map
                      (eqToHom (obj_kD_h12 b s))) =
                (uT.app ⟨b'⟩).toFunctor.map (eqToHom (obj_kD_h12 b' (v.unop ≫ s))) ≫
                  (uT.app ⟨b'⟩).toFunctor.map hnat1.hom.fst :=
              ((uT.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
                ((congrArg (uT.app ⟨b'⟩).toFunctor.map hUT_comm).trans
                  ((uT.app ⟨b'⟩).toFunctor.map_comp _ _))
            have hre_t : ∀ {c₁ c₂ c₃ c₄ c₅ c₆ : T_st.toSchPseudofunctor.obj ⟨b'⟩}
                (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (f₃ : c₃ ⟶ c₄) (f₄ : c₄ ⟶ c₅) (f₅ : c₅ ⟶ c₆)
                {d₁ d₂ d₃ d₄ d₅ d₆ : T_st.toSchPseudofunctor.obj ⟨b'⟩}
                (g₁ : c₁ ⟶ d₁) (g₂ : d₁ ⟶ d₂) (g₃ : d₂ ⟶ d₃) (g₄ : d₃ ⟶ d₄) (g₅ : d₄ ⟶ c₆)
                (k₁ : d₁ ⟶ d₅) (k₂ : d₅ ⟶ c₄) (m₁ : d₅ ⟶ d₆) (m₂ : d₆ ⟶ c₅) (n₁ : d₂ ⟶ d₆),
                f₁ ≫ f₂ ≫ f₃ = g₁ ≫ k₁ ≫ k₂ →
                m₁ ≫ m₂ = k₂ ≫ f₄ →
                k₁ ≫ m₁ = g₂ ≫ n₁ →
                n₁ ≫ m₂ ≫ f₅ = g₃ ≫ g₄ ≫ g₅ →
                f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = (g₁ ≫ g₂ ≫ g₃) ≫ g₄ ≫ g₅ := by
              intro c₁ c₂ c₃ c₄ c₅ c₆ f₁ f₂ f₃ f₄ f₅ d₁ d₂ d₃ d₄ d₅ d₆
                g₁ g₂ g₃ g₄ g₅ k₁ k₂ m₁ m₂ n₁ h1 h2 h3 h4
              calc f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅
                  = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅ := by simp only [Category.assoc]
                _ = (g₁ ≫ k₁ ≫ k₂) ≫ f₄ ≫ f₅ := congrArg (· ≫ f₄ ≫ f₅) h1
                _ = g₁ ≫ k₁ ≫ (k₂ ≫ f₄) ≫ f₅ := by simp only [Category.assoc]
                _ = g₁ ≫ k₁ ≫ (m₁ ≫ m₂) ≫ f₅ := congrArg (fun t => g₁ ≫ k₁ ≫ t ≫ f₅) h2.symm
                _ = g₁ ≫ (k₁ ≫ m₁) ≫ m₂ ≫ f₅ := by simp only [Category.assoc]
                _ = g₁ ≫ (g₂ ≫ n₁) ≫ m₂ ≫ f₅ := congrArg (fun t => g₁ ≫ t ≫ m₂ ≫ f₅) h3
                _ = g₁ ≫ g₂ ≫ (n₁ ≫ m₂ ≫ f₅) := by simp only [Category.assoc]
                _ = g₁ ≫ g₂ ≫ (g₃ ≫ g₄ ≫ g₅) := congrArg (fun t => g₁ ≫ g₂ ≫ t) h4
                _ = (g₁ ≫ g₂ ≫ g₃) ≫ g₄ ≫ g₅ := by simp only [Category.assoc]
            exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hTmap)).trans
              (hre_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2_w_inv hnat_uT hUT_comm' h1_w')
          apply (cancel_mono ((rAκ.naturality vLoc).hom.toNatTrans.app x1.snd)).mp
          have hrinv : (rAκ.naturality vLoc).inv.toNatTrans.app x1.snd ≫
              (rAκ.naturality vLoc).hom.toNatTrans.app x1.snd = 𝟙 _ :=
            congrArg (fun η => η.toNatTrans.app x1.snd) (rAκ.naturality vLoc).inv_hom_id
          refine (comp_assoc_inv_cancel _ _ _ _ _ hrinv).trans ?_
          have hYmap : (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD b s).iso.hom =
              (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_hA2 b s))) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map ((eT b).inv.app x2.snd) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((ιT.app ⟨b⟩).toFunctor.map (obj_kD_iso_t b s).hom) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map ((eT b).hom.app x1.snd) :=
            (congrArg (Y'.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_hom b s)).trans
              (((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).trans
                (congrArg (_ ≫ ·)
                  (((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _).trans
                    (congrArg (_ ≫ ·) ((Y'.toSchPseudofunctor.map vLoc).toFunctor.map_comp _ _)))))
          have hnat_rA :
              (rA.app ⟨b'⟩).toFunctor.map
                  (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_kD_hA2 b s))) ≫
                (rA.naturality vLoc).hom.toNatTrans.app
                  (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj x2.snd) =
              (rA.naturality vLoc).hom.toNatTrans.app (obj_kD b s).fst ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_hA2 b s))) :=
            (rA.naturality vLoc).hom.toNatTrans.naturality (eqToHom (obj_kD_hA2 b s))
          have hA_comm : eqToHom hfst_eq ≫
                ((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                  (eqToHom (obj_kD_hA2 b s)) =
              eqToHom (obj_kD_hA2 b' (v.unop ≫ s)) ≫
                ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                ((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app x2.snd :=
            hdisc_hom_eq _ _
          have hA_comm' : (rA.app ⟨b'⟩).toFunctor.map (eqToHom hfst_eq) ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                    (eqToHom (obj_kD_hA2 b s))) =
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_kD_hA2 b' (v.unop ≫ s))) ≫
                (rAκ.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                (rA.app ⟨b'⟩).toFunctor.map
                  (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                    x2.snd) :=
            ((rA.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
              ((congrArg (rA.app ⟨b'⟩).toFunctor.map hA_comm).trans
                (((rA.app ⟨b'⟩).toFunctor.map_comp _ _).trans
                  (congrArg (_ ≫ ·) ((rA.app ⟨b'⟩).toFunctor.map_comp _ _))))
          have hfront :
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom hfst_eq) ≫
                (rA.naturality vLoc).hom.toNatTrans.app (obj_kD b s).fst ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_hA2 b s))) =
              (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_kD_hA2 b' (v.unop ≫ s))) ≫
                (rAκ.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                (rAκ.naturality vLoc).hom.toNatTrans.app x2.snd := by
            calc _ = (rA.app ⟨b'⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    ((rA.app ⟨b'⟩).toFunctor.map
                        (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                          (eqToHom (obj_kD_hA2 b s))) ≫
                      (rA.naturality vLoc).hom.toNatTrans.app
                        (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj x2.snd)) :=
                  congrArg (_ ≫ ·) hnat_rA.symm
              _ = ((rA.app ⟨b'⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    (rA.app ⟨b'⟩).toFunctor.map
                      (((schemeStack A).toSchPseudofunctor.map vLoc).toFunctor.map
                        (eqToHom (obj_kD_hA2 b s)))) ≫
                    (rA.naturality vLoc).hom.toNatTrans.app
                      (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj x2.snd) :=
                  (Category.assoc _ _ _).symm
              _ = ((rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_kD_hA2 b' (v.unop ≫ s))) ≫
                    (rAκ.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                    (rA.app ⟨b'⟩).toFunctor.map
                      (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                        x2.snd)) ≫
                    (rA.naturality vLoc).hom.toNatTrans.app
                      (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj x2.snd) :=
                  congrArg (· ≫ _) hA_comm'
              _ = (rA.app ⟨b'⟩).toFunctor.map (eqToHom (obj_kD_hA2 b' (v.unop ≫ s))) ≫
                    (rAκ.app ⟨b'⟩).toFunctor.map hnat2.hom.snd ≫
                    ((rA.app ⟨b'⟩).toFunctor.map
                        (((HodgeAtoms.schemeStackMap fromSpec).naturality vLoc).hom.toNatTrans.app
                          x2.snd) ≫
                      (rA.naturality vLoc).hom.toNatTrans.app
                        (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj x2.snd)) :=
                  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
              _ = _ := congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (hrAκ_nat v x2.snd).symm)
          have hnat_ιT :
              (ιT.app ⟨b'⟩).toFunctor.map
                  ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_t b s).hom) ≫
                (ιT.naturality vLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj x1.snd) =
              (ιT.naturality vLoc).hom.toNatTrans.app ((rT.app ⟨b⟩).toFunctor.obj x2.snd) ≫
                (Y'.toSchPseudofunctor.map vLoc).toFunctor.map
                  ((ιT.app ⟨b⟩).toFunctor.map (obj_kD_iso_t b s).hom) :=
            (ιT.naturality vLoc).hom.toNatTrans.naturality (obj_kD_iso_t b s).hom
          have hι_mid :
              (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map hnat2.hom.snd) ≫
              (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality vLoc).hom.toNatTrans.app x2.snd) ≫
              (ιT.app ⟨b'⟩).toFunctor.map
                ((T_st.toSchPseudofunctor.map vLoc).toFunctor.map (obj_kD_iso_t b s).hom) =
              (ιT.app ⟨b'⟩).toFunctor.map (obj_kD_iso_t b' (v.unop ≫ s)).hom ≫
              (ιT.app ⟨b'⟩).toFunctor.map ((rT.app ⟨b'⟩).toFunctor.map hnat1.hom.snd) ≫
              (ιT.app ⟨b'⟩).toFunctor.map ((rT.naturality vLoc).hom.toNatTrans.app x1.snd) :=
            (congrArg (_ ≫ ·) ((ιT.app ⟨b'⟩).toFunctor.map_comp _ _).symm).trans
              (((ιT.app ⟨b'⟩).toFunctor.map_comp _ _).symm.trans
                ((congrArg (ιT.app ⟨b'⟩).toFunctor.map hiso_t_nat).trans
                  (((ιT.app ⟨b'⟩).toFunctor.map_comp _ _).trans
                    (congrArg (_ ≫ ·) ((ιT.app ⟨b'⟩).toFunctor.map_comp _ _)))))
          have hre_kD : ∀ {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Y'.toSchPseudofunctor.obj ⟨b'⟩}
              (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (f₃ : c₃ ⟶ c₄) (f₄ : c₄ ⟶ c₅)
              (f₅ : c₅ ⟶ c₆) (f₆ : c₆ ⟶ c₇)
              {d₁ d₂ d₃ d₄ d₅ a₁ a₂ a₃ a₄ a₅ : Y'.toSchPseudofunctor.obj ⟨b'⟩}
              (g₁ : c₁ ⟶ d₁) (g₂ : d₁ ⟶ d₂) (g₃ : d₂ ⟶ d₃) (g₄ : d₃ ⟶ d₄)
              (g₅ : d₄ ⟶ d₅) (g₆ : d₅ ⟶ c₇)
              (p₁ : d₁ ⟶ a₁) (p₂ : a₁ ⟶ c₄)
              (b₁ : a₁ ⟶ a₂) (b₂ : a₂ ⟶ a₃) (b₃ : a₃ ⟶ c₅)
              (r₁ : d₂ ⟶ a₂) (u₁ : a₃ ⟶ a₄) (u₂ : a₄ ⟶ c₆)
              (e₁ : d₃ ⟶ a₅) (e₂ : a₅ ⟶ a₄) (q₁ : a₅ ⟶ d₅),
              f₁ ≫ f₂ ≫ f₃ = g₁ ≫ p₁ ≫ p₂ →
              p₂ ≫ f₄ = b₁ ≫ b₂ ≫ b₃ →
              p₁ ≫ b₁ = g₂ ≫ r₁ →
              u₁ ≫ u₂ = b₃ ≫ f₅ →
              r₁ ≫ b₂ ≫ u₁ = g₃ ≫ e₁ ≫ e₂ →
              e₂ ≫ u₂ ≫ f₆ = q₁ ≫ g₆ →
              e₁ ≫ q₁ = g₄ ≫ g₅ →
              f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ = ((g₁ ≫ g₂ ≫ g₃ ≫ g₄) ≫ g₅) ≫ g₆ := by
            intro c₁ c₂ c₃ c₄ c₅ c₆ c₇ f₁ f₂ f₃ f₄ f₅ f₆
              d₁ d₂ d₃ d₄ d₅ a₁ a₂ a₃ a₄ a₅
              g₁ g₂ g₃ g₄ g₅ g₆ p₁ p₂ b₁ b₂ b₃ r₁ u₁ u₂ e₁ e₂ q₁
              h1 h2 h3 h4 h5 h6 h7
            calc f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆
                = (f₁ ≫ f₂ ≫ f₃) ≫ f₄ ≫ f₅ ≫ f₆ := by simp only [Category.assoc]
              _ = (g₁ ≫ p₁ ≫ p₂) ≫ f₄ ≫ f₅ ≫ f₆ := congrArg (· ≫ _) h1
              _ = g₁ ≫ p₁ ≫ (p₂ ≫ f₄) ≫ f₅ ≫ f₆ := by simp only [Category.assoc]
              _ = g₁ ≫ p₁ ≫ (b₁ ≫ b₂ ≫ b₃) ≫ f₅ ≫ f₆ := congrArg (fun t => g₁ ≫ p₁ ≫ t ≫ f₅ ≫ f₆) h2
              _ = g₁ ≫ (p₁ ≫ b₁) ≫ b₂ ≫ (b₃ ≫ f₅) ≫ f₆ := by simp only [Category.assoc]
              _ = g₁ ≫ (g₂ ≫ r₁) ≫ b₂ ≫ (u₁ ≫ u₂) ≫ f₆ :=
                    congrArg₂ (fun t s => g₁ ≫ t ≫ b₂ ≫ s ≫ f₆) h3 h4.symm
              _ = g₁ ≫ g₂ ≫ (r₁ ≫ b₂ ≫ u₁) ≫ u₂ ≫ f₆ := by simp only [Category.assoc]
              _ = g₁ ≫ g₂ ≫ (g₃ ≫ e₁ ≫ e₂) ≫ u₂ ≫ f₆ := congrArg (fun t => g₁ ≫ g₂ ≫ t ≫ u₂ ≫ f₆) h5
              _ = g₁ ≫ g₂ ≫ g₃ ≫ e₁ ≫ (e₂ ≫ u₂ ≫ f₆) := by simp only [Category.assoc]
              _ = g₁ ≫ g₂ ≫ g₃ ≫ e₁ ≫ (q₁ ≫ g₆) := congrArg (fun t => g₁ ≫ g₂ ≫ g₃ ≫ e₁ ≫ t) h6
              _ = g₁ ≫ g₂ ≫ g₃ ≫ (e₁ ≫ q₁) ≫ g₆ := by simp only [Category.assoc]
              _ = g₁ ≫ g₂ ≫ g₃ ≫ (g₄ ≫ g₅) ≫ g₆ := congrArg (fun t => g₁ ≫ g₂ ≫ g₃ ≫ t ≫ g₆) h7
              _ = ((g₁ ≫ g₂ ≫ g₃ ≫ g₄) ≫ g₅) ≫ g₆ := by simp only [Category.assoc]
          refine ((congrArg ((rA.app ⟨b'⟩).toFunctor.map (eqToHom hfst_eq) ≫ ·)
            (congrArg ((rA.naturality vLoc).hom.toNatTrans.app (obj_kD b s).fst ≫ ·) hYmap)).trans
            (hre_kD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hfront (herT_nat_inv v x2.snd) (herT_inv_nat hnat2.hom.snd) hnat_ιT hι_mid
              (herT_nat v x1.snd).symm (herT_hom_nat hnat1.hom.snd))).trans ?_
          exact congrArg (· ≫ (rAκ.naturality vLoc).hom.toNatTrans.app x1.snd)
            (congrArg (· ≫ (rAκ.app ⟨b'⟩).toFunctor.map hsnd.hom)
              (obj_kD_iso_hom b' (v.unop ≫ s)).symm) }

private theorem etale_self_pullback_of_spaceReps
    {T_st Y' : StackInGroupoids.{u}}
    {UT Sκ A D : Scheme.{u}}
    (fromSpec : Sκ ⟶ A)
    (uT : StackInGroupoids.Hom (schemeStack UT) T_st)
    (rT : StackInGroupoids.Hom (schemeStack Sκ) T_st)
    (ιT : StackInGroupoids.Hom T_st Y')
    (hιT_ff : ∀ b : Scheme.{u}ᵒᵖ, (ιT.app ⟨b⟩).toFunctor.FullyFaithful)
    (rA : StackInGroupoids.Hom (schemeStack A) Y')
    (erT : @Iso ((schemeStack Sκ).toSchPseudofunctor ⟶ Y'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (rT.vcomp ιT) ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (RF : SpaceRep uT rT) (πF : EtalePresentation RF.space)
    (R_D : SpaceRep rA ((HodgeAtoms.schemeStackMap fromSpec).vcomp rA))
    (eD : yoneda.obj D ≅ R_D.space)
    (hpr1_et : AlgebraicGeometry.Etale
      (Limits.pullback.fst (yoneda.preimage (eD.hom ≫ R_D.toSource)) fromSpec ≫
        yoneda.preimage (eD.hom ≫ R_D.toBase))) :
    AlgebraicGeometry.Etale
      (Limits.pullback.fst (yoneda.preimage (πF.a ≫ RF.toSource))
        (yoneda.preimage (πF.a ≫ RF.toSource))) := by
  let rAκ : StackInGroupoids.Hom (schemeStack Sκ) Y' :=
    (HodgeAtoms.schemeStackMap fromSpec).vcomp rA
  let F : Scheme.{u} := πF.U
  let g1 : F ⟶ Sκ := yoneda.preimage (πF.a ≫ RF.toBase)
  let g2 : F ⟶ UT := yoneda.preimage (πF.a ≫ RF.toSource)
  let gD : D ⟶ Sκ := yoneda.preimage (eD.hom ≫ R_D.toBase)
  let pA : D ⟶ A := yoneda.preimage (eD.hom ≫ R_D.toSource)
  let D_a : Scheme.{u} := Limits.pullback pA fromSpec
  let fst_Da : D_a ⟶ D := Limits.pullback.fst pA fromSpec
  let snd_Da : D_a ⟶ Sκ := Limits.pullback.snd pA fromSpec
  let pr1 : D_a ⟶ Sκ := fst_Da ≫ gD
  let p1 : Limits.pullback g2 g2 ⟶ F := Limits.pullback.fst g2 g2
  let p2 : Limits.pullback g2 g2 ⟶ F := Limits.pullback.snd g2 g2
  let FD : Scheme.{u} := Limits.pullback g1 pr1
  let f1 : FD ⟶ F := Limits.pullback.fst g1 pr1
  let d1 : FD ⟶ D_a := Limits.pullback.snd g1 pr1
  have hFD_et : AlgebraicGeometry.Etale f1 := by
    have : AlgebraicGeometry.Etale pr1 := hpr1_et; infer_instance
  obtain ⟨eT, heT_eq⟩ :
      ∃ eT : ∀ b : Scheme.{u}ᵒᵖ,
          (rT.app ⟨b⟩).toFunctor ⋙ (ιT.app ⟨b⟩).toFunctor ≅ (rAκ.app ⟨b⟩).toFunctor,
        ∀ b, eT b = Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp erT ⟨b⟩) :=
    ⟨fun b => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp erT ⟨b⟩), fun _ => rfl⟩
  have he_hi : ∀ (b : Scheme.{u}ᵒᵖ) (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (eT b).hom.app q ≫ (eT b).inv.app q =
        𝟙 ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q)) :=
    fun b q => congrArg (fun η => η.app q) (eT b).hom_inv_id
  have he_ih : ∀ (b : Scheme.{u}ᵒᵖ) (q : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩),
      (eT b).inv.app q ≫ (eT b).hom.app q = 𝟙 ((rAκ.app ⟨b⟩).toFunctor.obj q) :=
    fun b q => congrArg (fun η => η.app q) (eT b).inv_hom_id
  have hdisc_hom_eq : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro S b x y f g; rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl
  have hdisc_eq : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}, (x ⟶ y) → x = y :=
    fun f => ULift.ext (Discrete.ext (Discrete.eq_of_hom f))
  have hdisc_eqToHom : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (f : x ⟶ y) (h : x = y),
      f = eqToHom h := fun f h => hdisc_hom_eq f (eqToHom h)
  have hmap_eqToHom_rA : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
      (rA.app ⟨b⟩).toFunctor.map (eqToHom h) =
        eqToHom (congrArg (rA.app ⟨b⟩).toFunctor.obj h) := by
    intro b x y h; subst h; simp
  have hmap_eqToHom_rAκ : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
      (rAκ.app ⟨b⟩).toFunctor.map (eqToHom h) =
        eqToHom (congrArg (rAκ.app ⟨b⟩).toFunctor.obj h) := by
    intro b x y h; subst h; simp
  let obj_m_qF (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).symm ((s ≫ f1) ≫ g1)
  let obj_m_qD (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).symm ((s ≫ d1) ≫ snd_Da)
  have obj_m_hL (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s) =
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).fst := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).injective
    have hl : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b
        (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj (obj_m_qD b s)) =
        ((s ≫ d1) ≫ snd_Da) ≫ fromSpec := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply _
    rw [hl]
    have h1 : ((s ≫ d1) ≫ snd_Da) ≫ fromSpec = ((s ≫ d1) ≫ fst_Da) ≫ pA := by
      dsimp only [snd_Da, fst_Da]
      rw [Category.assoc, Category.assoc]
      exact congrArg ((s ≫ d1) ≫ ·) (Limits.pullback.condition (f := pA) (g := fromSpec)).symm
    rw [h1]
    exact ((R_D.toSource_app b (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).symm.trans (by
      have h := congrArg (fun η => η.app b ((s ≫ d1) ≫ fst_Da))
        (yoneda.map_preimage (eD.hom ≫ R_D.toSource))
      exact h.symm)).symm
  have obj_m_hR (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).snd = obj_m_qF b s := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
    rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).apply_symm_apply]
    have hbD : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).snd =
        ((s ≫ d1) ≫ fst_Da) ≫ gD :=
      (R_D.toBase_app b (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).symm.trans (by
        have h := congrArg (fun η => η.app b ((s ≫ d1) ≫ fst_Da))
          (yoneda.map_preimage (eD.hom ≫ R_D.toBase))
        exact h.symm)
    refine hbD.trans ?_
    rw [Category.assoc, Category.assoc]
    exact congrArg (s ≫ ·) (Limits.pullback.condition (f := g1) (g := pr1)).symm
  let obj_m_iso_eq (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (rAκ.app ⟨b⟩).toFunctor.obj (obj_m_qD b s) ≅
        (rAκ.app ⟨b⟩).toFunctor.obj (obj_m_qF b s) :=
    (rA.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_hL b s)) ≪≫
      (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).iso ≪≫
      (rAκ.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_hR b s))
  have obj_m_iso_eq_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (obj_m_iso_eq b s).hom =
        (rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b s)) ≫
        (R_D.objOf (eD.hom.app b ((s ≫ d1) ≫ fst_Da))).iso.hom ≫
        (rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b s)) := rfl
  let obj_m_iso_rT (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (rT.app ⟨b⟩).toFunctor.obj (obj_m_qF b s) ≅
        (rT.app ⟨b⟩).toFunctor.obj (obj_m_qD b s) :=
    (hιT_ff b).preimageIso
      ((eT b).app (obj_m_qF b s) ≪≫ (obj_m_iso_eq b s).symm ≪≫
        ((eT b).app (obj_m_qD b s)).symm)
  have obj_m_iso_rT_map (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (ιT.app ⟨b⟩).toFunctor.map (obj_m_iso_rT b s).hom =
        (eT b).hom.app (obj_m_qF b s) ≫
        (obj_m_iso_eq b s).inv ≫
        (eT b).inv.app (obj_m_qD b s) :=
    (hιT_ff b).map_preimage _
  have obj_m_qF_eq (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (RF.objOf (πF.a.app b (s ≫ f1))).snd = obj_m_qF b s := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
    exact (RF.toBase_app b _).symm.trans (by
      have h := congrArg (fun η => η.app b (s ≫ f1))
        (yoneda.map_preimage (πF.a ≫ RF.toBase))
      exact h.symm)
  let obj_m (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      CategoryTheory.Limits.CategoricalPullback (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor :=
    { fst := (RF.objOf (πF.a.app b (s ≫ f1))).fst
      snd := obj_m_qD b s
      iso := (RF.objOf (πF.a.app b (s ≫ f1))).iso ≪≫
        (rT.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_m_qF_eq b s)) ≪≫
        obj_m_iso_rT b s }
  have obj_m_iso_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      (obj_m b s).iso.hom =
        (RF.objOf (πF.a.app b (s ≫ f1))).iso.hom ≫
        (rT.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_qF_eq b s)) ≫
        (obj_m_iso_rT b s).hom := rfl
  let m : yoneda.obj FD ⟶ RF.space :=
    buildFDToRF fromSpec uT rT ιT hιT_ff rA erT RF πF R_D eD eT heT_eq
  have hm_app (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ FD) :
      m.app b s = RF.pointOf (obj_m b s) := rfl
  let P_m : Scheme.{u} := πF.isEtaleAtlas.relativelyRepresentable.pullback m
  let q_m : P_m ⟶ FD := πF.isEtaleAtlas.relativelyRepresentable.snd m
  let f_m : P_m ⟶ F := πF.isEtaleAtlas.relativelyRepresentable.fst' m
  have hqm_et : AlgebraicGeometry.Etale q_m := πF.isEtaleAtlas.etale_snd m
  have hf_eq : f_m ≫ g2 = (q_m ≫ f1) ≫ g2 := by
    have hw := πF.isEtaleAtlas.relativelyRepresentable.w m
    have hw' : yoneda.map f_m ≫ πF.a = yoneda.map q_m ≫ m := by
      rw [πF.isEtaleAtlas.relativelyRepresentable.map_fst']; exact hw
    have hs := congrArg (· ≫ RF.toSource) hw'
    simp only [Category.assoc] at hs
    exact yoneda.map_injective (by
      have hg2 : yoneda.map g2 = πF.a ≫ RF.toSource := yoneda.map_preimage _
      rw [yoneda.map_comp, hg2, hs]
      apply NatTrans.ext; funext b; ext s
      change RF.toSource.app b (m.app b (s ≫ q_m)) = ((s ≫ q_m) ≫ f1) ≫ g2
      rw [hm_app]
      refine (RF.toSource_pointOf _).trans ?_
      exact (RF.toSource_app b (πF.a.app b ((s ≫ q_m) ≫ f1))).symm.trans (by
        have h := congrArg (fun η => η.app b ((s ≫ q_m) ≫ f1))
          (yoneda.map_preimage (πF.a ≫ RF.toSource))
        exact h.symm))
  let toFF : P_m ⟶ Limits.pullback g2 g2 :=
    Limits.pullback.lift (q_m ≫ f1) f_m hf_eq.symm
  have htoFF_iso : IsIso toFF := by
    have obj_kD_h12 (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (RF.objOf (πF.a.app b (s ≫ p2))).fst = (RF.objOf (πF.a.app b (s ≫ p1))).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b).injective
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
          (RF.objOf (πF.a.app b (s ≫ p1))).fst = (s ≫ p1) ≫ g2 :=
        (RF.toSource_app b (πF.a.app b (s ≫ p1))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p1))
            (yoneda.map_preimage (πF.a ≫ RF.toSource))
          exact h.symm)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
          (RF.objOf (πF.a.app b (s ≫ p2))).fst = (s ≫ p2) ≫ g2 :=
        (RF.toSource_app b (πF.a.app b (s ≫ p2))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p2))
            (yoneda.map_preimage (πF.a ≫ RF.toSource))
          exact h.symm)
      rw [h2, h1, Category.assoc, Category.assoc]
      exact congrArg (s ≫ ·) Limits.pullback.condition.symm
    let obj_kD_iso_t (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (rT.app ⟨b⟩).toFunctor.obj (RF.objOf (πF.a.app b (s ≫ p2))).snd ≅
          (rT.app ⟨b⟩).toFunctor.obj (RF.objOf (πF.a.app b (s ≫ p1))).snd :=
      (RF.objOf (πF.a.app b (s ≫ p2))).iso.symm ≪≫
        (uT.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_kD_h12 b s)) ≪≫
        (RF.objOf (πF.a.app b (s ≫ p1))).iso
    have obj_kD_iso_t_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (obj_kD_iso_t b s).hom =
          (RF.objOf (πF.a.app b (s ≫ p2))).iso.inv ≫
          (uT.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_h12 b s)) ≫
          (RF.objOf (πF.a.app b (s ≫ p1))).iso.hom := rfl
    have obj_kD_hA2 (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).symm
          (((s ≫ p2) ≫ g1) ≫ fromSpec) =
        ((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj
          (RF.objOf (πF.a.app b (s ≫ p2))).snd := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).injective
      rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply]
      have hb2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
          (RF.objOf (πF.a.app b (s ≫ p2))).snd = (s ≫ p2) ≫ g1 :=
        (RF.toBase_app b (πF.a.app b (s ≫ p2))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p2))
            (yoneda.map_preimage (πF.a ≫ RF.toBase))
          exact h.symm)
      have hr : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b
          (((HodgeAtoms.schemeStackMap fromSpec).app ⟨b⟩).toFunctor.obj
            (RF.objOf (πF.a.app b (s ≫ p2))).snd) =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
            (RF.objOf (πF.a.app b (s ≫ p2))).snd) ≫ fromSpec := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply _
      rw [hr, hb2]
    let obj_kD (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        CategoryTheory.Limits.CategoricalPullback
          (rA.app ⟨b⟩).toFunctor (rAκ.app ⟨b⟩).toFunctor :=
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).symm
          (((s ≫ p2) ≫ g1) ≫ fromSpec)
        snd := (RF.objOf (πF.a.app b (s ≫ p1))).snd
        iso := (rA.app ⟨b⟩).toFunctor.mapIso (eqToIso (obj_kD_hA2 b s)) ≪≫
          ((eT b).app (RF.objOf (πF.a.app b (s ≫ p2))).snd).symm ≪≫
          (ιT.app ⟨b⟩).toFunctor.mapIso (obj_kD_iso_t b s) ≪≫
          (eT b).app (RF.objOf (πF.a.app b (s ≫ p1))).snd }
    have obj_kD_iso_hom (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        (obj_kD b s).iso.hom =
          (rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_kD_hA2 b s)) ≫
          (eT b).inv.app (RF.objOf (πF.a.app b (s ≫ p2))).snd ≫
          (ιT.app ⟨b⟩).toFunctor.map (obj_kD_iso_t b s).hom ≫
          (eT b).hom.app (RF.objOf (πF.a.app b (s ≫ p1))).snd := rfl
    let kD_nt : yoneda.obj (Limits.pullback g2 g2) ⟶ R_D.space :=
      buildFFToRD fromSpec uT rT ιT rA erT RF πF R_D eT heT_eq
    have hkD_app (b : Scheme.{u}ᵒᵖ) (s : unop b ⟶ Limits.pullback g2 g2) :
        kD_nt.app b s = R_D.pointOf (obj_kD b s) := rfl
    let kD : Limits.pullback g2 g2 ⟶ D := yoneda.preimage (kD_nt ≫ eD.inv)
    let k : Limits.pullback g2 g2 ⟶ D_a :=
      Limits.pullback.lift kD (p2 ≫ g1) (by
        apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_preimage (kD_nt ≫ eD.inv)]
        rw [show yoneda.map pA = eD.hom ≫ R_D.toSource from yoneda.map_preimage _]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        apply NatTrans.ext; funext b; ext s
        change R_D.toSource.app b (kD_nt.app b s) = (s ≫ p2 ≫ g1) ≫ fromSpec
        rw [hkD_app]
        refine (R_D.toSource_pointOf _).trans ?_
        exact ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply _).trans
          (by simp only [Category.assoc]))
    let hMap : Limits.pullback g2 g2 ⟶ FD :=
      Limits.pullback.lift p1 k (by
        apply yoneda.map_injective
        have hkg : k ≫ pr1 = kD ≫ gD := by
          dsimp only [pr1]; rw [← Category.assoc, Limits.pullback.lift_fst]
        rw [hkg, yoneda.map_comp kD gD, yoneda.map_preimage (kD_nt ≫ eD.inv)]
        rw [show yoneda.map gD = eD.hom ≫ R_D.toBase from yoneda.map_preimage _]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        apply NatTrans.ext; funext b; ext s
        change s ≫ p1 ≫ g1 = R_D.toBase.app b (kD_nt.app b s)
        rw [hkD_app]
        refine Eq.symm ((R_D.toBase_pointOf _).trans ?_)
        exact (RF.toBase_app b (πF.a.app b (s ≫ p1))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p1))
            (yoneda.map_preimage (πF.a ≫ RF.toBase))
          exact h.symm))
    have hlift_eq : yoneda.map p2 ≫ πF.a = yoneda.map hMap ≫ m := by
      apply NatTrans.ext; funext b; ext s
      change πF.a.app b (s ≫ p2) = m.app b (s ≫ hMap)
      rw [← RF.pointOf_objOf (πF.a.app b (s ≫ p2)), hm_app]
      have hfst_eq : (RF.objOf (πF.a.app b (s ≫ p2))).fst =
          (RF.objOf (πF.a.app b ((s ≫ hMap) ≫ f1))).fst := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b).injective
        have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
            (RF.objOf (πF.a.app b (s ≫ p2))).fst = (s ≫ p2) ≫ g2 :=
          (RF.toSource_app b (πF.a.app b (s ≫ p2))).symm.trans (by
            have h := congrArg (fun η => η.app b (s ≫ p2))
              (yoneda.map_preimage (πF.a ≫ RF.toSource))
            exact h.symm)
        have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b
            (RF.objOf (πF.a.app b ((s ≫ hMap) ≫ f1))).fst = ((s ≫ hMap) ≫ f1) ≫ g2 :=
          (RF.toSource_app b (πF.a.app b ((s ≫ hMap) ≫ f1))).symm.trans (by
            have h := congrArg (fun η => η.app b ((s ≫ hMap) ≫ f1))
              (yoneda.map_preimage (πF.a ≫ RF.toSource))
            exact h.symm)
        rw [h1, h2]
        dsimp only [hMap, f1]
        have hfstL : (s ≫ hMap) ≫ Limits.pullback.fst g1 pr1 = s ≫ p1 := by
          rw [Category.assoc, Limits.pullback.lift_fst]
        rw [hfstL, Category.assoc, Category.assoc]
        exact congrArg (s ≫ ·) (Limits.pullback.condition (f := g2) (g := g2)).symm
      have hsnd_eq : (RF.objOf (πF.a.app b (s ≫ p2))).snd = obj_m_qD b (s ≫ hMap) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
        rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).apply_symm_apply]
        have h1 := (RF.toBase_app b (πF.a.app b (s ≫ p2))).symm.trans (by
          have h := congrArg (fun η => η.app b (s ≫ p2))
            (yoneda.map_preimage (πF.a ≫ RF.toBase))
          exact h.symm)
        rw [h1]
        dsimp only [hMap, d1, k, snd_Da]
        have hsndL : (s ≫ hMap) ≫ Limits.pullback.snd g1 pr1 = s ≫ k := by
          dsimp only [hMap]
          rw [Category.assoc, Limits.pullback.lift_snd]
        have hkL : (s ≫ k) ≫ Limits.pullback.snd pA fromSpec = s ≫ p2 ≫ g1 := by
          dsimp only [k]
          rw [Category.assoc, Limits.pullback.lift_snd]
        dsimp only [hMap] at hsndL
        dsimp only [k] at hkL
        rw [hsndL, hkL]
        exact (Category.assoc s p2 g1).symm
      have hD_pt : eD.hom.app b (((s ≫ hMap) ≫ d1) ≫ fst_Da) = R_D.pointOf (obj_kD b s) := by
        have hkD_eq : ((s ≫ hMap) ≫ d1) ≫ fst_Da = s ≫ kD := by
          have h1 : (s ≫ hMap) ≫ d1 = s ≫ k := by
            dsimp only [hMap, d1]
            rw [Category.assoc, Limits.pullback.lift_snd]
          have h2 : (s ≫ k) ≫ fst_Da = s ≫ kD := by
            dsimp only [k, fst_Da]
            rw [Category.assoc, Limits.pullback.lift_fst]
          exact (congrArg (· ≫ fst_Da) h1).trans h2
        rw [hkD_eq]
        have hcomp : yoneda.map kD ≫ eD.hom = kD_nt := by
          rw [show yoneda.map kD = kD_nt ≫ eD.inv from yoneda.map_preimage _]
          simp
        exact congrArg (fun η => η.app b s) hcomp
      have hw_lift : (uT.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫
          (obj_m b (s ≫ hMap)).iso.hom =
          (RF.objOf (πF.a.app b (s ≫ p2))).iso.hom ≫
          (rT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) := by
        obtain ⟨eD_iso⟩ := (R_D.pointOf_eq_iff).mp ((R_D.pointOf_objOf _).trans hD_pt)
        have hDw : (R_D.objOf (eD.hom.app b (((s ≫ hMap) ≫ d1) ≫ fst_Da))).iso.hom =
            (rA.app ⟨b⟩).toFunctor.map eD_iso.hom.fst ≫ (obj_kD b s).iso.hom ≫
            (rAκ.app ⟨b⟩).toFunctor.map eD_iso.inv.snd := by
          have h := eD_iso.hom.w
          have hi := congrArg (· ≫ (rAκ.app ⟨b⟩).toFunctor.map eD_iso.inv.snd) h
          have hs_cancel : (rAκ.app ⟨b⟩).toFunctor.map eD_iso.hom.snd ≫
              (rAκ.app ⟨b⟩).toFunctor.map eD_iso.inv.snd = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp,
              show eD_iso.hom.snd ≫ eD_iso.inv.snd = 𝟙 _ from
                congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd eD_iso.hom_inv_id,
              CategoryTheory.Functor.map_id]
          rw [Category.assoc (R_D.objOf _).iso.hom, hs_cancel, Category.comp_id] at hi
          exact hi.symm.trans (Category.assoc _ _ _)
        have hxyF : (obj_kD b s).fst =
            (R_D.objOf (eD.hom.app b (((s ≫ hMap) ≫ d1) ≫ fst_Da))).fst :=
          hdisc_eq eD_iso.inv.fst
        have hxyS : (R_D.objOf (eD.hom.app b (((s ≫ hMap) ≫ d1) ≫ fst_Da))).snd =
            (obj_kD b s).snd :=
          hdisc_eq eD_iso.hom.snd
        have heF_hom : eD_iso.hom.fst = eqToHom hxyF.symm := hdisc_eqToHom _ _
        have heS_inv : eD_iso.inv.snd = eqToHom hxyS.symm := hdisc_eqToHom _ _
        apply (hιT_ff b).map_injective
        have hbridge :
            ∀ {f₁ f₂ : (schemeStack UT).toSchPseudofunctor.obj ⟨b⟩}
              {q₁ q₂ q₁' q₂' : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩}
              (hf : f₂ = f₁) (hq1 : q₁ = q₁') (hq2 : q₂ = q₂')
              (α₁ : (uT.app ⟨b⟩).toFunctor.obj f₁ ≅ (rT.app ⟨b⟩).toFunctor.obj q₁)
              (α₂ : (uT.app ⟨b⟩).toFunctor.obj f₂ ≅ (rT.app ⟨b⟩).toFunctor.obj q₂)
              (β : (rAκ.app ⟨b⟩).toFunctor.obj q₂' ≅ (rAκ.app ⟨b⟩).toFunctor.obj q₁')
              (hβ : β.hom =
                (rAκ.app ⟨b⟩).toFunctor.map (eqToHom hq2.symm) ≫
                (eT b).inv.app q₂ ≫
                (ιT.app ⟨b⟩).toFunctor.map (α₂.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom hf) ≫ α₁.hom) ≫
                (eT b).hom.app q₁ ≫
                (rAκ.app ⟨b⟩).toFunctor.map (eqToHom hq1)),
              (ιT.app ⟨b⟩).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom hf)) ≫
                (ιT.app ⟨b⟩).toFunctor.map α₁.hom ≫
                (ιT.app ⟨b⟩).toFunctor.map ((rT.app ⟨b⟩).toFunctor.map (eqToHom hq1)) ≫
                (eT b).hom.app q₁' ≫
                β.inv ≫
                (eT b).inv.app q₂' =
              (ιT.app ⟨b⟩).toFunctor.map α₂.hom ≫
                (ιT.app ⟨b⟩).toFunctor.map ((rT.app ⟨b⟩).toFunctor.map (eqToHom hq2)) := by
          intro f₁ f₂ q₁ q₂ q₁' q₂' hf hq1 hq2 α₁ α₂ β hβ
          subst hf; subst hq1; subst hq2
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.comp_id] at hβ ⊢
          have hβ_inv : β.inv =
              (eT b).inv.app q₁ ≫
              (ιT.app ⟨b⟩).toFunctor.map (α₁.inv ≫ α₂.hom) ≫
              (eT b).hom.app q₂ := by
            rw [← cancel_epi β.hom, Iso.hom_inv_id, hβ]
            simp only [Category.assoc]
            have hmid : (ιT.app ⟨b⟩).toFunctor.map (α₂.inv ≫ α₁.hom) ≫
                (ιT.app ⟨b⟩).toFunctor.map (α₁.inv ≫ α₂.hom) =
                𝟙 ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q₂)) := by
              rw [← (ιT.app ⟨b⟩).toFunctor.map_comp]
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
                (ιT.app ⟨b⟩).toFunctor.map_id]
            rw [reassoc_of% (he_hi b q₁), reassoc_of% hmid, he_ih b q₂]
          rw [hβ_inv]
          simp only [Category.assoc]
          rw [reassoc_of% (he_hi b q₁), he_hi b q₂, Category.comp_id,
            ← (ιT.app ⟨b⟩).toFunctor.map_comp]
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [obj_m_iso_hom]
        simp only [CategoryTheory.Functor.map_comp, obj_m_iso_rT_map b]
        have hβ_eq : (obj_m_iso_eq b (s ≫ hMap)).hom =
            (rAκ.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq.symm) ≫
            (eT b).inv.app (RF.objOf (πF.a.app b (s ≫ p2))).snd ≫
            (ιT.app ⟨b⟩).toFunctor.map ((RF.objOf (πF.a.app b (s ≫ p2))).iso.inv ≫
              (uT.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫
              (RF.objOf (πF.a.app b ((s ≫ hMap) ≫ f1))).iso.hom) ≫
            (eT b).hom.app (RF.objOf (πF.a.app b ((s ≫ hMap) ≫ f1))).snd ≫
            (rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_qF_eq b (s ≫ hMap))) := by
          have hs_eq : (s ≫ hMap) ≫ f1 = s ≫ p1 := by
            dsimp only [hMap, f1]
            rw [Category.assoc, Limits.pullback.lift_fst]
          have hmid :
              ∀ {x₁ x₁' : CategoryTheory.Limits.CategoricalPullback
                    (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor}
                (hx : x₁ = x₁')
                {A₁ A₂ : Y'.toSchPseudofunctor.obj ⟨b⟩}
                (hL₁ hL₂ : A₁ = (rAκ.app ⟨b⟩).toFunctor.obj
                  (RF.objOf (πF.a.app b (s ≫ p2))).snd)
                (hR₁ : (rAκ.app ⟨b⟩).toFunctor.obj x₁.snd = A₂)
                (hR₂ : (rAκ.app ⟨b⟩).toFunctor.obj x₁'.snd = A₂)
                (hf₁ : (RF.objOf (πF.a.app b (s ≫ p2))).fst = x₁.fst)
                (hf₂ : (RF.objOf (πF.a.app b (s ≫ p2))).fst = x₁'.fst),
                eqToHom hL₁ ≫
                  ((eT b).inv.app (RF.objOf (πF.a.app b (s ≫ p2))).snd ≫
                  (ιT.app ⟨b⟩).toFunctor.map ((RF.objOf (πF.a.app b (s ≫ p2))).iso.inv ≫
                    (uT.app ⟨b⟩).toFunctor.map (eqToHom hf₁) ≫ x₁.iso.hom) ≫
                  (eT b).hom.app x₁.snd) ≫ eqToHom hR₁ =
                eqToHom hL₂ ≫
                  (eT b).inv.app (RF.objOf (πF.a.app b (s ≫ p2))).snd ≫
                  (ιT.app ⟨b⟩).toFunctor.map ((RF.objOf (πF.a.app b (s ≫ p2))).iso.inv ≫
                    (uT.app ⟨b⟩).toFunctor.map (eqToHom hf₂) ≫ x₁'.iso.hom) ≫
                  (eT b).hom.app x₁'.snd ≫ eqToHom hR₂ := by
            intro x₁ x₁' hx A₁ A₂ hL₁ hL₂ hR₁ hR₂ hf₁ hf₂
            subst hx; simp only [Category.assoc]
          rw [obj_m_iso_eq_hom, hDw, heF_hom, heS_inv, obj_kD_iso_hom, obj_kD_iso_t_hom]
          rw [hmap_eqToHom_rA (obj_m_hL b (s ≫ hMap)), hmap_eqToHom_rA hxyF.symm,
            hmap_eqToHom_rA (obj_kD_hA2 b s), hmap_eqToHom_rAκ hxyS.symm,
            hmap_eqToHom_rAκ (obj_m_hR b (s ≫ hMap)),
            hmap_eqToHom_rAκ hsnd_eq.symm, hmap_eqToHom_rAκ (obj_m_qF_eq b (s ≫ hMap))]
          dsimp only [obj_kD]
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
          exact hmid (congrArg (fun t => RF.objOf (πF.a.app b t)) hs_eq.symm)
            _ _ _ _ _ _
        exact hbridge hfst_eq (obj_m_qF_eq b (s ≫ hMap)) hsnd_eq
          (RF.objOf (πF.a.app b ((s ≫ hMap) ≫ f1))).iso
          (RF.objOf (πF.a.app b (s ≫ p2))).iso
          (obj_m_iso_eq b (s ≫ hMap)) hβ_eq
      have hw_lift_inv : (uT.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫
          (RF.objOf (πF.a.app b (s ≫ p2))).iso.hom =
          (obj_m b (s ≫ hMap)).iso.hom ≫
          (rT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq.symm) := by
        have hinv_gen : ∀ {x₁ x₂ y₁ y₂}
            {α : (uT.app ⟨b⟩).toFunctor.obj x₁ ⟶ (rT.app ⟨b⟩).toFunctor.obj y₁}
            {β : (uT.app ⟨b⟩).toFunctor.obj x₂ ⟶ (rT.app ⟨b⟩).toFunctor.obj y₂}
            (hf : x₁ = x₂) (hs : y₁ = y₂),
            (uT.app ⟨b⟩).toFunctor.map (eqToHom hf) ≫ β =
              α ≫ (rT.app ⟨b⟩).toFunctor.map (eqToHom hs) →
            (uT.app ⟨b⟩).toFunctor.map (eqToHom hf.symm) ≫ α =
              β ≫ (rT.app ⟨b⟩).toFunctor.map (eqToHom hs.symm) := by
          intro x₁ x₂ y₁ y₂ α β hf hs hw
          subst hf; subst hs
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.comp_id] at hw ⊢
          exact hw.symm
        exact hinv_gen hfst_eq hsnd_eq hw_lift
      exact (RF.pointOf_eq_iff).mpr ⟨{
        hom := { fst := eqToHom hfst_eq, snd := eqToHom hsnd_eq, w := hw_lift }
        inv := { fst := eqToHom hfst_eq.symm, snd := eqToHom hsnd_eq.symm, w := hw_lift_inv } }⟩
    let fromFF : Limits.pullback g2 g2 ⟶ P_m :=
      πF.isEtaleAtlas.relativelyRepresentable.lift (g := m) (yoneda.map p2) hMap hlift_eq
    have hfrom_f : fromFF ≫ f_m = p2 := by
      apply yoneda.map_injective
      rw [yoneda.map_comp]
      have hf : yoneda.map f_m = πF.isEtaleAtlas.relativelyRepresentable.fst m := by
        rw [← πF.isEtaleAtlas.relativelyRepresentable.map_fst' m]
      rw [hf]
      exact πF.isEtaleAtlas.relativelyRepresentable.lift_fst _ _ _
    have hfrom_q : fromFF ≫ q_m = hMap :=
      πF.isEtaleAtlas.relativelyRepresentable.lift_snd _ _ _
    refine ⟨fromFF, ?_, ?_⟩
    · refine πF.isEtaleAtlas.relativelyRepresentable.hom_ext (g := m) ?_ ?_
      · have hf : πF.isEtaleAtlas.relativelyRepresentable.fst m = yoneda.map f_m :=
          (πF.isEtaleAtlas.relativelyRepresentable.map_fst' m).symm
        rw [hf, ← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, hfrom_f,
          Limits.pullback.lift_snd, Category.id_comp]
      · have h2 : toFF ≫ hMap = q_m := by
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, Limits.pullback.lift_fst]; exact Limits.pullback.lift_fst _ _ _
          · rw [Category.assoc, Limits.pullback.lift_snd]
            change toFF ≫ k = q_m ≫ d1
            apply Limits.pullback.hom_ext
            · rw [Category.assoc, Limits.pullback.lift_fst]
              apply yoneda.map_injective
              rw [yoneda.map_comp, yoneda.map_comp,
                show yoneda.map kD = kD_nt ≫ eD.inv from yoneda.map_preimage _]
              rw [← cancel_mono eD.hom]
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              apply NatTrans.ext; funext b; ext s
              change kD_nt.app b (s ≫ toFF) =
                eD.hom.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da)
              rw [hkD_app, ← R_D.pointOf_objOf (eD.hom.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))]
              have hw_pm : πF.a.app b (s ≫ f_m) = RF.pointOf (obj_m b (s ≫ q_m)) := by
                have hw := πF.isEtaleAtlas.relativelyRepresentable.w m
                have hw' : yoneda.map f_m ≫ πF.a = yoneda.map q_m ≫ m := by
                  rw [πF.isEtaleAtlas.relativelyRepresentable.map_fst']; exact hw
                exact (congrArg (fun η => η.app b s) hw').trans (hm_app b (s ≫ q_m))
              obtain ⟨eF_iso⟩ := (RF.pointOf_eq_iff).mp ((RF.pointOf_objOf _).trans hw_pm)
              apply R_D.pointOf_eq_iff.mpr
              let xD := R_D.objOf (eD.hom.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))
              have h1_eq : (s ≫ toFF) ≫ p1 = (s ≫ q_m) ≫ f1 := by
                dsimp only [toFF, p1]
                rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc]
              have h2_eq : (s ≫ toFF) ≫ p2 = s ≫ f_m := by
                dsimp only [toFF, p2]
                rw [Category.assoc, Limits.pullback.lift_snd]
              have hfm_g1 : (s ≫ f_m) ≫ g1 = ((s ≫ q_m) ≫ d1) ≫ snd_Da := by
                have hb := congrArg (RF.toBase.app b) hw_pm
                have hL : RF.toBase.app b (πF.a.app b (s ≫ f_m)) = (s ≫ f_m) ≫ g1 := by
                  have h := congrArg (fun η => η.app b (s ≫ f_m))
                    (yoneda.map_preimage (πF.a ≫ RF.toBase))
                  exact h.symm
                have hR : RF.toBase.app b (RF.pointOf (obj_m b (s ≫ q_m))) =
                    ((s ≫ q_m) ≫ d1) ≫ snd_Da :=
                  (RF.toBase_pointOf _).trans
                    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).apply_symm_apply _)
                exact hL.symm.trans (hb.trans hR)
              have hfst_D : (obj_kD b (s ≫ toFF)).fst = xD.fst := by
                apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).injective
                rw [(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) b).apply_symm_apply,
                  h2_eq, hfm_g1]
                have h1 : (((s ≫ q_m) ≫ d1) ≫ snd_Da) ≫ fromSpec =
                    (((s ≫ q_m) ≫ d1) ≫ fst_Da) ≫ pA := by
                  dsimp only [snd_Da, fst_Da]
                  rw [Category.assoc, Category.assoc]
                  exact congrArg (((s ≫ q_m) ≫ d1) ≫ ·)
                    (Limits.pullback.condition (f := pA) (g := fromSpec)).symm
                rw [h1]
                exact ((R_D.toSource_app b (eD.hom.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))).symm.trans (by
                  have h := congrArg (fun η => η.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))
                    (yoneda.map_preimage (eD.hom ≫ R_D.toSource))
                  exact h.symm)).symm
              have hsnd_D : (obj_kD b (s ≫ toFF)).snd = xD.snd := by
                apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).injective
                have hL : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b
                    (obj_kD b (s ≫ toFF)).snd = ((s ≫ q_m) ≫ f1) ≫ g1 := by
                  rw [← h1_eq]
                  exact (RF.toBase_app b (πF.a.app b ((s ≫ toFF) ≫ p1))).symm.trans (by
                    have h := congrArg (fun η => η.app b ((s ≫ toFF) ≫ p1))
                      (yoneda.map_preimage (πF.a ≫ RF.toBase))
                    exact h.symm)
                have hR : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b xD.snd =
                    (((s ≫ q_m) ≫ d1) ≫ fst_Da) ≫ gD :=
                  (R_D.toBase_app b (eD.hom.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))).symm.trans (by
                    have h := congrArg (fun η => η.app b (((s ≫ q_m) ≫ d1) ≫ fst_Da))
                      (yoneda.map_preimage (eD.hom ≫ R_D.toBase))
                    exact h.symm)
                rw [hL, hR, Category.assoc, Category.assoc, Category.assoc]
                exact congrArg ((s ≫ q_m) ≫ ·)
                  (Limits.pullback.condition (f := g1) (g := pr1))
              refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso
                (eqToIso hfst_D) (eqToIso hsnd_D) ?_⟩
              have hF_fst : (RF.objOf (πF.a.app b (s ≫ f_m))).fst =
                  (RF.objOf (πF.a.app b ((s ≫ q_m) ≫ f1))).fst := hdisc_eq eF_iso.hom.fst
              have hF_snd : (RF.objOf (πF.a.app b (s ≫ f_m))).snd =
                  obj_m_qD b (s ≫ q_m) := hdisc_eq eF_iso.hom.snd
              have hFw := congrArg (ιT.app ⟨b⟩).toFunctor.map eF_iso.hom.w
              rw [hdisc_eqToHom eF_iso.hom.fst hF_fst,
                hdisc_eqToHom eF_iso.hom.snd hF_snd, obj_m_iso_hom] at hFw
              simp only [CategoryTheory.Functor.map_comp, obj_m_iso_rT_map b] at hFw
              have hbridge_inv :
                  ∀ {f₁ f₂ : (schemeStack UT).toSchPseudofunctor.obj ⟨b⟩}
                    {q₁ q₂ q₁' q₂' : (schemeStack Sκ).toSchPseudofunctor.obj ⟨b⟩}
                    (hf : f₂ = f₁) (hq1 : q₁ = q₁') (hq2 : q₂ = q₂')
                    (α₁ : (uT.app ⟨b⟩).toFunctor.obj f₁ ≅ (rT.app ⟨b⟩).toFunctor.obj q₁)
                    (α₂ : (uT.app ⟨b⟩).toFunctor.obj f₂ ≅ (rT.app ⟨b⟩).toFunctor.obj q₂)
                    (β : (rAκ.app ⟨b⟩).toFunctor.obj q₂' ≅ (rAκ.app ⟨b⟩).toFunctor.obj q₁'),
                    (ιT.app ⟨b⟩).toFunctor.map ((uT.app ⟨b⟩).toFunctor.map (eqToHom hf)) ≫
                      (ιT.app ⟨b⟩).toFunctor.map α₁.hom ≫
                      (ιT.app ⟨b⟩).toFunctor.map ((rT.app ⟨b⟩).toFunctor.map (eqToHom hq1)) ≫
                      (eT b).hom.app q₁' ≫
                      β.inv ≫
                      (eT b).inv.app q₂' =
                    (ιT.app ⟨b⟩).toFunctor.map α₂.hom ≫
                      (ιT.app ⟨b⟩).toFunctor.map ((rT.app ⟨b⟩).toFunctor.map (eqToHom hq2)) →
                    β.hom =
                      (rAκ.app ⟨b⟩).toFunctor.map (eqToHom hq2.symm) ≫
                      (eT b).inv.app q₂ ≫
                      (ιT.app ⟨b⟩).toFunctor.map (α₂.inv ≫ (uT.app ⟨b⟩).toFunctor.map (eqToHom hf) ≫ α₁.hom) ≫
                      (eT b).hom.app q₁ ≫
                      (rAκ.app ⟨b⟩).toFunctor.map (eqToHom hq1) := by
                intro f₁ f₂ q₁ q₂ q₁' q₂' hf hq1 hq2 α₁ α₂ β hw
                subst hf; subst hq1; subst hq2
                simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
                  Category.comp_id] at hw ⊢
                rw [← cancel_mono β.inv, Iso.hom_inv_id]
                have h1 := congrArg
                  (fun t => (eT b).inv.app q₂ ≫ (ιT.app ⟨b⟩).toFunctor.map α₂.inv ≫
                    t ≫ (eT b).hom.app q₂) hw
                have hα : (ιT.app ⟨b⟩).toFunctor.map α₂.inv ≫
                    (ιT.app ⟨b⟩).toFunctor.map α₂.hom =
                    𝟙 ((ιT.app ⟨b⟩).toFunctor.obj ((rT.app ⟨b⟩).toFunctor.obj q₂)) := by
                  rw [← (ιT.app ⟨b⟩).toFunctor.map_comp, Iso.inv_hom_id,
                    (ιT.app ⟨b⟩).toFunctor.map_id]
                have hL1 : (eT b).inv.app q₂ ≫ (ιT.app ⟨b⟩).toFunctor.map α₂.inv ≫
                    ((ιT.app ⟨b⟩).toFunctor.map α₁.hom ≫ (eT b).hom.app q₁ ≫
                      β.inv ≫ (eT b).inv.app q₂) ≫ (eT b).hom.app q₂ =
                    ((eT b).inv.app q₂ ≫ (ιT.app ⟨b⟩).toFunctor.map (α₂.inv ≫ α₁.hom) ≫
                      (eT b).hom.app q₁) ≫ β.inv := by
                  simp only [Category.assoc, he_ih b q₂, Category.comp_id,
                    (ιT.app ⟨b⟩).toFunctor.map_comp]
                have hR1 : (eT b).inv.app q₂ ≫ (ιT.app ⟨b⟩).toFunctor.map α₂.inv ≫
                    (ιT.app ⟨b⟩).toFunctor.map α₂.hom ≫ (eT b).hom.app q₂ = 𝟙 _ := by
                  rw [reassoc_of% hα, he_ih b q₂]
                exact (hL1.symm.trans (h1.trans hR1)).symm
              have hβ_eq := hbridge_inv hF_fst (obj_m_qF_eq b (s ≫ q_m)) hF_snd
                (RF.objOf (πF.a.app b ((s ≫ q_m) ≫ f1))).iso
                (RF.objOf (πF.a.app b (s ≫ f_m))).iso
                (obj_m_iso_eq b (s ≫ q_m)) hFw
              have hxD_eq : xD.iso.hom =
                  (rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b (s ≫ q_m)).symm) ≫
                  (obj_m_iso_eq b (s ≫ q_m)).hom ≫
                  (rAκ.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hR b (s ≫ q_m)).symm) := by
                rw [obj_m_iso_eq_hom]
                simp only [Category.assoc]
                rw [← Category.assoc ((rA.app ⟨b⟩).toFunctor.map (eqToHom (obj_m_hL b (s ≫ q_m)).symm)),
                  ← (rA.app ⟨b⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
                  (rA.app ⟨b⟩).toFunctor.map_id, Category.id_comp,
                  ← (rAκ.app ⟨b⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
                  (rAκ.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
              have hmid2 :
                  ∀ {x₁ x₁' x₂ x₂' : CategoryTheory.Limits.CategoricalPullback
                        (uT.app ⟨b⟩).toFunctor (rT.app ⟨b⟩).toFunctor}
                    (hx1 : x₁ = x₁') (hx2 : x₂ = x₂')
                    {A₁ B₁ B₂ A₂ : Y'.toSchPseudofunctor.obj ⟨b⟩}
                    (hL₁a : A₁ = B₁)
                    (hL₁b : B₁ = (rAκ.app ⟨b⟩).toFunctor.obj x₂'.snd)
                    (hR₁a : (rAκ.app ⟨b⟩).toFunctor.obj x₁'.snd = B₂)
                    (hR₁b : B₂ = A₂)
                    (hL₂ : A₁ = (rAκ.app ⟨b⟩).toFunctor.obj x₂.snd)
                    (hR₂ : (rAκ.app ⟨b⟩).toFunctor.obj x₁.snd = A₂)
                    (hf₁ : x₂.fst = x₁.fst) (hf₂ : x₂'.fst = x₁'.fst),
                    eqToHom hL₁a ≫
                      (eqToHom hL₁b ≫ (eT b).inv.app x₂'.snd ≫
                        (ιT.app ⟨b⟩).toFunctor.map (x₂'.iso.inv ≫
                          (uT.app ⟨b⟩).toFunctor.map (eqToHom hf₂) ≫ x₁'.iso.hom) ≫
                        (eT b).hom.app x₁'.snd ≫ eqToHom hR₁a) ≫
                      eqToHom hR₁b =
                    eqToHom hL₂ ≫
                      ((eT b).inv.app x₂.snd ≫
                        (ιT.app ⟨b⟩).toFunctor.map (x₂.iso.inv ≫
                          (uT.app ⟨b⟩).toFunctor.map (eqToHom hf₁) ≫ x₁.iso.hom) ≫
                        (eT b).hom.app x₁.snd) ≫
                      eqToHom hR₂ := by
                intro x₁ x₁' x₂ x₂' hx1 hx2 A₁ B₁ B₂ A₂ hL₁a hL₁b hR₁a hR₁b hL₂ hR₂ hf₁ hf₂
                subst hx1; subst hx2; subst hL₁a; subst hR₁b
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
              dsimp only [eqToIso.hom]
              rw [obj_kD_iso_hom, obj_kD_iso_t_hom, hxD_eq, hβ_eq]
              rw [hmap_eqToHom_rA hfst_D, hmap_eqToHom_rA (obj_m_hL b (s ≫ q_m)).symm,
                hmap_eqToHom_rAκ hF_snd.symm, hmap_eqToHom_rAκ (obj_m_qF_eq b (s ≫ q_m)),
                hmap_eqToHom_rAκ (obj_m_hR b (s ≫ q_m)).symm,
                hmap_eqToHom_rA (obj_kD_hA2 b (s ≫ toFF)), hmap_eqToHom_rAκ hsnd_D]
              dsimp only [obj_kD]
              simp only [Category.assoc, eqToHom_trans_assoc]
              exact hmid2 (congrArg (fun t => RF.objOf (πF.a.app b t)) h1_eq)
                (congrArg (fun t => RF.objOf (πF.a.app b t)) h2_eq)
                _ _ _ _ _ _ _ _
            · rw [Category.assoc, Limits.pullback.lift_snd]
              have h : toFF ≫ p2 = f_m := Limits.pullback.lift_snd _ _ _
              rw [← Category.assoc, h]
              have hw := πF.isEtaleAtlas.relativelyRepresentable.w m
              have hw' : yoneda.map f_m ≫ πF.a = yoneda.map q_m ≫ m := by
                rw [πF.isEtaleAtlas.relativelyRepresentable.map_fst']; exact hw
              have hbase := congrArg (· ≫ RF.toBase) hw'
              simp only [Category.assoc] at hbase
              apply yoneda.map_injective
              rw [yoneda.map_comp, show yoneda.map g1 = πF.a ≫ RF.toBase from yoneda.map_preimage _,
                hbase]
              apply NatTrans.ext; funext b; ext s
              change RF.toBase.app b (m.app b (s ≫ q_m)) = ((s ≫ q_m) ≫ d1) ≫ snd_Da
              rw [hm_app]
              exact (RF.toBase_pointOf _).trans
                ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) b).apply_symm_apply _)
        rw [Category.assoc, hfrom_q, h2, Category.id_comp]
    · apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp, ← Category.assoc,
          hfrom_q]
        exact Limits.pullback.lift_fst _ _ _
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, hfrom_f]
  have hcomp_eq : Limits.pullback.fst g2 g2 = (inv toFF) ≫ q_m ≫ f1 := by
    rw [IsIso.eq_inv_comp]; simp [toFF]
  rw [hcomp_eq]
  infer_instance

/-- The fibre part of `J` in the chart fibre has local length `1` at every
point: both `J` and the fibre are pullbacks over `C`, and the stalk of
the pullback at a point over `x` is the stalk of `J` base-changed along
`f.fiberι a`. The chart realises the generic length `mZ` along `Z` and
the generic length `mT` along `T` (with `qT : Z -> T` proper and dense),
so the stalk of `J` has length `mT` and `J -> A` is flat at the point
with fibre length `1` by the flat stalk length formula; the hypothesis
`hAdeg` excludes inseparable residue-field growth in the base change
to `kappa(a)`. Route: compare with the etale atlases of `hmT`/`hmZ` and
their flat map at the generic point (`chart_atlas_length_transport`)
through a common etale refinement (`etaleChartStalkLengthEq` and
`scheme_flat_stalk_length_mul`), then apply
`flatSchemeStalkLengthFibre` to `J -> A` at the point. Step of
`chart_zpart_closed_rep_fiber_ident`. -/
@[blueprint "chart_zpart_closed_rep_fiber_length_one"]
theorem cartesianChartZPartClosedRepFiberLengthOne {K : Type u} [Field K]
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
    ∀ p : ↥(Limits.pullback ιJ (f.fiberι a)),
      ((Module.length ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)
        ((Limits.pullback ιJ (f.fiberι a)).presheaf.stalk p)).toNat : ℚ) = 1 := by
  classical
  have : AlgebraicGeometry.IsClosedImmersion ιJ := hιJ
  have : IsFinite f := hf
  let P : Scheme.{u} := Limits.pullback ιJ (f.fiberι a)
  let pJ : P ⟶ J := Limits.pullback.fst ιJ (f.fiberι a)
  let pFib : P ⟶ f.fiber a := Limits.pullback.snd ιJ (f.fiberι a)
  let toSpec : P ⟶ Spec (CommRingCat.of (A.residueField a)) :=
    pFib ≫ f.fiberToSpecResidueField a
  let rPZ : StackInGroupoids.Hom (schemeStack P) Z.1.W.toStack :=
    (HodgeAtoms.schemeStackMap pJ).vcomp rJ
  -- Step 1: `P` is finite over `Spec κ(a)`, hence every point of `P` is maximal.
  have hPfin : IsFinite toSpec := by
    have : AlgebraicGeometry.IsClosedImmersion pFib := inferInstance
    have : IsFinite pFib := inferInstance
    have : IsFinite (f.fiberToSpecResidueField a) := inferInstance
    infer_instance
  -- Step 2: Pasting `P = J ×_C (f.fiber a)`, `hsqJ`, `f.fiber a = C ×_A Spec κ(a)`,
  -- and `hcart`, then cancelling the closed immersion `T ↪ Y'` via `hrTiso` and
  -- `hqTcomm`, gives a 2-Cartesian square realizing `P ≃ Z ×_T Spec κ(a)`.
  have hsqY' : IsTwoCartesian rPZ (HodgeAtoms.schemeStackMap toSpec)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) := by
    have hfib : IsTwoCartesian ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC)
        (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a))
        (StackOver.twoFibreProductSnd p g).left
        ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) :=
      isTwoCartesian_paste_left hcart
        (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback f (A.fromSpecResidueField a)))
        rfl rfl
    have hPsq : IsTwoCartesian (HodgeAtoms.schemeStackMap pJ) (HodgeAtoms.schemeStackMap pFib)
        (HodgeAtoms.schemeStackMap ιJ) (HodgeAtoms.schemeStackMap (f.fiberι a)) :=
      schemePullbackIsTwoCartesian (IsPullback.of_hasPullback ιJ (f.fiberι a))
    have hPJ : IsTwoCartesian rPZ (HodgeAtoms.schemeStackMap pFib)
        (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
        ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) :=
      isTwoCartesian_paste_left hsqJ hPsq rfl rfl
    have htot := isTwoCartesian_paste_left (isTwoCartesian_swap hfib)
      (isTwoCartesian_swap hPJ) rfl rfl
    have hbot : (HodgeAtoms.schemeStackMap pFib).vcomp
        (HodgeAtoms.schemeStackMap (f.fiberToSpecResidueField a)) =
        HodgeAtoms.schemeStackMap toSpec := by
      rw [← schemeStackMap_comp_eq]
    rw [hbot] at htot
    exact isTwoCartesian_swap htot
  have hsqT : IsTwoCartesian rPZ (HodgeAtoms.schemeStackMap toSpec) qT.left rT := by
    obtain ⟨erT⟩ := hrTiso
    obtain ⟨eqT⟩ := hqTcomm
    exact isTwoCartesian_of_postcomp_fullyFaithful
      rPZ (HodgeAtoms.schemeStackMap toSpec) qT.left rT
      (T.1.W.inclusionOver Y').left
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp
        (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)
      (fun t => by
        change Functor.FullyFaithful (ObjectProperty.ι (T.1.W.objects.prop t))
        exact Functor.FullyFaithful.ofFullyFaithful _)
      eqT erT hsqY'
  -- Step 3: Take an affine étale surjective atlas `UT ⟶ T`, pull it back to
  -- `F := UT ×_T Spec κ(a)`, take an étale surjective atlas `UZ ⟶ Z ×_T UT`,
  -- and form `Ptilde := F ×_{UT} UZ`, which is étale and surjective over `P`.
  have hTprops := closedSubstack_inherits_stack_properties Y' T.1
  have hZprops := closedSubstack_inherits_stack_properties (StackOver.twoFibreProduct p g) Z.1
  obtain ⟨UT_over, uT_over, hUT_aff, hUT_lft, huTE₀, huTS₀⟩ :=
    exists_affine_etale_atlas (T.1.W.toStackOver Y') hTprops.1 hTprops.2.2
  let UT : Scheme.{u} := UT_over.left
  obtain ⟨uT, huT_eq⟩ :
      ∃ uT : StackInGroupoids.Hom (schemeStack UT) T.1.W.toStack,
        uT = uT_over.left := ⟨uT_over.left, rfl⟩
  have huTE : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) uT := by
    rw [huT_eq]; exact huTE₀
  have huTS : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Surjective) uT := by
    rw [huT_eq]; exact huTS₀
  have : IsAffine UT := hUT_aff
  have : LocallyOfFiniteType UT_over.hom := hUT_lft
  have : AlgebraicGeometry.IsReduced UT := T.1.etaleAtlases_reduced UT uT huTE huTS
  have : IsLocallyNoetherian UT := LocallyOfFiniteType.isLocallyNoetherian UT_over.hom
  -- Step 4: Using `hAdeg` and `hrTgen`, show `Δ_{rT}` is an open immersion, so
  -- the projection `g2 : F ⟶ UT` has open diagonal, hence is formally unramified,
  -- and for any point `y : F` over `t : UT`, `O_{F, y}` is finite separable over `O_{UT, t}`.
  have hstep : ∃ (F UZ Ptilde : Scheme.{u}) (g2 : F ⟶ UT) (π : UZ ⟶ UT)
      (eP : Ptilde ⟶ P) (ιP : Ptilde ⟶ Limits.pullback g2 π),
      AlgebraicGeometry.Etale eP ∧ AlgebraicGeometry.Surjective eP ∧
      AlgebraicGeometry.Etale ιP ∧
      AlgebraicGeometry.IsReduced UZ ∧
      (∀ y : F, IsField (F.presheaf.stalk y)) ∧
      (∀ y : F, IsField (UT.presheaf.stalk (g2.base y))) ∧
      (∀ y : F,
        letI : Algebra (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y) :=
          (g2.stalkMap y).hom.toAlgebra
        Algebra.IsSeparable (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y)) := by
    -- 1. Build `F` as an étale presentation of `UT ×_T Spec κ(a)`.
    obtain ⟨RF, πF, hg1et⟩ := huTE.2.2 (Spec (CommRingCat.of (A.residueField a))) rT
    let F : Scheme.{u} := πF.U
    let g1 : F ⟶ Spec (CommRingCat.of (A.residueField a)) :=
      yoneda.preimage (πF.a ≫ RF.toBase)
    let g2 : F ⟶ UT := yoneda.preimage (πF.a ≫ RF.toSource)
    have : AlgebraicGeometry.Etale g1 := hg1et
    have hg1surj : AlgebraicGeometry.Surjective g1 := by
      obtain ⟨RF', πF', hsurj'⟩ := huTS.2.2 (Spec (CommRingCat.of (A.residueField a))) rT
      exact etalePresentation_surjective_of_spaceRep RF RF' πF πF' hsurj'
    -- 2. Build an affine étale atlas `WZ` of `Z`, then `UZ` as an étale presentation of `WZ ×_T UT`.
    obtain ⟨WZ_over, wZ_over, hWZ_aff, hWZ_lft, hwZE, hwZS⟩ :=
      exists_affine_etale_atlas (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
        hZprops.1 hZprops.2.2
    let WZ : Scheme.{u} := WZ_over.left
    let wZ : (schemeStack WZ).toSchPseudofunctor ⟶ Z.1.W.toStack.toSchPseudofunctor := wZ_over.left
    obtain ⟨RZ, πZ, hpWZet⟩ := huTE.2.2 WZ (wZ.vcomp qT.left)
    let UZ : Scheme.{u} := πZ.U
    let pWZ : UZ ⟶ WZ := yoneda.preimage (πZ.a ≫ RZ.toBase)
    let π : UZ ⟶ UT := yoneda.preimage (πZ.a ≫ RZ.toSource)
    have : AlgebraicGeometry.Etale pWZ := hpWZet
    have hpWZsurj : AlgebraicGeometry.Surjective pWZ := by
      obtain ⟨RZ', πZ', hsurj'⟩ := huTS.2.2 WZ (wZ.vcomp qT.left)
      exact etalePresentation_surjective_of_spaceRep RZ RZ' πZ πZ' hsurj'
    -- 3. `UZ` is reduced (étale over the reduced atlas `WZ` of `Z`).
    have hUZred : AlgebraicGeometry.IsReduced UZ := by
      have : AlgebraicGeometry.IsReduced WZ := Z.1.etaleAtlases_reduced WZ wZ hwZE hwZS
      exact Stacks.AlgebraicGeometry.isReduced_of_etale pWZ
    -- 4. Construct `Ptilde := (P1 ×_{WZ} UZ) ×_{RF.space} F` with `eP : Ptilde ⟶ P` étale surjective
    --    and `ιP : Ptilde ⟶ Limits.pullback g2 π` étale.
    have heP_exists : ∃ (Ptilde : Scheme.{u}) (eP : Ptilde ⟶ P) (ιP : Ptilde ⟶ Limits.pullback g2 π),
        AlgebraicGeometry.Etale eP ∧ AlgebraicGeometry.Surjective eP ∧
        AlgebraicGeometry.Etale ιP := by
      obtain ⟨RPZ, πPZ, hq1et⟩ := hwZE.2.2 P rPZ
      let P1 : Scheme.{u} := πPZ.U
      let q1 : P1 ⟶ P := yoneda.preimage (πPZ.a ≫ RPZ.toBase)
      let w1 : P1 ⟶ WZ := yoneda.preimage (πPZ.a ≫ RPZ.toSource)
      have : AlgebraicGeometry.Etale q1 := hq1et
      have : AlgebraicGeometry.Surjective q1 := by
        obtain ⟨RPZ', πPZ', hs'⟩ := hwZS.2.2 P rPZ
        exact etalePresentation_surjective_of_spaceRep RPZ RPZ' πPZ πPZ' hs'
      let P2 : Scheme.{u} := Limits.pullback w1 pWZ
      let q2 : P2 ⟶ P1 := Limits.pullback.fst w1 pWZ
      let u2 : P2 ⟶ UZ := Limits.pullback.snd w1 pWZ
      have : AlgebraicGeometry.Etale q2 := inferInstance
      have : AlgebraicGeometry.Surjective q2 := inferInstance
      obtain ⟨αT, hαT_lift⟩ := HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hsqT
      let m2 : yoneda.obj P2 ⟶ RF.space :=
        buildP2ToRF qT.left uT rT rPZ toSpec αT wZ RF RZ πZ RPZ πPZ
      let Ptilde : Scheme.{u} := πF.isEtaleAtlas.relativelyRepresentable.pullback m2
      let q3 : Ptilde ⟶ P2 := πF.isEtaleAtlas.relativelyRepresentable.snd m2
      let f3 : Ptilde ⟶ F := πF.isEtaleAtlas.relativelyRepresentable.fst' m2
      have : AlgebraicGeometry.Etale q3 := πF.isEtaleAtlas.etale_snd m2
      have : AlgebraicGeometry.Surjective q3 := πF.isEtaleAtlas.surjective_snd m2
      let eP : Ptilde ⟶ P := q3 ≫ q2 ≫ q1
      have hcond3 : f3 ≫ g2 = (q3 ≫ u2) ≫ π := by
        have hw := πF.isEtaleAtlas.relativelyRepresentable.w m2
        have hw' : yoneda.map f3 ≫ πF.a = yoneda.map q3 ≫ m2 := by
          rw [πF.isEtaleAtlas.relativelyRepresentable.map_fst']; exact hw
        have hs := congrArg (· ≫ RF.toSource) hw'
        simp only [Category.assoc] at hs
        have hL : yoneda.map f3 ≫ πF.a ≫ RF.toSource = yoneda.map (f3 ≫ g2) := by
          rw [yoneda.map_comp]; exact congrArg (yoneda.map f3 ≫ ·) (yoneda.map_preimage _).symm
        have hR : yoneda.map q3 ≫ m2 ≫ RF.toSource = yoneda.map ((q3 ≫ u2) ≫ π) := by
          apply NatTrans.ext; funext b; ext s
          dsimp only [m2, buildP2ToRF, ConcreteCategory.comp_apply, TypeCat.hom_ofHom,
            NatTrans.comp_app, yoneda_map_app, Category.assoc]
          refine (RF.toSource_pointOf _).trans ?_
          refine (RZ.toSource_app b _).symm.trans ?_
          have h := congrArg (fun η : yoneda.obj UZ ⟶ yoneda.obj UT => η.app b ((s ≫ q3) ≫ u2))
            (yoneda.map_preimage (πZ.a ≫ RZ.toSource))
          exact h.symm.trans (by
            change ((s ≫ q3) ≫ u2) ≫ π = s ≫ q3 ≫ u2 ≫ π
            simp only [Category.assoc])
        exact yoneda.map_injective (hL.symm.trans (hs.trans hR))
      let ιP : Ptilde ⟶ Limits.pullback g2 π := Limits.pullback.lift f3 (q3 ≫ u2) hcond3
      have hιPet : AlgebraicGeometry.Etale ιP :=
        etale_iotaP_of_reps qT.left uT rT rPZ toSpec αT (fun b =>
          @Functor.isEquivalence_of_iso _ _ _ _
            ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
              qT.left rT rPZ (HodgeAtoms.schemeStackMap toSpec) αT).app ⟨b⟩).toFunctor
            _
            (NatIso.ofComponents
              (fun k => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                refine (congrArg (· ≫ _)
                  (((qT.left.app ⟨b⟩).toFunctor).map_id ((rPZ.app ⟨b⟩).toFunctor.obj k))).trans ?_
                refine (Category.id_comp _).trans ?_
                refine (congrArg (fun m => m.toNatTrans.app k)
                  (Pseudofunctor.StrongTrans.isoApp_hom αT ⟨b⟩)).trans ?_
                refine (Category.comp_id _).symm.trans ?_
                exact congrArg (_ ≫ ·)
                  (((rT.app ⟨b⟩).toFunctor).map_id
                    (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj k)).symm))
              (fun {k k'} φ => by
                apply CategoryTheory.Limits.CategoricalPullback.hom_ext
                · exact (Category.comp_id _).trans (Category.id_comp _).symm
                · exact (Category.comp_id _).trans (Category.id_comp _).symm))
            (hαT_lift b)) wZ RF πF RZ πZ RPZ πPZ hcond3
      exact ⟨Ptilde, eP, ιP, inferInstance, inferInstance, hιPet⟩
    obtain ⟨Ptilde, eP, ιP, hePet, hePsurj, hιPet⟩ := heP_exists
    -- 5. Every stalk of `F` is a field (étale over `Spec κ(a)`).
    have hFfield : ∀ y : F, IsField (F.presheaf.stalk y) := by
      intro y
      obtain ⟨V, hVaff, hyV, -⟩ :=
        AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
      have : IsAffine V.toScheme := hVaff
      have : AlgebraicGeometry.Etale (V.ι ≫ g1) := inferInstance
      have : IsFinite (V.ι ≫ g1) :=
        Stacks.AlgebraicGeometry.isFinite_of_isAffine_of_etale_over_field (f := V.ι ≫ g1)
      have : AlgebraicGeometry.IsReduced V.toScheme :=
        Stacks.AlgebraicGeometry.isReduced_of_etale (V.ι ≫ g1)
      let yV : V.toScheme := ⟨y, hyV⟩
      have hfV : IsField (V.toScheme.presheaf.stalk yV) :=
        Stacks.AlgebraicGeometry.isField_stalk_of_isMax (isMax_of_isFinite_over_field (V.ι ≫ g1) yV)
      have eStalk := (asIso (V.ι.stalkMap yV)).commRingCatIsoToRingEquiv
      exact eStalk.toMulEquiv.isField hfV
    -- 6. For every `y : F`, `g2.base y` is maximal in `UT`, hence `O_{UT, g2.base y}` is a field.
    have hUTfield : ∀ y : F, IsField (UT.presheaf.stalk (g2.base y)) := by
      intro y
      have hSmoothT : IsRepresentableWith (HoldsViaSome @Smooth) uT :=
        ⟨huTE.1, huTE.2.1, fun S s => by
          obtain ⟨R, π, hE⟩ := huTE.2.2 S s
          have : AlgebraicGeometry.Etale (yoneda.preimage (π.a ≫ R.toBase)) := hE
          exact ⟨R, π, AlgebraicGeometry.Etale.instSmooth (yoneda.preimage (π.a ≫ R.toBase))⟩⟩
      let AT : SmoothAtlas T.1.W.toStack.toSchPseudofunctor :=
        { U := UT, map := uT, isSmooth := hSmoothT, isSurjective := huTS }
      have hcont : @Continuous UT (dmFiniteTypeProperStacks.points T.1.W.toStack)
          inferInstance (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
          (fun s => dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT s) :=
        smoothAtlas_pointOfScheme_continuous T.1.W.toStack AT
      have hT0 : @T0Space (dmFiniteTypeProperStacks.points T.1.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack) :=
        integralClosedSubstack_points_t0Space hY' T.1
      have hgen_y : dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT (g2.base y) =
          dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack
            (Spec (CommRingCat.of (A.residueField a))) rT (IsLocalRing.closedPoint _) := by
        simp only [dmFiniteTypeProperStacks_pointOfScheme]
        let b0 : Scheme.{u}ᵒᵖ := op F
        let x0 := πF.a.app b0 (𝟙 F)
        let c0 := RF.objOf x0
        have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj UT) b0 c0.fst = g2 :=
          (RF.toSource_app b0 x0).symm.trans
            ((congrArg (fun η : yoneda.obj F ⟶ yoneda.obj UT => η.app b0 (𝟙 F))
              (yoneda.map_preimage (πF.a ≫ RF.toSource)).symm).trans (Category.id_comp g2))
        have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj _) b0 c0.snd = g1 :=
          (RF.toBase_app b0 x0).symm.trans
            ((congrArg (fun η : yoneda.obj F ⟶ yoneda.obj _ => η.app b0 (𝟙 F))
              (yoneda.map_preimage (πF.a ≫ RF.toBase)).symm).trans (Category.id_comp g1))
        have hpt1 : StackPoints.ofScheme uT (g2.base y) =
            StackPoints.ofObj ((uT.app ⟨b0⟩).toFunctor.obj c0.fst) y := by
          have : StackPoints.ofScheme uT (g2.base y) =
              StackPoints.ofScheme ((HodgeAtoms.schemeStackMap g2).vcomp uT) y := by
            rw [HodgeAtoms.schemeStackMap_def]
            exact (StackPoints.ofScheme_precomp uT g2 y).symm
          rw [this, StackPoints.ofScheme_eq_ofObj, ← h1]
          rfl
        have hpt2 : StackPoints.ofScheme rT (g1.base y) =
            StackPoints.ofObj ((rT.app ⟨b0⟩).toFunctor.obj c0.snd) y := by
          have : StackPoints.ofScheme rT (g1.base y) =
              StackPoints.ofScheme ((HodgeAtoms.schemeStackMap g1).vcomp rT) y := by
            rw [HodgeAtoms.schemeStackMap_def]
            exact (StackPoints.ofScheme_precomp rT g1 y).symm
          rw [this, StackPoints.ofScheme_eq_ofObj, ← h2]
          rfl
        have hcl : g1.base y = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
        rw [hpt1, ← hcl, dmFiniteTypeProperStacks_pointOfScheme, hpt2]
        rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
        refine Quot.sound ⟨Spec (F.residueField y),
          ⟨F.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, 𝟙 _, ⟨?_⟩⟩
        let idIso := Cat.Hom.toNatIso
          (T.1.W.toStack.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op (Spec (F.residueField y)))))
        exact (idIso.app _).trans
          (((T.1.W.toStack.toSchPseudofunctor.map (F.fromSpecResidueField y).op.toLoc).toFunctor.mapIso
            c0.iso).trans (idIso.app _).symm)
      have hmax : IsMax (g2.base y) := by
        intro q hq
        let : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack
        have hspec : q ⤳ g2.base y := AlgebraicGeometry.Scheme.le_iff_specializes.mp hq
        have hspT : dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT q ⤳
            dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT (g2.base y) :=
          hspec.map hcont
        have hspT' : dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT (g2.base y) ⤳
            dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT q := by
          rw [hgen_y]
          exact specializes_iff_mem_closure.mpr (by rw [hrTgen]; exact Set.mem_univ _)
        have heqT : dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT q =
            dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack UT uT (g2.base y) :=
          @Inseparable.eq _ _ hT0 _ _ (inseparable_iff_specializes_and.mpr ⟨hspT, hspT'⟩)
        have hqeq : q = g2.base y :=
          etaleAtlas_eq_of_specializes_of_map_eq (T.1.W.toStackOver Y') hTprops uT huTE
            q (g2.base y) hspec (by
              rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme] at heqT
              exact heqT)
        rw [hqeq]
      exact Stacks.AlgebraicGeometry.isField_stalk_of_isMax hmax
    -- 7. Separability of `O_{F, y}` over `O_{UT, g2.base y}` from `hAdeg` and `genericPoint_aut_card_eq`.
    have hFsep : ∀ y : F,
        letI : Algebra (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y) :=
          (g2.stalkMap y).hom.toAlgebra
        Algebra.IsSeparable (UT.presheaf.stalk (g2.base y)) (F.presheaf.stalk y) := by
      let Sκ : Scheme.{u} := Spec (CommRingCat.of (A.residueField a))
      let rAκ : StackInGroupoids.Hom (schemeStack Sκ) Y'.X :=
        (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA
      let ιT : StackInGroupoids.Hom T.1.W.toStack Y'.X := (T.1.W.inclusionOver Y').left
      obtain ⟨erT⟩ := hrTiso
      -- Step 7a: Extract a finite scheme representation `D` of `A ×_{Y'} Spec κ(a)` from `hAdeg`.
      have he_pos : 0 < genericStabilizerOrder Y' T.1 :=
        genericStabilizerOrder_pos Y' T.1
      have hrep_ex : ∃ (R : SpaceRep rA rAκ) (D : Scheme.{u}) (eD : yoneda.obj D ≅ R.space),
          IsFinite (yoneda.preimage (eD.hom ≫ R.toBase)) := by
        by_contra h
        have h0 : finitePointFiberDegree rA rAκ = 0 := by
          rw [finitePointFiberDegree_eq_choice]
          exact dif_neg h
        have h0' : finitePointFiberDegree rA
            ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) = 0 := h0
        rw [h0'] at hAdeg
        exact he_pos.ne' hAdeg.symm
      let R_D : SpaceRep rA rAκ := hrep_ex.choose
      let D : Scheme.{u} := hrep_ex.choose_spec.choose
      let eD : yoneda.obj D ≅ R_D.space := hrep_ex.choose_spec.choose_spec.choose
      let gD : D ⟶ Sκ := yoneda.preimage (eD.hom ≫ R_D.toBase)
      let pA : D ⟶ A := yoneda.preimage (eD.hom ≫ R_D.toSource)
      have hfinD : IsFinite gD := hrep_ex.choose_spec.choose_spec.choose_spec
      have hfrD : gD.finrank (IsLocalRing.closedPoint (A.residueField a)) =
          genericStabilizerOrder Y' T.1 := by
        have h := finitePointFiberDegree_eq_choice rA rAκ
        rw [dif_pos hrep_ex] at h
        exact h.symm.trans hAdeg
      -- Step 7b: Form the fiber `D_a := D ×_A Spec κ(a)`, which is affine & finite over `Spec κ(a)`
      -- with `finrank κ(a) Γ(D_a, ⊤) ≤ genericStabilizerOrder Y' T.1`.
      let D_a : Scheme.{u} := Limits.pullback pA (A.fromSpecResidueField a)
      let fst_Da : D_a ⟶ D := Limits.pullback.fst pA (A.fromSpecResidueField a)
      let snd_Da : D_a ⟶ Sκ := Limits.pullback.snd pA (A.fromSpecResidueField a)
      let pr1 : D_a ⟶ Sκ := fst_Da ≫ gD
      letI : Algebra (A.residueField a) Γ(D, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ gD.appTop).hom.toAlgebra
      letI : Algebra (A.residueField a) Γ(D_a, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ pr1.appTop).hom.toAlgebra
      obtain ⟨hDa_aff, hDa_fin, hDa_le⟩ := finrank_fiber_le_of_isFinite_over_field a pA gD
      haveI : IsAffine D_a := hDa_aff
      haveI : IsFinite pr1 := hDa_fin
      have hDa_le_e : Module.finrank (A.residueField a) Γ(D_a, ⊤) ≤
          genericStabilizerOrder Y' T.1 :=
        hDa_le.trans
          ((Scheme.Hom.finrank_eq_finrank_of_field (K := A.residueField a) gD
            (RingHom.algebraMap_toAlgebra
              (((Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ gD.appTop).hom))
            (IsLocalRing.closedPoint (A.residueField a))).symm.trans_le hfrD.le)
      -- Helper for `erT` components as category isomorphisms.
      let erT_iso (b : Scheme.{u}ᵒᵖ) :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp erT ⟨b⟩)
      -- Step 7c: Base change `D_a` to `Ω := AlgebraicClosure κ(a)` and show `Γ(D_a, ⊤) ⊗ Ω ≅ Aut(w) → Ω`.
      have hpr1_et : AlgebraicGeometry.Etale pr1 := by
        let Ω : Type u := AlgebraicClosure (A.residueField a)
        let SΩ : Scheme.{u} := Spec (CommRingCat.of Ω)
        let jΩ : SΩ ⟶ Sκ :=
          Spec.map (CommRingCat.ofHom (algebraMap (A.residueField a) Ω))
        let bΩ : Scheme.{u}ᵒᵖ := op SΩ
        let rTΩ : StackInGroupoids.Hom (schemeStack SΩ) T.1.W.toStack :=
          (HodgeAtoms.schemeStackMap jΩ).vcomp rT
        let idSΩ : (schemeStack SΩ).toSchPseudofunctor.obj ⟨bΩ⟩ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj SΩ) bΩ).symm (𝟙 SΩ)
        let q_jΩ : (schemeStack Sκ).toSchPseudofunctor.obj ⟨bΩ⟩ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) bΩ).symm jΩ
        let w : T.1.W.toStack.toSchPseudofunctor.obj ⟨bΩ⟩ :=
          (rT.app ⟨bΩ⟩).toFunctor.obj q_jΩ
        let xΩ : SΩ := IsLocalRing.closedPoint Ω
        have hgen_w :
            @closure (dmFiniteTypeProperStacks.points T.1.W.toStack)
              (dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack)
              {StackPoints.ofObj w xΩ} = Set.univ := by
          have hpt : StackPoints.ofObj w xΩ =
              dmFiniteTypeProperStacks.pointOfScheme T.1.W.toStack Sκ rT
                (IsLocalRing.closedPoint (A.residueField a)) := by
            have hof : StackPoints.ofObj w xΩ = StackPoints.ofScheme rTΩ xΩ := by
              rw [StackPoints.ofScheme_eq_ofObj rTΩ xΩ]
              have hobj : (rTΩ.app ⟨op SΩ⟩).toFunctor.obj
                  (show (schemeStack SΩ).toSchPseudofunctor.obj ⟨op SΩ⟩ from
                    ⟨Discrete.mk (𝟙 SΩ)⟩) = w := by
                change (rT.app ⟨bΩ⟩).toFunctor.obj
                    (((HodgeAtoms.schemeStackMap jΩ).app ⟨bΩ⟩).toFunctor.obj
                      ⟨Discrete.mk (𝟙 SΩ)⟩) =
                  (rT.app ⟨bΩ⟩).toFunctor.obj q_jΩ
                exact congrArg ((rT.app ⟨bΩ⟩).toFunctor.obj)
                  (congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) bΩ).symm
                    (Category.id_comp jΩ))
              exact congrArg (fun o => StackPoints.ofObj o xΩ) hobj.symm
            rw [hof]
            have hcl : jΩ.base xΩ = IsLocalRing.closedPoint (A.residueField a) :=
              Subsingleton.elim _ _
            have hpre : StackPoints.ofScheme rTΩ xΩ = StackPoints.ofScheme rT (jΩ.base xΩ) := by
              dsimp only [rTΩ]
              rw [HodgeAtoms.schemeStackMap_def]
              exact StackPoints.ofScheme_precomp rT jΩ xΩ
            rw [hpre, hcl]
            exact (dmFiniteTypeProperStacks_pointOfScheme rT
              (IsLocalRing.closedPoint (A.residueField a))).symm
          rw [hpt]
          exact hrTgen
        obtain ⟨hAut_fin, hAut_card⟩ := genericPoint_aut_card_eq T.1 Ω w hgen_w
        letI : Fintype (Aut w) := Fintype.ofFinite _
        have hcard_eq : Fintype.card (Aut w) = genericStabilizerOrder Y' T.1 := by
          rw [← Nat.card_eq_fintype_card]; exact hAut_card
        let p_jΩ : (schemeStack A).toSchPseudofunctor.obj ⟨bΩ⟩ :=
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) bΩ).symm
            (jΩ ≫ A.fromSpecResidueField a)
        let rA_on : Y'.X.toSchPseudofunctor.obj ⟨bΩ⟩ := (rA.app ⟨bΩ⟩).toFunctor.obj p_jΩ
        let rAκ_on : Y'.X.toSchPseudofunctor.obj ⟨bΩ⟩ := (rAκ.app ⟨bΩ⟩).toFunctor.obj q_jΩ
        have hιT_ff : (ιT.app ⟨bΩ⟩).toFunctor.FullyFaithful := by
          change (ObjectProperty.ι (T.1.W.objects.prop ⟨bΩ⟩)).FullyFaithful
          exact Functor.FullyFaithful.ofFullyFaithful _
        let erT_app : (ιT.app ⟨bΩ⟩).toFunctor.obj w ≅ rAκ_on :=
          (erT_iso bΩ).app q_jΩ
        let objOfAut (σ : Aut w) :
            CategoryTheory.Limits.CategoricalPullback (rA.app ⟨bΩ⟩).toFunctor (rAκ.app ⟨bΩ⟩).toFunctor :=
          { fst := p_jΩ
            snd := q_jΩ
            iso := erT_app.symm ≪≫ (ιT.app ⟨bΩ⟩).toFunctor.mapIso σ.asIso ≪≫ erT_app }
        let sOfAut (σ : Aut w) : SΩ ⟶ D_a :=
          let fst_σ : SΩ ⟶ D := eD.inv.app bΩ (R_D.pointOf (objOfAut σ))
          Limits.pullback.lift fst_σ jΩ (by
            have h1 : fst_σ ≫ pA = (eD.inv ≫ yoneda.map pA).app bΩ (R_D.pointOf (objOfAut σ)) :=
              rfl
            have h2 : eD.inv ≫ yoneda.map pA = R_D.toSource := by
              rw [show yoneda.map pA = eD.hom ≫ R_D.toSource from yoneda.map_preimage _]
              simp
            rw [h1, h2]
            exact (R_D.toSource_pointOf (objOfAut σ)).trans
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) bΩ).apply_symm_apply _))
        -- Turn each `sOfAut σ` into an `Ω`-algebra hom `TensorProduct κ(a) Ω Γ(D_a, ⊤) →ₐ[Ω] Ω`.
        let evOfAut (σ : Aut w) :
            TensorProduct (A.residueField a) Ω Γ(D_a, ⊤) →ₐ[Ω] Ω :=
          let κHom : Γ(D_a, ⊤) →ₐ[A.residueField a] Ω :=
            { toRingHom := ((sOfAut σ).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom
              commutes' := fun c => by
                have hs : sOfAut σ ≫ pr1 = jΩ := by
                  have hfst_l : sOfAut σ ≫ fst_Da = eD.inv.app bΩ (R_D.pointOf (objOfAut σ)) :=
                    Limits.pullback.lift_fst _ _ _
                  change (sOfAut σ ≫ fst_Da) ≫ gD = jΩ
                  rw [hfst_l]
                  have h1 : (eD.inv.app bΩ (R_D.pointOf (objOfAut σ))) ≫ gD =
                      (eD.inv ≫ yoneda.map gD).app bΩ (R_D.pointOf (objOfAut σ)) := rfl
                  have h2 : eD.inv ≫ yoneda.map gD = R_D.toBase := by
                    rw [show yoneda.map gD = eD.hom ≫ R_D.toBase from yoneda.map_preimage _]
                    simp
                  rw [h1, h2]
                  exact (R_D.toBase_pointOf (objOfAut σ)).trans
                    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sκ) bΩ).apply_symm_apply _)
                have hcomp :
                    (Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ pr1.appTop ≫
                      (sOfAut σ).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom =
                    CommRingCat.ofHom (algebraMap (A.residueField a) Ω) := by
                  rw [← Category.assoc pr1.appTop, ← Scheme.Hom.comp_appTop, hs]
                  dsimp only [jΩ]
                  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
                    Iso.inv_hom_id, Category.comp_id]
                exact congrArg (fun m => m c) hcomp }
          Algebra.TensorProduct.lift (AlgHom.id Ω Ω) κHom (fun _ _ => Commute.all _ _)
        have hinj_ev : Function.Injective evOfAut := by
          intro σ τ hστ
          have hκ : ∀ x : Γ(D_a, ⊤),
              ((sOfAut σ).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom) x =
              ((sOfAut τ).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom) x := fun x => by
            simpa [evOfAut] using congrArg (fun f => f ((1 : Ω) ⊗ₜ[A.residueField a] x)) hστ
          have happ : (sOfAut σ).appTop = (sOfAut τ).appTop := by
            rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom]
            exact CommRingCat.hom_ext (RingHom.ext hκ)
          have hs_eq : sOfAut σ = sOfAut τ := by
            rw [← cancel_mono D_a.isoSpec.hom, ← Scheme.isoSpec_hom_naturality,
              ← Scheme.isoSpec_hom_naturality, happ]
          have hfst_eq := congrArg (· ≫ fst_Da) hs_eq
          dsimp only [sOfAut] at hfst_eq
          rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst] at hfst_eq
          have hx_eq : R_D.pointOf (objOfAut σ) = R_D.pointOf (objOfAut τ) := by
            have := congrArg (fun k => eD.hom.app bΩ k) hfst_eq
            have hcancel (x : R_D.space.obj bΩ) : eD.hom.app bΩ (eD.inv.app bΩ x) = x :=
              congrArg (fun η => η.app bΩ x) eD.inv_hom_id
            simpa only [hcancel] using this
          obtain ⟨eIso⟩ := (R_D.pointOf_eq_iff).mp hx_eq
          have hf_id : eIso.hom.fst = 𝟙 p_jΩ := by
            obtain ⟨⟨h⟩⟩ := eIso.hom.fst; rfl
          have hs_id : eIso.hom.snd = 𝟙 q_jΩ := by
            obtain ⟨⟨h⟩⟩ := eIso.hom.snd; rfl
          have hcomm := eIso.hom.w
          rw [hf_id, hs_id] at hcomm
          have hcomm' : (objOfAut τ).iso.hom = (objOfAut σ).iso.hom := by
            have h1 : (rA.app ⟨bΩ⟩).toFunctor.map (𝟙 p_jΩ) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            have h2 : (rAκ.app ⟨bΩ⟩).toFunctor.map (𝟙 q_jΩ) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            rw [h1, h2, Category.id_comp, Category.comp_id] at hcomm
            exact hcomm
          have hmap_eq : (ιT.app ⟨bΩ⟩).toFunctor.map σ.asIso.hom =
              (ιT.app ⟨bΩ⟩).toFunctor.map τ.asIso.hom := by
            have h1 := congrArg (erT_app.hom ≫ · ≫ erT_app.inv) hcomm'
            dsimp only [objOfAut] at h1
            have hcancel (f : (ιT.app ⟨bΩ⟩).toFunctor.obj w ⟶ (ιT.app ⟨bΩ⟩).toFunctor.obj w) :
                erT_app.hom ≫ (erT_app.inv ≫ f ≫ erT_app.hom) ≫ erT_app.inv = f := by
              rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
                Iso.hom_inv_id_assoc]
            change erT_app.hom ≫
                (erT_app.inv ≫ (ιT.app ⟨bΩ⟩).toFunctor.map τ.asIso.hom ≫ erT_app.hom) ≫
                erT_app.inv =
              erT_app.hom ≫
                (erT_app.inv ≫ (ιT.app ⟨bΩ⟩).toFunctor.map σ.asIso.hom ≫ erT_app.hom) ≫
                erT_app.inv at h1
            rw [hcancel, hcancel] at h1
            exact h1.symm
          exact Aut.ext (Iso.ext (hιT_ff.map_injective hmap_eq))
        have hfin_Da : Module.Finite (A.residueField a) Γ(D_a, ⊤) := by
          have hf : (pr1.app ⊤).hom.Finite :=
            ((AlgebraicGeometry.isFinite_iff pr1).mp inferInstance).2 ⊤ (isAffineOpen_top _)
          have hsurj : Function.Surjective
              (Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv.hom :=
            ((ConcreteCategory.isIso_iff_bijective
              (Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv).mp inferInstance).2
          exact RingHom.Finite.comp hf (RingHom.Finite.of_surjective _ hsurj)
        have hfin_BC : Module.Finite Ω (TensorProduct (A.residueField a) Ω Γ(D_a, ⊤)) :=
          inferInstance
        have hdim_BC : Module.finrank Ω (TensorProduct (A.residueField a) Ω Γ(D_a, ⊤)) ≤
            Fintype.card (Aut w) := by
          rw [Module.finrank_baseChange, hcard_eq]; exact hDa_le_e
        let eBC := algEquivPiOfInjectiveEval hfin_BC evOfAut hinj_ev hdim_BC
        have hEt_alg : Algebra.Etale (A.residueField a) Γ(D_a, ⊤) :=
          isEtale_of_finite_of_baseChange_equiv_pi eBC
        let φ1 : CommRingCat.of (A.residueField a) ⟶ Γ(D_a, ⊤) :=
          (Scheme.ΓSpecIso (CommRingCat.of (A.residueField a))).inv ≫ pr1.appTop
        have hpr1_eq : D_a.isoSpec.hom ≫ Spec.map φ1 = pr1 := by
          rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality pr1,
            Category.assoc]
          dsimp only [Sκ]
          rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
            Category.comp_id]
        rw [← hpr1_eq]
        have : AlgebraicGeometry.Etale (Spec.map φ1) :=
          HasRingHomProperty.Spec_iff.mpr hEt_alg
        have : IsIso D_a.isoSpec.hom := inferInstance
        infer_instance
      -- Step 7d: Show `F ×_{UT} F` maps étale over `F ×_{Spec κ(a)} D_a`, so `fst : F ×_{UT} F ⟶ F` is étale.
      have hself : AlgebraicGeometry.Etale (Limits.pullback.fst g2 g2) :=
        etale_self_pullback_of_spaceReps (A.fromSpecResidueField a) uT rT ιT
          (fun b => by
            change (ObjectProperty.ι (T.1.W.objects.prop ⟨b⟩)).FullyFaithful
            exact Functor.FullyFaithful.ofFullyFaithful _)
          rA erT RF πF R_D eD hpr1_et
      exact fun y => isSeparable_of_etale_self_pullback g1 g2 hFfield hUTfield hself y
    exact ⟨F, UZ, Ptilde, g2, π, eP, ιP, hePet, hePsurj, hιPet, hUZred, hFfield, hUTfield, hFsep⟩
  obtain ⟨F, UZ, Ptilde, g2, π, eP, ιP, hePet, hePsurj, hιPet, hUZred, hFfield, hUTfield, hFsep⟩ := hstep
  have : AlgebraicGeometry.Etale eP := hePet
  have : AlgebraicGeometry.Etale ιP := hιPet
  have : AlgebraicGeometry.IsReduced UZ := hUZred
  intro p₀
  -- Step 5: `p₀` is maximal in `P`; lift to `ptilde` in `Ptilde`.
  have hp₀max : IsMax p₀ := by
    have : IsFinite toSpec := hPfin
    exact isMax_of_isFinite_over_field toSpec p₀
  obtain ⟨ptilde, hptilde⟩ := hePsurj.surj p₀
  have hlenEq : Module.length (P.presheaf.stalk p₀) (P.presheaf.stalk p₀) =
      Module.length (Ptilde.presheaf.stalk ptilde) (Ptilde.presheaf.stalk ptilde) :=
    (etaleStalkLengthInvariant eP hePet ptilde p₀ hptilde).symm
  have hptildemax : IsMax ptilde := by
    intro q hq
    have hspec : q ⤳ ptilde := AlgebraicGeometry.Scheme.le_iff_specializes.mp hq
    have hmap : eP q ⤳ eP ptilde := hspec.map eP.continuous
    rw [hptilde] at hmap
    have hle : p₀ ≤ eP q := AlgebraicGeometry.Scheme.le_iff_specializes.mpr hmap
    have heq : eP q = p₀ :=
      ((AlgebraicGeometry.Scheme.le_iff_specializes.mp (hp₀max hle)).antisymm hmap).eq.symm
    have hqeq : q = ptilde := by
      have : LocallyQuasiFinite eP := inferInstance
      exact Stacks.AlgebraicGeometry.Scheme.Hom.eq_of_specializes eP hspec (by rw [heq, hptilde])
    rw [hqeq]
  -- Step 6: `O_{F ×_{UT} UZ, ιP ptilde}` is a localization of `O_{F, y} ⊗[O_{UT, t}] O_{UZ, z}`, which
  -- is reduced by `isReduced_tensorProduct_of_isSeparable`, and `ιP` is étale.
  have hPtildered : _root_.IsReduced (Ptilde.presheaf.stalk ptilde) := by
    let qtilde : (Limits.pullback g2 π : Scheme.{u}) := ιP.base ptilde
    let pF := Limits.pullback.fst g2 π
    let pZ := Limits.pullback.snd g2 π
    have hcond : (pF ≫ g2).base qtilde = (pZ ≫ π).base qtilde :=
      congrArg (fun k : Limits.pullback g2 π ⟶ UT => k.base qtilde) Limits.pullback.condition
    let R := UT.presheaf.stalk ((pF ≫ g2).base qtilde)
    let S₁ := F.presheaf.stalk (pF.base qtilde)
    let S₂ := UZ.presheaf.stalk (pZ.base qtilde)
    let C₀ := (Limits.pullback g2 π).presheaf.stalk qtilde
    have hRfield : IsField R := hUTfield (pF.base qtilde)
    have hS₁field : IsField S₁ := hFfield (pF.base qtilde)
    let _ : Field R := hRfield.toField
    let _ : Field S₁ := hS₁field.toField
    let _ : Algebra R S₁ := (g2.stalkMap (pF.base qtilde)).hom.toAlgebra
    let _ : Algebra R S₂ :=
      ((eqToHom (congrArg UT.presheaf.stalk hcond)) ≫ π.stalkMap (pZ.base qtilde)).hom.toAlgebra
    have hsep : Algebra.IsSeparable R S₁ := hFsep (pF.base qtilde)
    have hloc' :=
      Stacks.AlgebraicGeometry.BaseChangeStalk.pullback_stalk_isLocalization g2 π qtilde
    dsimp only at hloc'
    obtain ⟨φ, -, -, M, hloc⟩ := hloc'
    have hredT : _root_.IsReduced (TensorProduct R S₁ S₂) :=
      @Stacks.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
        R S₁ S₂ _ _ _ hsep _ _ inferInstance
    let _ : Algebra (TensorProduct R S₁ S₂) C₀ := φ.toAlgebra
    have hQred : _root_.IsReduced C₀ :=
      @IsLocalization.isReduced (TensorProduct R S₁ S₂) _ hredT M C₀ _ _ hloc
    exact (Stacks.AlgebraicGeometry.isReduced_stalk_iff_of_etale ιP ptilde).mp hQred
  -- Step 7: A reduced local ring at a maximal point is a field, hence length 1.
  have hlen1' : Module.length (Ptilde.presheaf.stalk ptilde) (Ptilde.presheaf.stalk ptilde) = 1 := by
    have : _root_.IsReduced (Ptilde.presheaf.stalk ptilde) := hPtildered
    have hfield : IsField (Ptilde.presheaf.stalk ptilde) := by
      have hdim : ringKrullDim (Ptilde.presheaf.stalk ptilde) = 0 := by
        rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
        simpa only [WithBot.coe_zero] using
          congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) (Order.coheight_eq_zero.mpr hptildemax)
      have : Ring.KrullDimLE 0 (Ptilde.presheaf.stalk ptilde) :=
        Ring.krullDimLE_iff.mpr (by rw [hdim]; exact le_rfl)
      exact Ring.KrullDimLE.isField_of_isReduced
    have : IsSimpleModule (Ptilde.presheaf.stalk ptilde) (Ptilde.presheaf.stalk ptilde) :=
      isSimpleModule_self_iff_isUnit.mpr ⟨⟨hfield.exists_pair_ne⟩, fun a ha =>
        (hfield.mul_inv_cancel ha).elim fun b hb => IsUnit.of_mul_eq_one b hb⟩
    exact Module.length_eq_one _ _
  rw [hlenEq, hlen1']
  simp

end HodgeAtoms.Stack
