module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
import HodgeAtoms.Nodes.«def».iritani.master_borel_fixed_detection
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.«def».iritani.borel_section_degree_two_pairing
import HodgeAtoms.Nodes.«def».iritani.master_section_coordinates
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import TauCeti.AlgebraicTopology.Cohomology.Manifold

import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import Mathlib.Algebra.Polynomial.Basic
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- On the classes supported on one fixed component an equivariant class of degree two acts as its
weight at that component up to a nilpotent operator. -/
@[blueprint "HodgeAtoms.masterComponentSupport_nilpotent"]
theorem masterComponentSupport_nilpotent :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ n : ℕ, ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (j : Fin 3),
      ∀ a ∈ masterComponentSupport X I g j,
        (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
          masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) 1) •
              borelLambda F[X, I] ℂ) ^ n * a = 0 := by
  haveI : IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (IsIntegral I.subscheme)
  haveI : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  have hsupp : I.support ≠ ⊤ := support_ne_top_of_codim I r hr hcodim
  haveI : Smooth (I.blowUpπ ≫ X.over.hom) := smooth_blowUpπ_comp_of_smooth' X.over.hom I
  haveI : IsIntegral (Over.mk (I.blowUpπ ≫ X.over.hom)).left := by
    obtain ⟨e, he⟩ := exists_iso_blowup_of_isBlowUp (Scheme.IdealSheafData.blowUp.isBlowUp I)
    have hint : AlgebraicGeometry.IsIntegral I.blowup := I.isIntegral_blowup hsupp
    have hU : Nonempty I.support.compl := by
      by_contra h
      refine hsupp (eq_top_iff.mpr fun x _ => ?_)
      by_contra hx
      exact h ⟨⟨x, hx⟩⟩
    obtain ⟨u⟩ := hU
    obtain ⟨x', hx'⟩ : ∃ x' : I.blowup, I.blowupToBase x' ∈ I.support.compl := by
      let v : (I.blowupToBase ⁻¹ᵁ I.support.compl).toScheme :=
        (inv (I.blowupToBase ∣_ I.support.compl)) u
      exact ⟨v.1, v.2⟩
    haveI : Nonempty I.blowUp := ⟨e.inv x'⟩
    haveI : AlgebraicGeometry.IsIntegral I.blowup := hint
    show AlgebraicGeometry.IsIntegral I.blowUp
    exact AlgebraicGeometry.isIntegral_of_isOpenImmersion e.hom
  haveI : Smooth (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    inferInstanceAs (Smooth (I.blowUpπ ≫ X.over.hom))
  haveI : PathConnectedSpace (ComplexPoint X.over) :=
    HodgeAtoms.BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral _
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := by
    have hproj : AlgebraicGeometry.IsProjective X.over.hom := inferInstance
    obtain ⟨PP⟩ := hproj.nonempty_presentation
    have := PP.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := PP.ambientDimension
      immersion := I.subschemeι ≫ PP.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        show (I.subschemeι ≫ PP.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, PP.immersion_toBase] }⟩⟩
  haveI : PathConnectedSpace (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    HodgeAtoms.BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral _
  haveI : PathConnectedSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    (blowUp_complexPoint_pathConnected_and_dense X.over I hsupp).1
  haveI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : CompactSpace (ComplexPoint (masterBlowup X.over I)) := inferInstance
  haveI : CompactSpace (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) := by
    let j : (Over.mk (I.subschemeι ≫ X.over.hom)) ⟶ X.over := Over.homMk I.subschemeι rfl
    haveI : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    apply Topology.IsClosedEmbedding.compactSpace (f := Point.continuousMap j)
    exact ComplexPoint.isClosedEmbedding_map_of_closedImmersion _
  have hcopInl : ∀ (AA DD : Over S), IsClosedImmersion ((Limits.coprod.inl : AA ⟶ AA ⨿ DD).left) := by
    intro AA DD
    let e := Limits.PreservesColimitPair.iso (Over.forget S) AA DD
    have h : (Limits.coprod.inl : AA ⟶ AA ⨿ DD).left = Limits.coprod.inl ≫ e.hom := by
      exact (Limits.inl_coprodComparison (Over.forget S) AA DD).symm
    rw [h]
    letI : IsIso e.hom := e.isIso_hom
    letI : IsClosedImmersion (Limits.coprod.inl : AA.left ⟶ AA.left ⨿ DD.left) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inl AA.left DD.left
    exact @IsClosedImmersion.comp AA.left (AA.left ⨿ DD.left) (AA ⨿ DD).left
      (Limits.coprod.inl : AA.left ⟶ AA.left ⨿ DD.left) e.hom
      (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inl AA.left DD.left)
      (IsClosedImmersion.instOfIsIsoScheme e.hom)
  have hcopInr : ∀ (AA DD : Over S), IsClosedImmersion ((Limits.coprod.inr : DD ⟶ AA ⨿ DD).left) := by
    intro AA DD
    let e := Limits.PreservesColimitPair.iso (Over.forget S) AA DD
    have h : (Limits.coprod.inr : DD ⟶ AA ⨿ DD).left = Limits.coprod.inr ≫ e.hom := by
      exact (Limits.inr_coprodComparison (Over.forget S) AA DD).symm
    rw [h]
    letI : IsIso e.hom := e.isIso_hom
    letI : IsClosedImmersion (Limits.coprod.inr : DD.left ⟶ AA.left ⨿ DD.left) :=
      Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr AA.left DD.left
    exact @IsClosedImmersion.comp DD.left (AA.left ⨿ DD.left) (AA ⨿ DD).left
      (Limits.coprod.inr : DD.left ⟶ AA.left ⨿ DD.left) e.hom
      (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr AA.left DD.left)
      (IsClosedImmersion.instOfIsIsoScheme e.hom)
  haveI := hcopInl
  haveI := hcopInr
  haveI : IsClosedImmersion (Limits.coprod.desc (Limits.coprod.desc g.infinityComponent
      g.special) g.centerComponent).left := g.fixed_closed
  haveI : IsClosedImmersion g.special.left := by
    have h : (Limits.coprod.inr ≫ Limits.coprod.inl ≫
        Limits.coprod.desc (Limits.coprod.desc g.infinityComponent g.special) g.centerComponent :
        (Over.mk (I.blowUpπ ≫ X.over.hom)) ⟶ masterBlowup X.over I) = g.special := by simp
    change IsClosedImmersion g.special.left
    rw [← h, Over.comp_left, Over.comp_left]
    infer_instance
  haveI : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion g.special).compactSpace
  haveI : Nonempty (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) := inferInstance
  haveI : Nonempty (ComplexPoint X.over) := inferInstance
  haveI : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion g.special).isEmbedding.t2Space
  haveI : T2Space (ComplexPoint X.over) := inferInstance
  haveI : T2Space (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) := inferInstance
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul _
  letI : MulAction ℂˣ F[X, I] := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ F[X, I] := masterTarget_continuousSMul g
  have hnil : ∀ {Y : Over S} [IsIntegral Y.left] [Smooth Y.hom]
      [CompactSpace (ComplexPoint Y)] [T2Space (ComplexPoint Y)]
      [SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom]
      (x : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2)
      (N : ℕ) (hN : TopologicalSpace.dim Y.left < N),
      (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) ^ N = 0 := by
    intro Y _ _ _ _ _ x N hN
    let O : ℕ → Type := fun k => ((TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
    let D : OrdinaryCohomologyRing (ComplexPoint Y) ℂ := DirectSum.of O 2 x
    have hp : ∀ n : ℕ, ∃ a : O (2 * (n + 1)), D ^ (n + 1) = DirectSum.of O _ a := by
      intro n
      induction n with
      | zero => exact ⟨x, pow_one D⟩
      | succ n ih =>
        obtain ⟨a, ha⟩ := ih
        rw [pow_succ, ha]
        exact ⟨_, (TopCat.of (ComplexPoint Y)).of_mul_of_singularCohomology (k := ℂ) a x⟩
    obtain ⟨a, ha⟩ := hp (TopologicalSpace.dim Y.left)
    have hrfin : Module.finrank ℝ (Fin (TopologicalSpace.dim Y.left) → ℂ) =
        2 * TopologicalSpace.dim Y.left := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    have hz : CategoryTheory.Limits.IsZero ((TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (TopologicalSpace.dim Y.left + 1))) :=
      TauCeti.isZero_singularCohomology_of_compactSpace (k := ℂ) (M := ComplexPoint Y)
        (E := Fin (TopologicalSpace.dim Y.left) → ℂ)
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hrfin (by omega)
    have hsub : Subsingleton (O (2 * (TopologicalSpace.dim Y.left + 1))) :=
      ModuleCat.subsingleton_of_isZero hz
    have hpow : D ^ (TopologicalSpace.dim Y.left + 1) = 0 := by
      rw [ha, Subsingleton.elim a 0, map_zero]
    obtain ⟨k, hk⟩ : ∃ k, N = (TopologicalSpace.dim Y.left + 1) + k :=
      ⟨N - (TopologicalSpace.dim Y.left + 1), by omega⟩
    show D ^ N = 0
    rw [hk, pow_add, hpow, zero_mul]
  have hpull0 : ∀ {Y : Over S} [MulAction ℂˣ (ComplexPoint Y)]
      [ContinuousSMul ℂˣ (ComplexPoint Y)]
      (htriv : ∀ (t : ℂˣ) (y : ComplexPoint Y), t • y = y)
      (iY : Y ⟶ masterBlowup X.over I)
      (hiY : ∀ (t : ℂˣ) (y : ComplexPoint Y),
        Point.continuousMap iY (t • y) = t • Point.continuousMap iY y)
      (a : BorelCohomologyRing F[X, I] ℂ),
      localizedBorelPullback (R := ℂ) (Point.continuousMap iY) hiY
          ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ)) = 0 →
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iY) hiY a = 0 := by
    intro Y _ _ htriv iY hiY a h0
    have h1 : borelLoopToRational (ComplexPoint Y)
        (Polynomial.C (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iY) hiY a)) = 0 := by
      calc borelLoopToRational (ComplexPoint Y)
            (Polynomial.C (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iY) hiY a))
          = borelLoopToRational (ComplexPoint Y)
              (borelLoopPullback (R := ℂ) (Point.continuousMap iY) hiY (Polynomial.C a)) := by
            rw [borelLoopPullback_apply]
            exact congrArg _ (Polynomial.map_C (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iY) hiY).toRingHom).symm
        _ = localizedBorelPullback (R := ℂ) (Point.continuousMap iY) hiY
              (borelLoopToRational F[X, I] (Polynomial.C a)) :=
            by exact (localizedBorelPullback_borelLoopToRational _ _ _).symm
        _ = localizedBorelPullback (R := ℂ) (Point.continuousMap iY) hiY
              ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ)) :=
            congrArg _ (borelLoopToRational_apply _ _)
        _ = 0 := h0
    have h2 : Polynomial.C (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap iY) hiY a) = 0 :=
      borelLoopToRational_injective (ComplexPoint Y) htriv (h1.trans (map_zero _).symm)
    exact Polynomial.C_injective (h2.trans (map_zero Polynomial.C).symm)
  set n : ℕ := TopologicalSpace.dim X.over.left
    + TopologicalSpace.dim (Over.mk (I.subschemeι ≫ X.over.hom)).left
    + TopologicalSpace.dim (Over.mk (I.blowUpπ ≫ X.over.hom)).left + 3 with hn
  refine ⟨n, ?_⟩
  intro ξ j a ha
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  have hX : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hZ : ∀ (t : ℂˣ) (z : ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp)
  have hXt : ∀ (t : ℂˣ) (xt : ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))),
      Point.continuousMap g.special (t • xt) =
        t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
      (iF := g.special) (by simp)
  have ha' := (mem_masterComponentSupport X I g j a).1 ha
  have hρ := masterBorelRestrictionHom_apply X.over I g
    ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
  fin_cases j
  · show (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.X 1) •
            borelLambda F[X, I] ℂ) ^ n * a = 0
    obtain ⟨x0, c0, hx0⟩ := borelTrivialAction_degree_two (ComplexPoint X.over) (fun t y => rfl)
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ)
    have hchar0 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        (masterSectionClass MasterFixedComponent.X 1) = c0 := by
      obtain ⟨σ, hσ1, hσ2⟩ := exists_borelPoint_lambda_generator
      letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
      letI : ContinuousSMul ℂˣ PUnit.{1} := trivialTorusAction_continuousSMul _
      obtain ⟨xpt⟩ : Nonempty (ComplexPoint X.over) := inferInstance
      obtain ⟨hβ, h1, -, -⟩ := masterCurveCoordinates_section X.over I r hr hcodim g σ hσ2
        (Point.continuousMap g.infinityComponent xpt) (fun t => (hX t xpt).symm)
      have hcoord := h1 ⟨xpt, rfl⟩
      have step1 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (MasterCurveCoordinate.mk 0 (-1) 0 1)
          = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F[X, I] 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation F[X, I] 2) 2
                ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                  (borelApproximationMap (ContinuousMap.const PUnit.{1}
                    (Point.continuousMap g.infinityComponent xpt)) (fun t _ => hX t xpt) 2)).hom σ)) := by
        rw [← hcoord]
        exact masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ ⟨_, hβ⟩
      rw [masterSectionClass_X]
      exact step1.trans ((borelSection_pairing_of_restriction (fun _ _ => rfl)
        (Point.continuousMap g.infinityComponent) hX xpt (fun t _ => hX t xpt) ξ x0 c0 hx0 σ).trans
        ((congrArg (c0 * ·) hσ1).trans (mul_one c0)))
    set b : BorelCohomologyRing F[X, I] ℂ := DirectSum.of
      (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.X 1) • borelLambda F[X, I] ℂ with hbdef
    have hb1 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
        (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ)
      = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint X.over) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ) :=
      borelCohomologyRingPullback_apply_of _ _ _ _
    have hbX : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX b =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun t y => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x0) := by
      calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX b
          = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint X.over) k : Type)) 2
              ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ)
            - c0 • borelLambda (ComplexPoint X.over) ℂ := by
            rw [hbdef]
            exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hb1
              ((map_smul _ _ _).trans (congrArg₂ (· • ·) hchar0 (borelCohomologyRingPullback_lambda _ _))))
        _ = ordinaryToBorelCohomology (ComplexPoint X.over) (fun t y => rfl)
              (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x0) := by
            rw [hx0, add_sub_cancel_right]
    have haZ : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ a = 0 := by
      apply hpull0 (fun t y => rfl) g.centerComponent hZ a
      have htmp := ha'.2.1 (show (0 : Fin 3) ≠ 1 by decide)
      exact (congrArg (fun q => q.2.1) hρ).symm.trans htmp
    have haBl : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt a = 0 := by
      apply hpull0 (fun t y => rfl) g.special hXt a
      have htmp := ha'.2.2 (show (0 : Fin 3) ≠ 2 by decide)
      exact (congrArg (fun q => q.2.2) hρ).symm.trans htmp
    have hbpow : (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap g.infinityComponent) hX b) ^ n = 0 := by
      simp only [hbX, ← map_pow, hnil x0 n (by omega), map_zero]
    apply masterBorelFixedDetection X.over I r hr hcodim g
    calc masterBorelRestriction (R := ℂ) X.over I g (b ^ n * a)
        = (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)) :=
          masterBorelRestriction_apply X.over I g _
      _ = 0 := by
          apply Prod.ext
          · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
              (b ^ n * a) = 0
            calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [hbpow, zero_mul]
          · apply Prod.ext
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haZ, mul_zero]
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haBl, mul_zero]
      _ = masterBorelRestriction (R := ℂ) X.over I g 0 := (map_zero _).symm
  · show (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.Z 1) •
            borelLambda F[X, I] ℂ) ^ n * a = 0
    obtain ⟨x1, c1, hx1⟩ := borelTrivialAction_degree_two
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t y => rfl)
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ)
    have hchar1 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        (masterSectionClass MasterFixedComponent.Z 1) = c1 := by
      obtain ⟨σ, hσ1, hσ2⟩ := exists_borelPoint_lambda_generator
      letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
      letI : ContinuousSMul ℂˣ PUnit.{1} := trivialTorusAction_continuousSMul _
      obtain ⟨zpt⟩ : Nonempty (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) := inferInstance
      obtain ⟨hβ, -, h1, -⟩ := masterCurveCoordinates_section X.over I r hr hcodim g σ hσ2
        (Point.continuousMap g.centerComponent zpt) (fun t => (hZ t zpt).symm)
      have hcoord := h1 ⟨zpt, rfl⟩
      have step1 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (MasterCurveCoordinate.mk 0 0 (-1) 1)
          = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F[X, I] 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation F[X, I] 2) 2
                ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                  (borelApproximationMap (ContinuousMap.const PUnit.{1}
                    (Point.continuousMap g.centerComponent zpt)) (fun t _ => hZ t zpt) 2)).hom σ)) := by
        rw [← hcoord]
        exact masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ ⟨_, hβ⟩
      rw [masterSectionClass_Z]
      exact step1.trans ((borelSection_pairing_of_restriction (fun _ _ => rfl)
        (Point.continuousMap g.centerComponent) hZ zpt (fun t _ => hZ t zpt) ξ x1 c1 hx1 σ).trans
        ((congrArg (c1 * ·) hσ1).trans (mul_one c1)))
    set b : BorelCohomologyRing F[X, I] ℂ := DirectSum.of
      (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.Z 1) • borelLambda F[X, I] ℂ with hbdef
    have hb1 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
        (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ)
      = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ) :=
      borelCohomologyRingPullback_apply_of _ _ _ _
    have hbZ : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ b =
        ordinaryToBorelCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t y => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x1) := by
      calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ b
          = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) k : Type)) 2
              ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ)
            - c1 • borelLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ := by
            rw [hbdef]
            exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hb1
              ((map_smul _ _ _).trans (congrArg₂ (· • ·) hchar1 (borelCohomologyRingPullback_lambda _ _))))
        _ = ordinaryToBorelCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t y => rfl)
              (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x1) := by
            rw [hx1, add_sub_cancel_right]
    have haX : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX a = 0 := by
      apply hpull0 (fun t y => rfl) g.infinityComponent hX a
      have htmp := ha'.1 (show (1 : Fin 3) ≠ 0 by decide)
      exact (congrArg (fun q => q.1) hρ).symm.trans htmp
    have haBl : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt a = 0 := by
      apply hpull0 (fun t y => rfl) g.special hXt a
      have htmp := ha'.2.2 (show (1 : Fin 3) ≠ 2 by decide)
      exact (congrArg (fun q => q.2.2) hρ).symm.trans htmp
    have hbpow : (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap g.centerComponent) hZ b) ^ n = 0 := by
      simp only [hbZ, ← map_pow, hnil x1 n (by omega), map_zero]
    apply masterBorelFixedDetection X.over I r hr hcodim g
    calc masterBorelRestriction (R := ℂ) X.over I g (b ^ n * a)
        = (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)) :=
          masterBorelRestriction_apply X.over I g _
      _ = 0 := by
          apply Prod.ext
          · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
              (b ^ n * a) = 0
            calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haX, mul_zero]
          · apply Prod.ext
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [hbpow, zero_mul]
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haBl, mul_zero]
      _ = masterBorelRestriction (R := ℂ) X.over I g 0 := (map_zero _).symm
  · show (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.Xt 1) •
            borelLambda F[X, I] ℂ) ^ n * a = 0
    obtain ⟨x2, c2, hx2⟩ := borelTrivialAction_degree_two
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t y => rfl)
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ)
    have hchar2 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        (masterSectionClass MasterFixedComponent.Xt 1) = c2 := by
      obtain ⟨σ, hσ1, hσ2⟩ := exists_borelPoint_lambda_generator
      letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
      letI : ContinuousSMul ℂˣ PUnit.{1} := trivialTorusAction_continuousSMul _
      obtain ⟨bpt, hb1, hb2⟩ := exists_special_point_off_components X.over I r hr hcodim g
      obtain ⟨hβ, -, -, h1⟩ := masterCurveCoordinates_section X.over I r hr hcodim g σ hσ2
        (Point.continuousMap g.special bpt) (fun t => (hXt t bpt).symm)
      have hcoord := h1 ⟨hb1, hb2⟩
      have step1 : masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
            (MasterCurveCoordinate.mk 0 0 0 1)
          = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F[X, I] 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation F[X, I] 2) 2
                ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                  (borelApproximationMap (ContinuousMap.const PUnit.{1}
                    (Point.continuousMap g.special bpt)) (fun t _ => hXt t bpt) 2)).hom σ)) := by
        rw [← hcoord]
        exact masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ ⟨_, hβ⟩
      rw [masterSectionClass_Xt]
      exact step1.trans ((borelSection_pairing_of_restriction (fun _ _ => rfl)
        (Point.continuousMap g.special) hXt bpt (fun t _ => hXt t bpt) ξ x2 c2 hx2 σ).trans
        ((congrArg (c2 * ·) hσ1).trans (mul_one c2)))
    set b : BorelCohomologyRing F[X, I] ℂ := DirectSum.of
      (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ -
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterSectionClass MasterFixedComponent.Xt 1) • borelLambda F[X, I] ℂ with hbdef
    have hb1 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
        (DirectSum.of (fun i : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] i : Type)) 2 ξ)
      = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ) :=
      borelCohomologyRingPullback_apply_of _ _ _ _
    have hbBl : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt b =
        ordinaryToBorelCohomology (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t y => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x2) := by
      calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt b
          = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) k : Type)) 2
              ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ)
            - c2 • borelLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ := by
            rw [hbdef]
            exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hb1
              ((map_smul _ _ _).trans (congrArg₂ (· • ·) hchar2 (borelCohomologyRingPullback_lambda _ _))))
        _ = ordinaryToBorelCohomology (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t y => rfl)
              (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x2) := by
            rw [hx2, add_sub_cancel_right]
    have haX : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX a = 0 := by
      apply hpull0 (fun t y => rfl) g.infinityComponent hX a
      have htmp := ha'.1 (show (2 : Fin 3) ≠ 0 by decide)
      exact (congrArg (fun q => q.1) hρ).symm.trans htmp
    have haZ : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ a = 0 := by
      apply hpull0 (fun t y => rfl) g.centerComponent hZ a
      have htmp := ha'.2.1 (show (2 : Fin 3) ≠ 1 by decide)
      exact (congrArg (fun q => q.2.1) hρ).symm.trans htmp
    have hbpow : (borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap g.special) hXt b) ^ n = 0 := by
      simp only [hbBl, ← map_pow, hnil x2 n (by omega), map_zero]
    apply masterBorelFixedDetection X.over I r hr hcodim g
    calc masterBorelRestriction (R := ℂ) X.over I g (b ^ n * a)
        = (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a),
            borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)) :=
          masterBorelRestriction_apply X.over I g _
      _ = 0 := by
          apply Prod.ext
          · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX
              (b ^ n * a) = 0
            calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hX a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haX, mul_zero]
          · apply Prod.ext
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZ a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [haZ, mul_zero]
            · show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt
                (b ^ n * a) = 0
              calc borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt (b ^ n * a)
                = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt b ^ n *
                    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hXt a :=
                  (map_mul _ _ _).trans (congrArg₂ (· * ·) (map_pow _ _ _) rfl)
              _ = 0 := by rw [hbpow, zero_mul]

      _ = masterBorelRestriction (R := ℂ) X.over I g 0 := (map_zero _).symm
end HodgeAtoms
