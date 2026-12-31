module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.def.chow.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.delta_chart.scheme_class
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.PicardFunctorPoints
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
import Mathlib.AlgebraicGeometry.PullbackCarrier

import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover_dimension

/-! # Homological support of proper Chow pushforwards to a projective scheme -/

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "S0" => Spec (CommRingCat.of ℂ)

/-- If a complex point `y : ComplexPoint P` lies in the stack-points image of a morphism
`ev : M ⟶ schemeOverStack P` from a finite-type stack over `Spec ℂ` to a projective scheme,
then `y` lifts to a `ℂ`-point of `M`. -/
private theorem exists_complex_point_lift_of_mem_range_stackPointsMap
    {M : StackOver S0} (hM : IsSeparatedDMFiniteType M)
    (P : Over S0) [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S0)]
    (ev : StackOver.Hom M (schemeOverStack P))
    (y : ComplexPoint P)
    (hy : StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
      (y.left (IsLocalRing.closedPoint ℂ)) ∈ Set.range (stackPointsMap ev.left)) :
    ∃ (m : M.X.toSchPseudofunctor.obj ⟨op S0⟩),
      M.str m = 𝟙 S0 ∧
      (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = y.left := by
  obtain ⟨qM, hqM⟩ := hy
  obtain ⟨-, A, hAqc, hAlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM.2.2
  have : QuasiCompact (M.atlasStr A) := hAqc
  have : LocallyOfFiniteType (M.atlasStr A) := hAlft
  obtain ⟨-, -, hAsurj⟩ := points_atlas_and_space_agreement.2 A
  obtain ⟨a, ha⟩ := hAsurj qM
  let gObj := ((ev.left.app ⟨op A.U⟩).toFunctor.obj ((A.map.app ⟨op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩))
  let g : A.U ⟶ P.left := gObj.down.as
  have hgP : g ≫ P.hom = M.atlasStr A := by
    have hstr := StackOver.Hom.str_app ev A.U ((A.map.app ⟨op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩)
    exact hstr
  have hcomp_app : ∀ (T : Scheme.{0}) (u : T ⟶ A.U),
      (((ev.left.app ⟨op T⟩).toFunctor.obj ((A.map.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩))).down.as =
        u ≫ g := by
    intro T u
    let φ : StackInGroupoids.Hom (schemeStack A.U) (schemeStack P.left) := A.map.vcomp ev.left
    have hnat := (Cat.Hom.toNatIso (φ.naturality u.op.toLoc)).app ⟨⟨𝟙 A.U⟩⟩
    have h1 : (((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩) =
        (⟨⟨u⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op T⟩) := by
      change ULift.up (Discrete.mk (u ≫ 𝟙 A.U)) = ULift.up (Discrete.mk u)
      simp
    have h2 : ((φ.app ⟨op T⟩).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩)) =
        ((φ.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
      rw [h1]
    have h3 := Discrete.eq_of_hom hnat.hom
    have h4 : (((schemeStack P.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((φ.app ⟨op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩)).down.as = u ≫ g := rfl
    have h5 : (((φ.app ⟨op T⟩).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ⟨⟨𝟙 A.U⟩⟩))).down.as =
        (((ev.left.app ⟨op T⟩).toFunctor.obj ((A.map.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩))).down.as := by
      rw [h1]; rfl
    exact h5.symm.trans (h3.trans h4)
  have hga_pt : StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
      (g a) = stackPointsMap ev.left (dmFiniteTypeProperStacks.pointOfScheme M.X A.U A.map a) := by
    change StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
      (g a) = stackPointsMap ev.left (StackPoints.ofScheme A.map a)
    rw [stackPointsMap_ofScheme_comp]
    change StackPoints.ofObj (⟨⟨𝟙 P.left⟩⟩ : (schemeStack P.left).toSchPseudofunctor.obj ⟨op P.left⟩) (g a) =
      StackPoints.ofObj gObj a
    have hR : StackPoints.ofObj gObj a =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor) (g a) := by
      apply Quot.sound
      refine ⟨Spec (A.U.residueField a), ⟨A.U.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (Scheme.Hom.residueFieldMap g a), ⟨?_⟩⟩
      have hcomm : Spec.map (Scheme.Hom.residueFieldMap g a) ≫ P.left.fromSpecResidueField (g a) =
          A.U.fromSpecResidueField a ≫ g :=
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g a
      exact eqToIso (congrArg (fun u : Spec (A.U.residueField a) ⟶ P.left =>
          (⟨⟨u⟩⟩ : (schemeStack P.left).toSchPseudofunctor.obj ⟨op (Spec (A.U.residueField a))⟩))
        (by
          change 𝟙 _ ≫ A.U.fromSpecResidueField a ≫ g =
            Spec.map (Scheme.Hom.residueFieldMap g a) ≫ P.left.fromSpecResidueField (g a) ≫ 𝟙 P.left
          rw [Category.id_comp, Category.comp_id, hcomm]))
    exact hR.symm
  have hga : g a = y.left (IsLocalRing.closedPoint ℂ) := by
    have hinj := (isHomeomorph_stackPointsOfScheme_id P.left).injective
    apply hinj
    rw [hga_pt, ha, hqM]
  -- Base-change `g : A.U ⟶ P.left` to `y.left : Spec ℂ ⟶ P.left`.
  let yL : S0 ⟶ P.left := y.left
  have : IsSeparated P.hom := inferInstance
  have : LocallyOfFiniteType g :=
    Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := P.hom) (by rw [hgP]; infer_instance)
  have : QuasiCompact g := by
    have : QuasiCompact (g ≫ P.hom) := by rw [hgP]; infer_instance
    exact QuasiCompact.of_comp g P.hom
  let fib : Scheme := Limits.pullback g yL
  have : LocallyOfFiniteType (Limits.pullback.snd g yL) := inferInstance
  have : QuasiCompact (Limits.pullback.snd g yL) := inferInstance
  have : CompactSpace fib :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd g yL)
  have : Nonempty fib := by
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := yL)
      a (IsLocalRing.closedPoint ℂ) hga
    exact ⟨z⟩
  obtain ⟨σ, hσ⟩ := Stacks.PicardFunctor.exists_section_of_isAlgClosed ℂ
    (Limits.pullback.snd g yL)
  let uA : S0 ⟶ A.U := σ ≫ Limits.pullback.fst g yL
  have huAg : uA ≫ g = y.left := by
    dsimp only [uA]
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  let m : M.X.toSchPseudofunctor.obj ⟨op S0⟩ :=
    (A.map.app ⟨op S0⟩).toFunctor.obj ⟨⟨uA⟩⟩
  refine ⟨m, ?_, ?_⟩
  · have hstr := StackOver.Hom.str_app ev S0 m
    have hevm : (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = y.left :=
      (hcomp_app S0 uA).trans huAg
    have hrep : (schemeOverStack P).str ((ev.left.app ⟨op S0⟩).toFunctor.obj m) =
        (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) ≫ P.hom := rfl
    rw [← hstr, hrep, hevm]
    exact y.w
  · exact (hcomp_app S0 uA).trans huAg

/-- The image of a proper evaluation morphism of separated finite-type DM stacks
with projective scheme target is closed on complex points. -/
theorem isClosed_complex_evaluation_image
    {M : StackOver S0} (hM : IsSeparatedDMFiniteType M)
    (P : Over S0) [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S0)]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (ev : StackOver.Hom M (schemeOverStack P))
    (hev : IsProperMorphismDMStacks hM hP ev) :
    IsClosed {y : ComplexPoint P | ∃ (m : M.X.toSchPseudofunctor.obj ⟨op S0⟩),
      M.str m = 𝟙 S0 ∧ (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = y.left} := by
  let j := StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverStack P).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeOverStack P).toOver.left
  have hc : IsClosed (Set.range (stackPointsMap ev.left)) := by
    rw [← Set.image_univ]
    exact isClosedMap_stackPointsMap_of_isProper hM hP ev hev Set.univ
      (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology M.X))
  have h := (hc.preimage (isHomeomorph_stackPointsOfScheme_id P.left).continuous).preimage
    (ComplexPoint.continuous_underlying_to_zariski P)
  convert h using 1
  symm
  ext y
  change j (y.left (IsLocalRing.closedPoint ℂ)) ∈ Set.range (stackPointsMap ev.left) ↔ _
  refine ⟨exists_complex_point_lift_of_mem_range_stackPointsMap hM P ev y, ?_⟩
  rintro ⟨m, hm, he⟩
  let t := IsLocalRing.closedPoint ℂ
  refine ⟨StackPoints.ofObj m t, ?_⟩
  rw [stackPointsMap_ofObj_eq]
  unfold j
  rw [← stackPointsMap_ofPresheaf_ofScheme_id_public y.left t]
  let ψ : StackInGroupoids.Hom (schemeStack S0) (schemeStack P.left) :=
    ofPresheafHom (yoneda.map y.left)
  let x : (schemeStack S0).toSchPseudofunctor.obj ⟨op S0⟩ := ⟨⟨𝟙 S0⟩⟩
  change _ = stackPointsMap ψ (StackPoints.ofObj x t)
  rw [stackPointsMap_ofObj_eq]
  apply congrArg (fun z : (schemeStack P.left).toSchPseudofunctor.obj ⟨op S0⟩ =>
    StackPoints.ofObj z t)
  exact congrArg (fun u : S0 ⟶ P.left =>
    (⟨⟨u⟩⟩ : (schemeStack P.left).toSchPseudofunctor.obj ⟨op S0⟩))
      (he.trans (Category.id_comp y.left).symm)

/-- For a proper morphism `ev : M ⟶ schemeOverStack P` from a separated finite-type DM stack to
an integral projective complex scheme, the projective cycle class of the proper pushforward of any
rational `t`-cycle on `M` is a finite `ℚ`-linear combination of pushforwards of homology classes
from schemes `V l ⟶ P` whose complex points all lift to `ℂ`-points of `M`. -/
theorem projectiveCycleClass_chowProperPushforward_eq_sum
    {M : StackOver S0} (hM : IsSeparatedDMFiniteType M)
    (P : Over S0)
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S0)]
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (ev : StackOver.Hom M (schemeOverStack P))
    (hev : IsProperMorphismDMStacks hM hP ev)
    (t : ℕ) (c : rationalChowGroup M.X (t : ℤ)) :
    let e := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose
    let schemeCycle := (e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
      (chowProperPushforward ℂ (t : ℤ) hM hP ev hev c)
    let z : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * t) :=
      projectiveCycleClass P (t : ℤ) schemeCycle
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℚ)
      (V : ι → Over S0)
      (k : ∀ l, V l ⟶ P)
      (w : ∀ l, Homology ℚ (TopCat.of (ComplexPoint (V l))) (2 * t)),
      (∀ l (x : ComplexPoint (V l)),
        ∃ (m : M.X.toSchPseudofunctor.obj ⟨op S0⟩),
          M.str m = 𝟙 S0 ∧
          (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = (Point.map (k l) x).left) ∧
      z = ∑ l, q l • homologyMap ℚ (2 * t) (complexAnalytification.map (k l)) (w l) := by
  classical
  intro e schemeCycle z
  let eL : rationalChowGroup (schemeStack P.left) (t : ℤ) →ₗ[ℚ]
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup P.left (t : ℤ)) :=
    e.toIntLinearEquiv.toLinearMap.baseChange ℚ
  let toHom : rationalChowGroup M.X (t : ℤ) →ₗ[ℚ]
      Homology ℚ (TopCat.of (ComplexPoint P)) (2 * t) :=
    (projectiveCycleClass P (t : ℤ)).comp
      (eL.comp (chowProperPushforward ℂ (t : ℤ) hM hP ev hev))
  let Good (h : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * t)) : Prop :=
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → ℚ)
      (V : ι → Over S0)
      (k : ∀ l, V l ⟶ P)
      (w : ∀ l, Homology ℚ (TopCat.of (ComplexPoint (V l))) (2 * t)),
      (∀ l (x : ComplexPoint (V l)),
        ∃ (m : M.X.toSchPseudofunctor.obj ⟨op S0⟩),
          M.str m = 𝟙 S0 ∧
          (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = (Point.map (k l) x).left) ∧
      h = ∑ l, q l • homologyMap ℚ (2 * t) (complexAnalytification.map (k l)) (w l)
  change Good (toHom c)
  have hGood_zero : Good 0 := by
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun l => l.elim, fun l => l.elim,
      fun l => l.elim, ?_⟩
    exact (Finset.sum_empty).symm
  have hGood_add : ∀ {h₁ h₂}, Good h₁ → Good h₂ → Good (h₁ + h₂) := by
    rintro h₁ h₂ ⟨ι₁, f₁, q₁, V₁, k₁, w₁, hl₁, he₁⟩ ⟨ι₂, f₂, q₂, V₂, k₂, w₂, hl₂, he₂⟩
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim q₁ q₂, Sum.elim V₁ V₂,
      fun l => Sum.casesOn l k₁ k₂, fun l => Sum.casesOn l w₁ w₂, ?_, ?_⟩
    · intro l x
      cases l with
      | inl l₁ => exact hl₁ l₁ x
      | inr l₂ => exact hl₂ l₂ x
    · rw [he₁, he₂, Fintype.sum_sum_type]
      rfl
  have hGood_smul : ∀ (a : ℚ) {h}, Good h → Good (a • h) := by
    rintro a h ⟨ι, fι, q, V, k, w, hl, he⟩
    refine ⟨ι, fι, fun l => a * q l, V, k, w, hl, ?_⟩
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul]
  have hgen : ∀ (w : {W : IntegralClosedSubstack M //
      W.dimension = WithBot.some (Int.toNat (t : ℤ) : ℕ∞) ∧ 0 ≤ (t : ℤ)}),
      Good (toHom ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
        (Submodule.Quotient.mk (Finsupp.single w 1)))) := by
    intro w
    obtain ⟨V, r, d, hr, hcompIso, hdense, _, hpush, hpush0⟩ :=
      cyclePushforward_single_spec hM hP ev hev (t : ℤ) w
    by_cases hVdim : V.dimension = WithBot.some (Int.toNat (t : ℤ) : ℕ∞) ∧ 0 ≤ (t : ℤ)
    · let q0 : ℚ := (d : ℚ) * (genericStabilizerOrder (schemeOverStack P) V : ℚ) /
        (genericStabilizerOrder M w.1 : ℚ)
      have hpush_eq :
          chowProperPushforward ℂ (t : ℤ) hM hP ev hev
            ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
              (Submodule.Quotient.mk (Finsupp.single w 1))) =
          q0 • (rationalChowQuotientComparison (schemeOverStack P) hP (t : ℤ)).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim⟩ 1)) := by
        rw [chowProperPushforward_cycleClass hM hP ev hev (t : ℤ), hpush hVdim]
        have h1 : (Finsupp.single ⟨V, hVdim⟩ q0 :
            rationalCycleGroupDMStack (schemeOverStack P) hP.1 hP.2.1 hP.2.2 (t : ℤ)) =
            q0 • Finsupp.single ⟨V, hVdim⟩ 1 := by
          ext w'; simp [Finsupp.single_apply]
        rw [h1, Submodule.Quotient.mk_smul, map_smul]
      -- Identify the generator class of `V` with a single scheme-cycle class `[x_V]` on `P.left`.
      obtain ⟨UV, tV, htVe, htVs⟩ := V.etaleAtlas_exists
      obtain ⟨ξ, α, hξ_cl, _, hα_eq, hbasis_eq⟩ :=
        (rationalCycleBasisComparison (schemeOverStack P) hP (t : ℤ)).choose_spec
          ⟨V, hVdim⟩ UV tV htVe htVs
      let φP : P.left ≃ₜ StackPoints (schemeStack P.left) :=
        (isHomeomorph_stackPointsOfScheme_id P.left).homeomorph
      let xV : P.left := φP.symm ξ
      have hxV_eq : φP xV = ξ := φP.apply_symm_apply ξ
      have hxV_dim : xV ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension P.left (t : ℤ) := by
        have hξ_mem : ξ ∈ α.1.support := by
          rw [hα_eq]
          simp [Function.locallyFinsuppWithin.single_apply]
        have hξ_dim := (Function.locallyFinsuppWithin.mem_supported.mp α.2) hξ_mem
        obtain ⟨m, hm, hmt⟩ := hξ_dim
        rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
        refine ⟨m, ?_, hmt⟩
        let : Preorder (StackPoints (schemeStack P.left)) :=
          specializationPreorder (StackPoints (schemeStack P.left))
        let o : P.left ≃o StackPoints (schemeStack P.left) :=
          { toEquiv := φP.toEquiv
            map_rel_iff' := fun {a b} => φP.isInducing.specializes_iff }
        have hh := Order.height_orderIso o xV
        exact hh.symm.trans (by change Order.height (φP xV) = (m : ℕ∞); rw [hxV_eq]; exact hm)
      let βV : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension P.left (t : ℤ) :=
        ⟨Function.locallyFinsuppWithin.single xV 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hxV_dim⟩
      have he_V : eL ((rationalChowQuotientComparison (schemeOverStack P) hP (t : ℤ)).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨V, hVdim⟩ 1))) =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass βV := by
        rw [rationalChowQuotientComparison_mk, hbasis_eq, LinearMap.lTensor_tmul]
        change (e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          ((1 : ℚ) ⊗ₜ[ℤ] ChowGroup.cycleClass α) = _
        rw [LinearMap.baseChange_tmul]
        congr 1
        refine (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose_spec α βV fun y => ?_
        rw [hα_eq]
        change Function.locallyFinsuppWithin.single xV (1 : ℤ) y =
          Function.locallyFinsuppWithin.single ξ (1 : ℤ) (φP y)
        simp only [Function.locallyFinsuppWithin.single_apply]
        by_cases hy : y = xV
        · subst hy; simp [hxV_eq]
        · have hne : φP y ≠ ξ := fun h => hy (φP.injective (h.trans hxV_eq.symm))
          rw [ite_eq_right hy, ite_eq_right hne]
      -- Push forward from `Z_V = cycleComponent P.left xV`.
      let ZV : Over S0 := Over.mk (cycleComponentι P.left xV ≫ P.hom)
      let ιV : ZV ⟶ P := Over.homMk (cycleComponentι P.left xV) rfl
      have : AlgebraicGeometry.IsIntegral ZV.left :=
        inferInstanceAs (AlgebraicGeometry.IsIntegral (cycleComponent P.left xV))
      have : IsClosedImmersion (cycleComponentι P.left xV) := inferInstance
      have : IsClosedImmersion ιV.left := inferInstanceAs (IsClosedImmersion (cycleComponentι P.left xV))
      have : IsProjective ZV.hom :=
        projective_closedImmersion_comp (cycleComponentι P.left xV) P.hom inferInstance inferInstance
      have : IsNoetherian ZV.left := @isNoetherian_of_isProjective ZV inferInstance
      have : IsLocallyNoetherian ZV.left := inferInstance
      have : LocallyOfFiniteType ZV.hom := inferInstance
      have : LocallyOfFiniteType (ZV.left ↘ S0) := inferInstanceAs (LocallyOfFiniteType ZV.hom)
      have : IsProper ιV.left := inferInstance
      have hheight : Order.height xV = (t : ℕ∞) := by
        obtain ⟨m, hm, hmt⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hxV_dim
        have : m = t := by exact_mod_cast hmt
        rw [hm, this]
      have hZdim : topologicalKrullDim ZV.left = (t : WithBot ℕ∞) := by
        change topologicalKrullDim (cycleComponent P.left xV) = _
        rw [topologicalKrullDim_cycleComponent P.left xV, hheight]; rfl
      have hgZ_dim : genericPoint ZV.left ∈
          TauCeti.AlgebraicGeometry.Chow.pointsOfDimension ZV.left (t : ℤ) := by
        refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨t, ?_, rfl⟩
        have h1 : (Order.height (genericPoint ZV.left) : WithBot ℕ∞) = Order.krullDim ZV.left := by
          rw [Order.height_eq_krullDim_Iic]
          let eIic : Set.Iic (genericPoint ZV.left) ≃o ZV.left :=
            { toFun := Subtype.val
              invFun := fun a => ⟨a, Set.mem_Iic.mpr
                (Scheme.le_iff_specializes.mpr (genericPoint_specializes a))⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact Order.krullDim_eq_of_orderIso eIic
        rw [← Scheme.topologicalKrullDim_eq_orderKrullDim, hZdim] at h1
        exact_mod_cast h1
      let αZ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension ZV.left (t : ℤ) :=
        ⟨Function.locallyFinsuppWithin.single (genericPoint ZV.left) 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hgZ_dim⟩
      have hi_gen : ιV.left (genericPoint ZV.left) = xV := by
        have hle : ιV.left (genericPoint ZV.left) ≤ xV :=
          (cycleComponentOrderIsoIic P.left xV (genericPoint ZV.left)).2
        have hge : xV ≤ ιV.left (genericPoint ZV.left) := by
          let xZ : ZV.left := (cycleComponentOrderIsoIic P.left xV).symm ⟨xV, Set.mem_Iic.mpr le_rfl⟩
          have hspecZ : genericPoint ZV.left ⤳ xZ := genericPoint_specializes xZ
          have hspecP : ιV.left (genericPoint ZV.left) ⤳ ιV.left xZ := hspecZ.map ιV.left.continuous
          have hxZ : ιV.left xZ = xV :=
            cycleComponentOrderIsoIic_symm_apply_coe P.left xV ⟨xV, Set.mem_Iic.mpr le_rfl⟩
          rw [hxZ] at hspecP
          exact Scheme.le_iff_specializes.mpr hspecP
        exact ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
      have hpush_cyc : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward ιV.left αZ = βV := by
        apply Subtype.ext
        apply Function.locallyFinsuppWithin.ext
        intro y
        rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward]
        by_cases hy : y ∈ Set.range ιV.left
        · obtain ⟨a, rfl⟩ := hy
          rw [← TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward,
            TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
          simp only [αZ, βV, Function.locallyFinsuppWithin.single_apply]
          by_cases ha : a = genericPoint ZV.left
          · subst ha; simp [hi_gen]
          · have hne : ιV.left a ≠ xV := fun h =>
              ha (ιV.left.isClosedEmbedding.injective (h.trans hi_gen.symm))
            simp [ha, hne]
        · have hne : y ≠ xV := fun h => hy ⟨genericPoint ZV.left, hi_gen.trans h.symm⟩
          have hnotmem : y ∉ (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward ιV.left αZ :
              AlgebraicCycle P.left ℤ).support := fun hmem =>
            hy ((TauCeti.AlgebraicGeometry.Chow.mem_range_cyclesPushforward_iff.mp ⟨αZ, rfl⟩) hmem)
          have hzero : (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward ιV.left αZ :
              AlgebraicCycle P.left ℤ) y = 0 := by
            by_contra h; exact hnotmem h
          rw [← TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward, hzero,
            Function.locallyFinsuppWithin.single_apply]
          simp [hne]
      have hproj_push : projectiveCycleClass P (t : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
            TauCeti.AlgebraicGeometry.Chow.cycleClass βV) =
          homologyMap ℚ (2 * t) (complexAnalytification.map ιV)
            (projectiveCycleClass ZV (t : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass αZ)) := by
        have hmap := projectiveCycleClass_proper_pushforward ZV P ιV t
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass αZ)
        rw [← hmap]
        congr 1
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1
        have : ιV.left.IsOver S0 := ⟨ιV.w⟩
        change TauCeti.AlgebraicGeometry.Chow.cycleClass βV =
          HodgeAtoms.Chow.ChowGroup.map ℂ ιV.left (TauCeti.AlgebraicGeometry.Chow.cycleClass αZ)
        rw [HodgeAtoms.Chow.ChowGroup.map_eq_pushforward,
          TauCeti.AlgebraicGeometry.Chow.ChowGroup.pushforward_cycleClass, hpush_cyc]
      -- Every complex point of `ZV` lifts along `ev` to a `ℂ`-point of `M`.
      let rL : StackInGroupoids.Hom w.1.W.toStack V.W.toStack := r.left
      have hsurj_r : Function.Surjective (stackPointsMap rL) := by
        let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver M w.1.W).toOver.left) :=
          dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver M w.1.W).toOver.left
        let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology V.W.toStack
        have hclosed : IsClosed (Set.range (stackPointsMap rL)) := by
          rw [← Set.image_univ]
          exact isClosedMap_stackPointsMap_of_isProper
            (closedSubstack_inherits_stack_properties M w.1)
            (closedSubstack_inherits_stack_properties (schemeOverStack P) V) r hr Set.univ
            (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver M w.1.W).toOver.left))
        have hrange_eq : Set.range (stackPointsMap rL) =
            {y : StackPoints V.W.toStack | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
              y = Quot.mk _ ⟨a.S, a.isSpecOfField, (rL.app ⟨op a.S⟩).toFunctor.obj a.x⟩} := by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            induction x using Quot.ind with
            | _ a => exact ⟨a, stackPointsMap_mk rL a.S a.isSpecOfField a.x⟩
          · rintro ⟨a, rfl⟩
            exact ⟨Quot.mk _ a, stackPointsMap_mk rL a.S a.isSpecOfField a.x⟩
        have hd : Dense (Set.range (stackPointsMap rL)) := by
          rw [hrange_eq]; exact hdense
        have huniv : Set.range (stackPointsMap rL) = Set.univ := by
          rw [← hclosed.closure_eq]; exact hd.closure_eq
        intro y
        have : y ∈ Set.range (stackPointsMap rL) := by rw [huniv]; trivial
        exact this
      have hlift_ZV : ∀ x : ComplexPoint ZV,
          ∃ (m : M.X.toSchPseudofunctor.obj ⟨op S0⟩),
            M.str m = 𝟙 S0 ∧
            (((ev.left.app ⟨op S0⟩).toFunctor.obj m).down.as) = (Point.map ιV x).left := by
        intro x
        refine exists_complex_point_lift_of_mem_range_stackPointsMap hM P ev (Point.map ιV x) ?_
        have hmem_range : (Point.map ιV x).left (IsLocalRing.closedPoint ℂ) ∈
            Set.range (cycleComponentι P.left xV) :=
          ⟨x.left (IsLocalRing.closedPoint ℂ), by
            change (x.left ≫ cycleComponentι P.left xV) (IsLocalRing.closedPoint ℂ) = _
            rfl⟩
        rw [range_cycleComponentι] at hmem_range
        have hmem_cl : φP ((Point.map ιV x).left (IsLocalRing.closedPoint ℂ)) ∈ closure {ξ} := by
          have := image_closure_subset_closure_image φP.continuous
            (Set.mem_image_of_mem φP hmem_range)
          simpa [Set.image_singleton, hxV_eq] using this
        rw [hξ_cl] at hmem_cl
        obtain ⟨u, hu⟩ := hmem_cl
        have hu' : StackPoints.ofScheme (tV.vcomp (V.W.inclusionOver (schemeOverStack P)).left) u =
            stackPointsMap (V.W.inclusionOver (schemeOverStack P)).left
              (StackPoints.ofScheme tV u) :=
          (stackPointsMap_ofScheme_comp tV (V.W.inclusionOver (schemeOverStack P)).left u).symm
        obtain ⟨pw, hpw⟩ := hsurj_r (StackPoints.ofScheme tV u)
        obtain ⟨eIso⟩ := hcompIso
        have hcomm := congrFun (stackPointsMap_comp_of_iso r.left
          (V.W.inclusionOver (schemeOverStack P)).left
          ((w.1.W.inclusionOver M).left.vcomp ev.left) eIso) pw
        refine ⟨stackPointsMap (w.1.W.inclusionOver M).left pw, ?_⟩
        rw [← stackPointsMap_vcomp_apply]
        exact hcomm.symm.trans ((congrArg _ hpw).trans (hu'.symm.trans hu))
      refine ⟨Unit, inferInstance, fun _ => q0, fun _ => ZV, fun _ => ιV,
        fun _ => projectiveCycleClass ZV (t : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass αZ),
        fun _ x => hlift_ZV x, ?_⟩
      change projectiveCycleClass P (t : ℤ) (eL (chowProperPushforward ℂ (t : ℤ) hM hP ev hev
        ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
          (Submodule.Quotient.mk (Finsupp.single w 1))))) = _
      rw [hpush_eq, LinearMap.map_smul, LinearMap.map_smul, he_V, hproj_push]
      simp
    · have hzero : toHom ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
          (Submodule.Quotient.mk (Finsupp.single w 1))) = 0 := by
        change projectiveCycleClass P (t : ℤ) (eL (chowProperPushforward ℂ (t : ℤ) hM hP ev hev
          ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
            (Submodule.Quotient.mk (Finsupp.single w 1))))) = 0
        rw [chowProperPushforward_cycleClass hM hP ev hev (t : ℤ), hpush0 hVdim]
        simp
      rw [hzero]
      exact hGood_zero
  -- Extend from single generators to all rational Chow classes.
  have hmem_all : ∀ α : rationalCycleGroupDMStack M hM.1 hM.2.1 hM.2.2 (t : ℤ),
      Good (toHom ((rationalChowQuotientComparison M hM (t : ℤ)).exists.choose
        (Submodule.Quotient.mk α))) := by
    intro α
    induction α using Finsupp.induction with
    | zero =>
      simpa [map_zero] using hGood_zero
    | single_add w a f' hw ha ih =>
      have h1 : (Finsupp.single w a : rationalCycleGroupDMStack M hM.1 hM.2.1 hM.2.2 (t : ℤ)) =
          a • Finsupp.single w 1 := by
        ext w'; simp [Finsupp.single_apply]
      rw [Submodule.Quotient.mk_add, map_add, map_add, h1, Submodule.Quotient.mk_smul,
        map_smul, map_smul]
      exact hGood_add (hGood_smul a (hgen w)) ih
  obtain ⟨q, hq⟩ := (rationalChowQuotientComparison M hM (t : ℤ)).exists.choose.surjective c
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective
    (p := rationalEquivalenceSubspace ℂ M hM (t : ℤ)) q
  rw [← hq, ← hα]
  exact hmem_all α

end HodgeAtoms
