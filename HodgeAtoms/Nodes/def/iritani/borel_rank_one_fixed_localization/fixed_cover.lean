module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.stage_homotopy
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.log_radius_projection
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.fixed_tubular_stages
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.nonfixed_local_parameter
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.lambda_nilpotent_compact

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- The real coordinate records the logarithmic radius of the torus. This permits
a circle-invariant neighborhood to induce a torus-invariant open on the product.
Projection to the original space preserves Borel cohomology. -/
@[blueprint "borel_rank_one_fixed_localization_fixed_cover"]
theorem borelRankOneFixedLocalization_fixed_cover
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y)
    (K : Type) [Field K] [CharZero K]
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (i : C(F, ComplexPoint Y)) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
    ∀ (hi : ∀ (t : ℂˣ) (x : F), i (t • x) = t • i x)
    (_hemb : Topology.IsEmbedding i)
    (_hfixed : Set.range i = MulAction.fixedPoints ℂˣ (ComplexPoint Y)),
      ∃ (act : MulAction ℂˣ ℝ), letI := act
      ∃ (ct : ContinuousSMul ℂˣ ℝ), letI := ct
      (∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r) ∧
      Function.Bijective (borelCohomologyRingPullback (R := K)
        (ContinuousMap.snd : C(ℝ × ComplexPoint Y, ComplexPoint Y))
        (fun t z => by simp)) ∧
      Function.Bijective (borelCohomologyRingPullback (R := K)
        (ContinuousMap.snd : C(ℝ × F, F)) (fun t z => by simp)) ∧
      ∃ (U V W : SubMulAction ℂˣ (ℝ × ComplexPoint Y)),
        IsOpen (U : Set (ℝ × ComplexPoint Y)) ∧ IsOpen (V : Set (ℝ × ComplexPoint Y)) ∧
        (∀ z, z ∈ U ∨ z ∈ V) ∧ (∀ z, z ∈ W ↔ z ∈ U ∧ z ∈ V) ∧
        ∃ hiU : ∀ x : ℝ × F, (x.1, i x.2) ∈ U,
          Function.Bijective (borelCohomologyRingPullback (R := K)
            (⟨fun x => ⟨(x.1, i x.2), hiU x⟩,
              (continuous_fst.prodMk (i.continuous.comp continuous_snd)).subtype_mk _⟩ : C(ℝ × F, U))
            (fun t x => Subtype.ext (Prod.ext rfl (hi t x.2)))) ∧
          ∃ N : ℕ, borelLambda V K ^ N = 0 ∧ borelLambda W K ^ N = 0 := by
  classical
  letI := a
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  intro hi hemb hfixed
  let logNorm : ℂˣ →* Multiplicative ℝ :=
    { toFun := fun t => Multiplicative.ofAdd (Real.log ‖(t : ℂ)‖)
      map_one' := by simp
      map_mul' := by
        intro t s
        have ht : ‖(t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero t)
        have hs : ‖(s : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero s)
        change Real.log ‖((t * s : ℂˣ) : ℂ)‖ =
          Real.log ‖(t : ℂ)‖ + Real.log ‖(s : ℂ)‖
        rw [Units.val_mul, Complex.norm_mul, Real.log_mul ht hs] }
  let act : MulAction ℂˣ ℝ := MulAction.compHom ℝ logNorm
  letI : MulAction ℂˣ ℝ := act
  have hact : ∀ (t : ℂˣ) (r : ℝ), t • r = Real.log ‖(t : ℂ)‖ + r := by
    intro t r
    rfl
  have hlogContinuous : Continuous (fun t : ℂˣ => Real.log ‖(t : ℂ)‖) :=
    Continuous.log (continuous_norm.comp Units.continuous_val)
      (fun t => norm_ne_zero_iff.mpr (Units.ne_zero t))
  let ct : ContinuousSMul ℂˣ ℝ :=
    ⟨by
      change Continuous (fun p : ℂˣ × ℝ => Real.log ‖(p.1 : ℂ)‖ + p.2)
      exact (hlogContinuous.comp continuous_fst).add continuous_snd⟩
  have hY : Function.Bijective (borelCohomologyRingPullback (R := K)
      (ContinuousMap.snd : C(ℝ × ComplexPoint Y, ComplexPoint Y))
      (fun t z => by simp)) := by
    exact borelLogRadiusProjection_bijective K hact (ComplexPoint Y)
  have hF : Function.Bijective (borelCohomologyRingPullback (R := K)
      (ContinuousMap.snd : C(ℝ × F, F)) (fun t z => by simp)) := by
    exact borelLogRadiusProjection_bijective K hact F
  have hcover : ∃ (U V W : SubMulAction ℂˣ (ℝ × ComplexPoint Y)),
      IsOpen (U : Set (ℝ × ComplexPoint Y)) ∧ IsOpen (V : Set (ℝ × ComplexPoint Y)) ∧
      (∀ z, z ∈ U ∨ z ∈ V) ∧ (∀ z, z ∈ W ↔ z ∈ U ∧ z ∈ V) ∧
      ∃ hiU : ∀ x : ℝ × F, (x.1, i x.2) ∈ U,
        Function.Bijective (borelCohomologyRingPullback (R := K)
          (⟨fun x => ⟨(x.1, i x.2), hiU x⟩,
            (continuous_fst.prodMk (i.continuous.comp continuous_snd)).subtype_mk _⟩ : C(ℝ × F, U))
          (fun t x => Subtype.ext (Prod.ext rfl (hi t x.2)))) ∧
        ∃ N : ℕ, borelLambda V K ^ N = 0 ∧ borelLambda W K ^ N = 0 := by
    obtain ⟨U, ho, hiU, he⟩ := borelFixedTubularStages Y a hact F i hi hemb hfixed
    let _ : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
    let S := (({0} : Set ℝ) ×ˢ (Set.univ : Set (ComplexPoint Y))) ∩
      (U : Set (ℝ × ComplexPoint Y))ᶜ
    have hs : IsCompact S :=
      (isCompact_singleton.prod isCompact_univ).inter_right ho.isClosed_compl
    have localVan : ∀ z ∈ S, ∃ V : SubMulAction ℂˣ (ℝ × ComplexPoint Y),
        z ∈ V ∧ IsOpen (V : Set (ℝ × ComplexPoint Y)) ∧
          ∃ n : ℕ, borelLambda V K ^ n = 0 := by
      rintro ⟨r, y⟩ h
      have hr : r = 0 := h.1.1
      subst r
      have hy : y ∉ MulAction.fixedPoints ℂˣ (ComplexPoint Y) := by
        rw [← hfixed]
        rintro ⟨x, rfl⟩
        exact h.2 (hiU (0, x))
      obtain ⟨V, hv, hv', hzero⟩ := borelNonfixedLocalParameter Y a hact K y hy
      exact ⟨V, hv, hv', 1, by rw [pow_one, hzero]⟩
    obtain ⟨V, hv, hv', N, hn⟩ :=
      borelLambda_nilpotent_near_compact K (ℝ × ComplexPoint Y) S hs localVan
    let W := U ⊓ V
    have cover (z : ℝ × ComplexPoint Y) : z ∈ U ∨ z ∈ V := by
      by_cases hu : z ∈ U
      · exact Or.inl hu
      right
      let t : ℂˣ := Units.mk0 (↑(Real.exp (-z.1)) : ℂ)
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      have ht : (t • z).1 = 0 := by
        change t • z.1 = 0
        rw [hact]
        change Real.log ‖(↑(Real.exp (-z.1)) : ℂ)‖ + z.1 = 0
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.log_exp, neg_add_cancel]
      have hz : t • z ∈ S := by
        refine ⟨⟨ht, Set.mem_univ _⟩, ?_⟩
        intro h
        have hz' : t⁻¹ • t • z ∈ U := U.smul_mem' t⁻¹ h
        rw [inv_smul_smul] at hz'
        exact hu hz'
      have hz' : t⁻¹ • t • z ∈ V := V.smul_mem' t⁻¹ (hv hz)
      rw [inv_smul_smul] at hz'
      exact hz'
    refine ⟨U, V, W, ho, hv', cover, fun _ => Iff.rfl, hiU, ?_, N, hn, ?_⟩
    · exact borelPullback_bijective_of_stageHomotopyEquiv K _ _ he
    · let j : C(W, V) := ⟨fun w => ⟨w.val, w.prop.2⟩, continuous_subtypeVal.subtype_mk _⟩
      have hj : ∀ (t : ℂˣ) (w : W), j (t • w) = t • j w := fun _ _ => rfl
      rw [← borelCohomologyRingPullback_lambda j hj, ← map_pow, hn, map_zero]
  exact ⟨act, ct, hact, hY, hF, hcover⟩

end HodgeAtoms
