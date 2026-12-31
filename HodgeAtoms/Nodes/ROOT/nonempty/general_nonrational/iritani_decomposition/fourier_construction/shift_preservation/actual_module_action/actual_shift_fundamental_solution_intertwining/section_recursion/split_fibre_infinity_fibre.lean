module
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_loop

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass_central
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometricBorelDescendantValuePure
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.pointsAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ

section FibreType

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Transport of a fibre pullback from weight zero is the fibre pullback at that weight. -/
theorem seidelTransport_pullback (k : ℤ) (b : BorelCohomologyRing Y ℂ) :
    seidelTransport k Y (seidelFibrePullback 0 Y b) = seidelFibrePullback k Y b := by
  have hT : ∀ x : SeidelFibreCohomology 0 Y, seidelTransport k Y x =
      seidelTransportHom k Y x :=
    fun x => DFunLike.congr_fun (seidelTransport_toAlgHom k Y) x
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  letI := seidelFibreAction_continuousSMul 0 Y
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hf1 : ∀ (t : Bool → ℂˣ) (y : Y),
      (ContinuousMap.id Y) (@SMul.smul (Bool → ℂˣ) Y
        ((seidelFibreAction k Y).toSMul) t y) =
      @SMul.smul (Bool → ℂˣ) Y ((seidelFibreAction 0 Y).toSMul)
        (seidelTorusShear k t) ((ContinuousMap.id Y) y) := by
    intro t y
    change seidelFibreCharacter k t • y = seidelFibreCharacter 0 (seidelTorusShear k t) • y
    rw [seidelFibreCharacter_zero_shear]
  have hf2 : ∀ (t : Bool → ℂˣ) (y : Y),
      (ContinuousMap.id Y) (@SMul.smul (Bool → ℂˣ) Y
        ((seidelFibreAction 0 Y).toSMul) t y) =
      @SMul.smul (Unit → ℂˣ) Y ((unitTorusAction Y).toSMul)
        ((MonoidHom.pi (fun _ => seidelFibreCharacter 0)) t) ((ContinuousMap.id Y) y) := by
    intro t y
    exact (MulAction.compHom_smul_def (seidelFibreCharacter 0) t y).trans
      (MulAction.compHom_smul_def (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
        ((MonoidHom.pi (fun _ => seidelFibreCharacter 0)) t) y).symm
  have hcomp_hf : ∀ (t : Bool → ℂˣ) (y : Y),
      (ContinuousMap.id Y) ((ContinuousMap.id Y) (@SMul.smul (Bool → ℂˣ) Y
        ((seidelFibreAction k Y).toSMul) t y)) =
      @SMul.smul (Unit → ℂˣ) Y ((unitTorusAction Y).toSMul)
        (((MonoidHom.pi (fun _ => seidelFibreCharacter 0)).comp (seidelTorusShear k)) t)
        ((ContinuousMap.id Y) ((ContinuousMap.id Y) y)) := by
    intro t y
    exact (MulAction.compHom_smul_def (seidelFibreCharacter k) t y).trans
      ((congrArg (fun c => c • y) (seidelFibreCharacter_zero_shear k t).symm).trans
        (MulAction.compHom_smul_def (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (((MonoidHom.pi (fun _ => seidelFibreCharacter 0)).comp (seidelTorusShear k)) t) y).symm)
  have hcomp := (@torusBorelPullback_comp Bool Bool Unit Y Y Y _ _ _ _
    (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) _
    (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y) _
    (unitTorusAction Y)
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    (seidelTorusShear k) (seidelTorusShear_continuous k)
    (MonoidHom.pi (fun _ => seidelFibreCharacter 0))
    (continuous_pi fun _ => seidelFibreCharacter_continuous 0)
    (ContinuousMap.id Y) hf1 (ContinuousMap.id Y) hf2 hcomp_hf).symm
  have hφeq : (MonoidHom.pi (fun _ : Unit => seidelFibreCharacter 0)).comp (seidelTorusShear k) =
      MonoidHom.pi (fun _ : Unit => seidelFibreCharacter k) := by
    apply MonoidHom.ext
    intro t
    funext i
    simp only [MonoidHom.comp_apply, MonoidHom.pi_apply]
    exact seidelFibreCharacter_zero_shear k t
  have hp0 : ∀ (j : ℤ) (b : BorelCohomologyRing Y ℂ),
      seidelFibrePullback j Y b = @borelToTorusPullback Bool Y Y _ _ (seidelFibreAction j Y)
        (seidelFibreAction_continuousSMul j Y) _ _ _ (seidelFibreCharacter j)
        (seidelFibreCharacter_continuous j) (ContinuousMap.id Y)
        (fun t y => MulAction.compHom_smul_def (seidelFibreCharacter j) t y) b :=
    fun j b => rfl
  have heq0 := @borelToTorusPullback_eq Bool Y _ _ (seidelFibreAction 0 Y)
    (seidelFibreAction_continuousSMul 0 Y) Y _ _ _ (seidelFibreCharacter 0)
    (seidelFibreCharacter_continuous 0) (ContinuousMap.id Y)
    (fun t y => MulAction.compHom_smul_def (seidelFibreCharacter 0) t y)
  have heqk := @borelToTorusPullback_eq Bool Y _ _ (seidelFibreAction k Y)
    (seidelFibreAction_continuousSMul k Y) Y _ _ _ (seidelFibreCharacter k)
    (seidelFibreCharacter_continuous k) (ContinuousMap.id Y)
    (fun t y => MulAction.compHom_smul_def (seidelFibreCharacter k) t y)
  rw [hT, seidelTransportHom_def, hp0 0 b, hp0 k b, heq0, heqk, AlgHom.comp_apply,
    AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp]
  simp only [hφeq, ContinuousMap.id_comp]

/-- Every class of a fibre is a finite sum of powers of the loop parameter times
pullbacks of classes of the base. -/
theorem seidelFibre_decomp (k : ℤ) (z : SeidelFibreCohomology k Y) :
    ∃ (s : Finset ℕ) (b : ℕ → BorelCohomologyRing Y ℂ),
      z = ∑ i ∈ s, (seidelFibreLoopParameter k Y) ^ i * seidelFibrePullback k Y (b i) := by
  classical
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  obtain ⟨p, hp⟩ := (seidelFibreFromLoop_zero_bijective Y).surjective
    ((seidelTransport k Y).symm z)
  refine ⟨Finset.range (p.natDegree + 1), fun i => p.coeff i, ?_⟩
  have hz : z = seidelTransport k Y (seidelFibreFromLoop 0 Y p) := by
    rw [hp]
    exact (AlgEquiv.apply_symm_apply _ z).symm
  rw [hz, seidelFibreFromLoop_apply, Polynomial.eval₂_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change seidelTransport k Y (seidelFibrePullback 0 Y (p.coeff i) *
      (seidelFibreLoopParameter 0 Y) ^ i) =
    (seidelFibreLoopParameter k Y) ^ i * seidelFibrePullback k Y (p.coeff i)
  have hcent : ∀ (x : SeidelFibreCohomology k Y) (i : ℕ),
      x * (seidelFibreLoopParameter k Y) ^ i = (seidelFibreLoopParameter k Y) ^ i * x := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih =>
      have hc : x * seidelFibreLoopParameter k Y = seidelFibreLoopParameter k Y * x := by
        rw [seidelFibreLoopParameter_def]
        exact torusBorelCharacterClass_central Bool Y _ _ x
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc, ← pow_succ]
  rw [map_mul, map_pow, seidelTransport_pullback, seidelTransport_loopParameter]
  exact hcent _ i

/-- The fibre pullback of a class supported in one integer degree lies in the piece
of that degree of the fibre grading. -/
theorem seidelFibrePullback_piece_of_support (x : BorelCohomologyRing Y ℂ) (D0 : ℤ)
    (hx : ∀ q : ℕ, ((q : ℕ) : ℤ) ≠ D0 → x q = 0) :
    seidelFibrePullback 0 Y x ∈ (seidelFibreGrading 0 Y).piece D0 := by
  by_cases hD : 0 ≤ D0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, ((n : ℕ) : ℤ) = D0 := ⟨D0.toNat, Int.toNat_of_nonneg hD⟩
    have hxn : ∀ q : ℕ, q ≠ n → x q = 0 := by
      intro q hq
      apply hx q
      exact_mod_cast hq
    have hC : Polynomial.C x ∈ (borelLoopIntegerGrading (R := ℂ) Y).piece ((n : ℕ) : ℤ) := by
      rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff]
      intro j q hne
      rcases j with _ | j
      · rw [Polynomial.coeff_C_zero]
        apply hxn q
        intro hq
        apply hne
        rw [hq]
        simp
      · rw [Polynomial.coeff_C_succ]
        simp
    have h : seidelFibreFromLoop 0 Y (Polynomial.C x) ∈
        (seidelFibreGrading 0 Y).piece ((n : ℕ) : ℤ) :=
      seidelFibreFromLoop_degree 0 Y ((n : ℕ) : ℤ) hC
    rw [seidelFibreFromLoop_apply, Polynomial.eval₂_C] at h
    exact h
  · have hx0 : x = 0 := by
      apply DirectSum.ext
      intro q
      rw [hx q (by
        have h1 : (0 : ℤ) ≤ ((q : ℕ) : ℤ) := Int.natCast_nonneg q
        omega)]
      rfl
    rw [hx0, map_zero]
    exact zero_mem _

end FibreType


section BPrimeHomog

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The class dual (for `B`) to a descendant correlator is supported in the single
degree forced by the degree equation of the descendant values. -/
theorem seidelBPrime_homogeneous (action : IsRankOneTorusAction Y) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ {J : Type} (cls : J → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (deg : J → ℕ),
      (∀ j q, q ≠ deg j → cls j q = 0) →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
        (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (nb : ℕ),
        (∀ q, q ≠ nb → b q = 0) → ∀ (w : List J) (q : ℕ),
        ((q : ℕ) : ℤ) ≠ (nb : ℤ) + ((w.map deg).sum : ℤ) - novikovCurveDegree Y d -
          2 * ((w.length + 2 : ℕ) : ℤ) + 6 →
        (B.symm (cor d 0 (b :: w.map cls))) q = 0 := by
  classical
  intro B cor hin J cls deg hdeg d b nb hb w q hq
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  by_contra hne
  set b' := B.symm (cor d 0 (b :: w.map cls)) with hb'def
  set bq : BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
    DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n)) q (b' q)
    with hbqdef
  have hbqne : bq ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg (fun x : BorelCohomologyRing (ComplexPoint Y.over) ℂ => x q) h0
    simp only [hbqdef, DirectSum.of_eq_same] at h1
    exact h1
  have hBne : B bq ≠ 0 := by
    intro h0
    apply hbqne
    have h2 : bq = B.symm (B bq) := (B.symm_apply_apply bq).symm
    rw [h2, h0, map_zero]
  obtain ⟨t, ht⟩ : ∃ t : BorelCohomologyRing (ComplexPoint Y.over) ℂ, B bq t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hBne (LinearMap.ext fun t => by rw [hcon t]; rfl)
  obtain ⟨s', t', ht'hom, ht'ne⟩ : ∃ (s' : ℕ)
      (t' : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      (∀ k, k ≠ s' → t' k = 0) ∧ B bq t' ≠ 0 := by
    revert ht
    induction t using DirectSum.induction_on with
    | zero =>
      intro ht
      exact absurd (map_zero (B bq)) ht
    | of s' x =>
      intro ht
      exact ⟨s', DirectSum.of _ s' x, fun k hk => DirectSum.of_eq_of_ne _ _ _ hk, ht⟩
    | add t₁ t₂ ih₁ ih₂ =>
      intro ht
      rw [map_add] at ht
      by_cases h1 : B bq t₁ ≠ 0
      · exact ih₁ h1
      · push_neg at h1
        refine ih₂ fun h0 => ht ?_
        rw [h1, h0, add_zero]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (B bq t').coeff r ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact ht'ne (Polynomial.ext fun r => by rw [hcon r, Polynomial.coeff_zero])
  have hone : ∀ k : ℕ, k ≠ 0 → (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) k = 0 := by
    intro k hk
    rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hk]
  have hins_of : ∀ (s : ℕ)
      (xs : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) s))
      (i : Fin 3) (k : ℕ),
      (![DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n))
        s xs, t', 1] i) k ≠ 0 → k = ![s, s', 0] i := by
    intro s xs i k hk
    fin_cases i
    · change (DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Y.over) n)) s xs) k ≠ 0 at hk
      change k = s
      by_contra hne
      exact hk (DirectSum.of_eq_of_ne _ _ _ hne)
    · change t' k ≠ 0 at hk
      change k = s'
      by_contra hne
      exact hk (ht'hom k hne)
    · change (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) k ≠ 0 at hk
      change k = 0
      by_contra hne
      exact hk (hone k hne)
  have hsumB : ∀ s : ℕ, (∑ i : Fin 3, ((![s, s', 0] i : ℤ) + 2 * (((fun _ => (0 : ℕ)) i : ℤ)))) =
      ((s : ℕ) : ℤ) + ((s' : ℕ) : ℤ) := by
    intro s
    simp [Fin.sum_univ_three]
  have hvalB : ∀ (s : ℕ) (xs : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) s)),
      IsGeometricBorelDescendantValue Y 3 0
        ![DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n))
          s xs, t', 1] (fun _ => 0)
        (B (DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n))
          s xs) t') :=
    fun s xs => hin.1 _ t'
  have hEqB : 2 * (r : ℤ) = ((q : ℕ) : ℤ) + ((s' : ℕ) : ℤ) -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) - novikovCurveDegree Y 0 := by
    by_contra hne
    refine hr (geometricBorelDescendantValue_coeff_eq_zero_of_ne Y 0 ![q, s', 0] (fun _ => 0) _
      (hvalB q (b' q)) (hins_of q (b' q)) r ?_)
    rw [hsumB q]
    intro hcon
    exact hne (by push_cast at hcon; linarith)
  have hcoeff : ∀ x : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      (B x t').coeff r = (B (DirectSum.of
        (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) n)) q (x q)) t').coeff r := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of s xs =>
      by_cases hs : s = q
      · subst hs
        simp only [DirectSum.of_eq_same]
      · have hcomp0 : DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) n)) q
            ((DirectSum.of (fun n => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint Y.over) n)) s xs) q) = 0 := by
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hs)]
          exact map_zero _
        rw [hcomp0]
        simp only [map_zero, LinearMap.zero_apply, Polynomial.coeff_zero]
        refine geometricBorelDescendantValue_coeff_eq_zero_of_ne Y 0 ![s, s', 0] (fun _ => 0) _
          (hvalB s xs) (hins_of s xs) r ?_
        rw [hsumB s]
        intro hcon
        have hsq : ((s : ℕ) : ℤ) ≠ ((q : ℕ) : ℤ) := by exact_mod_cast hs
        push_cast at hcon
        omega
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, Polynomial.coeff_add, DirectSum.add_apply]
      rw [hx, hy]
  have hBB : B b' t' = cor d 0 (b :: w.map cls) t' := by
    have h1 : B b' = cor d 0 (b :: w.map cls) := B.apply_symm_apply _
    rw [h1]
  set marks : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    (b :: w.map cls) ++ [t'] with hmarksdef
  set deglist : List ℕ := nb :: w.map deg ++ [s'] with hdegdef
  have hml : marks.length = w.length + 2 := by
    simp only [hmarksdef, List.length_append, List.length_cons, List.length_map, List.length_nil]
  have hlen : deglist.length = marks.length := by
    simp only [hdegdef, hml, List.length_cons, List.length_append, List.length_map,
      List.length_nil]
  set e : Fin marks.length → ℕ := fun i => deglist[i.val]'(by rw [hlen]; exact i.isLt) with hedef
  have hinsC : ∀ (i : Fin marks.length) (k : ℕ), (marks.get i) k ≠ 0 → k = e i := by
    intro i k hk
    simp only [List.get_eq_getElem] at hk
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi] at hk ⊢
      change (marks[0]'(by omega)) k ≠ 0 at hk
      change k = deglist[0]'(by omega)
      have hm0 : marks[0]'(by omega) = b := by
        simp only [hmarksdef,
          List.getElem_append_left (show 0 < (b :: w.map cls).length by simp),
          List.getElem_cons_zero]
      have hd0 : deglist[0]'(by omega) = nb := by
        simp only [hdegdef]
        rfl
      rw [hm0] at hk
      rw [hd0]
      by_contra hne
      exact hk (hb k hne)
    · by_cases hlast : i.val = w.length + 1
      · have hi : i = ⟨w.length + 1, by omega⟩ := Fin.ext hlast
        rw [hi] at hk ⊢
        change (marks[w.length + 1]'(by omega)) k ≠ 0 at hk
        change k = deglist[w.length + 1]'(by omega)
        have hmt : marks[w.length + 1]'(by omega) = t' := by
          simp only [hmarksdef,
            List.getElem_append_right (show (b :: w.map cls).length ≤ w.length + 1 by simp),
            List.length_cons, List.length_map, Nat.sub_self, List.getElem_cons_zero]
        have hdt : deglist[w.length + 1]'(by omega) = s' := by
          show ((w.map deg) ++ [s'])[w.length]'(by simp) = s'
          rw [List.getElem_append_right (show (w.map deg).length ≤ w.length by simp)]
          simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero]
        rw [hmt] at hk
        rw [hdt]
        by_contra hne
        exact hk (ht'hom k hne)
      · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
        have hi : i = ⟨i' + 1, by omega⟩ := Fin.ext hi'
        rw [hi] at hk ⊢
        change (marks[i' + 1]'(by omega)) k ≠ 0 at hk
        change k = deglist[i' + 1]'(by omega)
        have hple : i' < w.length := by omega
        have hm1 : marks[i' + 1]'(by omega) = cls (w[i']'hple) := by
          simp only [hmarksdef,
            List.getElem_append_left (show i' + 1 < (b :: w.map cls).length by
              simp only [List.length_cons, List.length_map]; omega),
            List.getElem_cons_succ, List.getElem_map] <;> omega
        have hd1 : deglist[i' + 1]'(by omega) = deg (w[i']'hple) := by
          show ((w.map deg) ++ [s'])[i']'(by
            simp only [List.length_append, List.length_map, List.length_singleton]; omega) =
            deg (w[i']'hple)
          rw [List.getElem_append_left (show i' < (w.map deg).length by
            simp only [List.length_map]; exact hple), List.getElem_map]
        rw [hm1] at hk
        rw [hd1]
        by_contra hne
        exact hk (hdeg (w[i']'hple) k hne)
  have hψ0 : ∀ i : Fin marks.length,
      (fun i => if i.val = (b :: w.map cls).length then (0 : ℕ) else 0) i = 0 :=
    fun i => by by_cases h : i.val = (b :: w.map cls).length <;> simp [h]
  have hsumC : (∑ i : Fin marks.length, ((e i : ℤ) +
        2 * (((fun i => if i.val = (b :: w.map cls).length then (0 : ℕ) else 0) i : ℤ)))) =
      (nb : ℤ) + ((w.map deg).sum : ℤ) + ((s' : ℕ) : ℤ) := by
    have step1 : (∑ i : Fin marks.length, ((e i : ℤ) +
        2 * (((fun i => if i.val = (b :: w.map cls).length then (0 : ℕ) else 0) i : ℤ)))) =
        ∑ i : Fin marks.length, (e i : ℤ) :=
      Finset.sum_congr rfl fun i _ => by rw [hψ0 i]; simp
    rw [step1, ← Nat.cast_sum]
    have hsum : (∑ i : Fin marks.length, e i) = nb + (w.map deg).sum + s' := by
      have hofn : List.ofFn e = deglist := by
        refine List.ext_getElem ?_ ?_
        · rw [List.length_ofFn]
          exact hlen.symm
        · intro i h1 h2
          simp only [List.getElem_ofFn, hedef]
      rw [← Fin.sum_ofFn, hofn]
      simp only [hdegdef, List.sum_cons, List.sum_append, List.sum_cons, List.sum_nil,
        add_zero, Nat.add_assoc]
    rw [hsum]
    push_cast
    ring
  have hvalC := hin.2 d 0 (b :: w.map cls) t'
  have hEqC : 2 * (r : ℤ) = (nb : ℤ) + ((w.map deg).sum : ℤ) + ((s' : ℕ) : ℤ) -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) - novikovCurveDegree Y d -
      2 * ((marks.length : ℕ) : ℤ) + 6 := by
    by_contra hne
    have h0 := geometricBorelDescendantValue_coeff_eq_zero_of_ne Y d e _ _ hvalC hinsC r
      (by rw [hsumC]; exact hne)
    exact hr ((hcoeff b').symm.trans ((congrArg (fun p => p.coeff r) hBB).trans h0))
  have hd0 : novikovCurveDegree Y 0 = 0 := map_zero _
  rw [hd0] at hEqB
  rw [hml] at hEqC
  exact hq (by linarith)

end BPrimeHomog

end HodgeAtoms
