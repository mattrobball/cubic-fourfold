module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.Embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.loop_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.constant.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection_algebra
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.bulk_class_homogeneous
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped DirectSum Classical MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

open EquivariantConnection

theorem novikovLoopCoordinate_constant {A H I : Type*}
    [CommRing A] [Ring H] [Module A H] [Fintype I] (φ : Module.Basis I A H) (x : H) :
    ((Polynomial.C x).support.sum fun n => ∑ i, Finsupp.single (i,n)
      (φ.repr ((Polynomial.C x).coeff n) i)) =
      (φ.repr x).mapDomain (fun i => (i, (0 : ℕ))) := by
  ext ⟨j,k⟩
  rw [novikovLoopCoordinate]
  cases k with
  | zero =>
    rw [Polynomial.coeff_C_zero]
    exact (Finsupp.mapDomain_apply_of_injective
      (show Function.Injective (fun l : I => (l, (0 : ℕ))) from fun _ _ h => congrArg Prod.fst h) _ _).symm
  | succ k =>
    rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _), map_zero,
      Finsupp.mapDomain_of_notMem_range]
    · rfl
    · simp

theorem gradedStar_novikovLoopAction {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    [DirectSum.GRing M] {J D I : Type} [Fintype I] [LinearOrder J] [AddCommMonoid D]
    [Finset.HasAntidiagonal D] {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (φ : Module.Basis I A (DirectSum ℕ M))
    (B : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (o : J → Bool) (bulk : J → DirectSum ℕ M)
    (cor : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (a : DirectSum ℕ M) (F : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M))
    (T : D → (J →₀ ℕ) → DirectSum ℕ M →ₗ[A] DirectSum ℕ M)
    (hT : ∀ d m x, T d m x = gradedProductCoefficient B o bulk cor false a x d m)
    (e : D) (n : J →₀ ℕ) (hn : ∀ j, o j = true → n j ≤ 1) (c : A) :
    let read (g : Polynomial (DirectSum ℕ M)) := g.support.sum fun k =>
      ∑ i, Finsupp.single (i,k) (φ.repr (g.coeff k) i)
    read (Polynomial.X * (c • F e n) + gradedStar B o bulk cor false a F e n) =
      (read (F e n)).sum (fun t x => Finsupp.single (t.1, t.2+1) (c*x)) +
        ∑ u ∈ Finset.antidiagonal e, ∑ v ∈ Finset.antidiagonal n,
          mergeSign o v.1 v.2 • (read (F u.1 v.1)).sum fun t x =>
            (φ.repr (gradedProductCoefficient B o bulk cor false a (φ t.1) u.2 v.2)).sum
              fun j b => Finsupp.single (j,t.2) (x*b) := by
  have hsquare : TauCeti.OddSquarefree (parity o) n := by
    rw [TauCeti.oddSquarefree_iff]
    intro j hj
    exact hn j (by simpa [parity_apply] using hj)
  have hl := novikovLoopAction φ F (mergeSign o) T e n c
  simp only [hT] at hl
  simp only [gradedStar, hsquare, ite_true, Bool.false_eq_true, ite_false, pow_zero, mul_one]
  exact hl

theorem gradedStar_read_constant {M : ℕ → Type} [∀ k, AddCommGroup (M k)]
    [DirectSum.GRing M] {J D I : Type} [Fintype I] [LinearOrder J] [AddCommMonoid D]
    [Finset.HasAntidiagonal D] {A : Type} [CommRing A] [Algebra ℚ A] [Module A (DirectSum ℕ M)]
    (φ : Module.Basis I A (DirectSum ℕ M))
    (B : DirectSum ℕ M ≃ₗ[A] Module.Dual A (DirectSum ℕ M))
    (o : J → Bool) (bulk : J → DirectSum ℕ M)
    (cor : D → ℕ → List (DirectSum ℕ M) → Module.Dual A (DirectSum ℕ M))
    (a : DirectSum ℕ M) (F : D → (J →₀ ℕ) → Polynomial (DirectSum ℕ M))
    (x : DirectSum ℕ M) (hF : ∀ e n, F e n = if e = 0 ∧ n = 0 then Polynomial.C x else 0)
    (d : D) (m : J →₀ ℕ) :
    let read (g : Polynomial (DirectSum ℕ M)) := g.support.sum fun k =>
      ∑ i, Finsupp.single (i,k) (φ.repr (g.coeff k) i)
    read (gradedStar B o bulk cor false a F d m) =
      (φ.repr (gradedProductCoefficient B o bulk cor false a x d m)).mapDomain
        (fun i => (i, (0 : ℕ))) := by
  intro read
  have hh : F = fun e n => if e = 0 ∧ n = 0 then Polynomial.C x else 0 :=
    funext fun e => funext (hF e)
  rw [hh, gradedStar_constant B o bulk cor a x d m]
  exact novikovLoopCoordinate_constant φ _

theorem equivariantNovikovFamily_of_columns
    (W : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over]
    [MulAction ℂˣ (ComplexPoint W.over)] [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (ω : AmpleRealDivisorClass W.scheme) {L : ℕ} (degree : Fin (L+1) → ℕ) :
      let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0),
      let D := ↥(effectiveNumericalCurveClasses W.structureMap)
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
      let Idx := {a : ℕ // 0 < a}
      let bulk := equivariantBulkClass W φ
      let bulkOdd := equivariantBulkOdd degree
      let basisOdd (j : Fin (L + 1)) : Bool := decide (Odd (degree j))
      let famToFinsupp (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
          (d : D) (m : Idx →₀ ℕ) : (Fin (L + 1) × ℕ) →₀ Polynomial ℂ :=
        (f d m).support.sum fun k =>
          ∑ j : Fin (L + 1), Finsupp.single (j, k) (φ.repr ((f d m).coeff k) j)
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing correlator →
        let MapplyFam (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
            (d : D) (m : Idx →₀ ℕ) (i : ℤ) : H :=
          fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
            (famToFinsupp f) d m i
        ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2),
          let ξH : H :=
            DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
          let char := equivariantDegreeTwoCharacter W ξ
          let prod := fun a => gradedProductCoefficient pairing bulkOdd bulk correlator false ξH (φ a)
          (∀ (a : Fin (L+1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r+1) =
              fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
                (fun e n => (φ.repr (prod a e n)).mapDomain (fun j => (j,0))) d m (-(r : ℤ)) -
              ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r) →
          (∀ (f : Family (ComplexPoint W.over) D Idx) (d : D) (m : Idx →₀ ℕ) (i : ℤ),
            MapplyFam (EquivariantConnection.nablaQ pairing (equivariantBulkDegree degree)
              (fun j => bulk j (equivariantBulkDegree degree j)) correlator ξ char f) d m (i+1) =
              char d • MapplyFam f d m i + ξH * MapplyFam f d m (i+1)) ∧
          (∀ (a : Fin (L + 1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            let constFam : EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
              fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ a) else 0
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r + 1) =
              MapplyFam (EquivariantConnection.star pairing (equivariantBulkDegree degree)
                (fun t => bulk t (equivariantBulkDegree degree t)) correlator 2 ξ constFam)
                d m (-(r : ℤ)) -
                ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro φ hhomog D
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  intro Idx bulk bulkOdd basisOdd read B cor hIn Mapp ξ ξH char prod hcol
  let deg := equivariantBulkDegree degree
  let E : D →+ Polynomial ℂ := {
    toFun := fun d => Polynomial.C (char d)
    map_zero' := by simp [char, equivariantDegreeTwoCharacter_apply]
    map_add' := by
      intro x y
      simp only [char, equivariantDegreeTwoCharacter_apply]
      rw [← map_add]
      exact congrArg Polynomial.C (map_add _ x.val y.val) }
  have hc (d : D) (x : H) : E d • x = char d • x := by
    change Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
      (Polynomial.C (char d)) * x = _
    rw [Polynomial.aeval_C, Algebra.smul_def]
  let U : H →ₗ[Polynomial ℂ] H := {
    toFun := fun x => ξH * x
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := by
      intro a x
      change ξH * (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) a * x) =
        Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) a * (ξH * x)
      rw [← mul_assoc, ← mul_assoc, (borelLambda_aeval_commute _ a ξH).eq] }
  let S := fun a d m => φ.repr (prod a d m)
  have he : (fun j => decide (Odd (deg j))) = bulkOdd :=
    funext fun j => (equivariantBulkOdd_apply degree j).symm
  let M := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)
  have hb : (fun j => DirectSum.of M (deg j) (bulk j (deg j))) = bulk := by
    funext j
    refine DFinsupp.ext fun k => ?_
    by_cases h : k = deg j
    · subst k; exact DirectSum.of_eq_same _ _
    exact (DirectSum.of_eq_of_ne (β := M) _ _ _ h).trans
      (equivariantBulkClass_homogeneous W φ degree hhomog j k h).symm
  have starEq (f : Family (ComplexPoint W.over) D Idx) :
      EquivariantConnection.star B deg (fun j => bulk j (deg j)) cor 2 ξ f =
        gradedStar B bulkOdd bulk cor false ξH f := by
    unfold EquivariantConnection.star
    rw [he, hb]
    rfl
  constructor
  · intro F d m i
    rw [← hc]
    refine fundamentalSolutionTangentCoefficient_connection B bulk bulkOdd cor φ basisOdd E U S
      (fun a e n _ r => by rw [hc]; exact hcol a e n r) (read F) (read (EquivariantConnection.nablaQ B deg (fun j => bulk j (deg j)) cor ξ char F)) ?_ d m i
    intro e n hn
    obtain ⟨T,hT⟩ := borelProductCoefficient_linear W B cor hIn bulkOdd bulk false ξH
    have hl := gradedStar_novikovLoopAction φ B bulkOdd bulk cor ξH F T hT e n hn (E e)
    have hsF : E e • F e n = char e • F e n := by
      ext k
      rw [Polynomial.coeff_smul, Polynomial.coeff_smul, hc]
    rw [hsF] at hl
    unfold EquivariantConnection.nablaQ
    rw [starEq]
    exact hl
  · intro a d m r constFam
    have hread : read (EquivariantConnection.star B deg (fun j => bulk j (deg j)) cor 2 ξ constFam) =
        fun e n => (S a e n).mapDomain (fun j => (j,0)) := by
      rw [starEq]
      funext e n
      refine gradedStar_read_constant φ B bulkOdd bulk cor ξH constFam (φ a) ?_ e n
      intro u v
      dsimp only [constFam]
      split <;> rename_i hh <;> simp [hh]
    dsimp only [Mapp]
    rw [hread]
    exact hcol a d m r


theorem equivariantNovikovOperator_of_columns :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
        [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
        (g : degenerationGeometry X.over I
          ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
            projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
        (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) {L : ℕ}
        (degree : Fin (L + 1) → ℕ),
      let W := masterEquivariantTarget X I
      letI := masterTargetModObj g
      letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
      letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      ∀ (φ : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H)
        (hunit : φ 0 = 1) (hhomog : ∀ j k, k ≠ degree j → (φ j) k = 0),
      let QDM := masterEquivariantQuantumDModule X I g ω degree φ hunit hhomog
      let M₀ := QDM.1
      have hM₀ : M₀ = equivariantQuantumDModuleCarrier W ω degree := by
        dsimp only [M₀, QDM, masterEquivariantQuantumDModule, equivariantQuantumDModule]
      let nablaQ := QDM.2.2.2.1
      let D := ↥(effectiveNumericalCurveClasses W.structureMap)
      letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
      let Idx := {a : ℕ // 0 < a}
      let bulk := equivariantBulkClass W φ
      let bulkOdd := equivariantBulkOdd degree
      let basisOdd (j : Fin (L + 1)) : Bool := decide (Odd (degree j))
      let famToFinsupp (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
          (d : D) (m : Idx →₀ ℕ) : (Fin (L + 1) × ℕ) →₀ Polynomial ℂ :=
        (f d m).support.sum fun k =>
          ∑ j : Fin (L + 1), Finsupp.single (j, k) (φ.repr ((f d m).coeff k) j)
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing correlator →
        let MapplyFam (f : EquivariantConnection.Family (ComplexPoint W.over) D Idx)
            (d : D) (m : Idx →₀ ℕ) (i : ℤ) : H :=
          fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
            (famToFinsupp f) d m i
        let Mapply (f : M₀) (d : D) (m : Idx →₀ ℕ) (i : ℤ) : H :=
          MapplyFam (equivariantQuantumDModuleCoeff W ω degree (hM₀ ▸ f)) d m i
        ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2),
          let ξH : H :=
            DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2 ξ
          let char := equivariantDegreeTwoCharacter W ξ
          let prod := fun a => gradedProductCoefficient pairing bulkOdd bulk correlator false ξH (φ a)
          (∀ (a : Fin (L+1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r+1) =
              fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator φ basisOdd
                (fun e n => (φ.repr (prod a e n)).mapDomain (fun j => (j,0))) d m (-(r : ℤ)) -
              ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r) →
          (∀ (f : M₀) (d : D) (m : Idx →₀ ℕ) (i : ℤ),
            Mapply (nablaQ ξ f) d m (i + 1) =
              char d • Mapply f d m i + ξH * Mapply f d m (i + 1)) ∧
          (∀ (a : Fin (L + 1)) (d : D) (m : Idx →₀ ℕ) (r : ℕ),
            let constFam : EquivariantConnection.Family (ComplexPoint W.over) D Idx :=
              fun d' m' => if d' = 0 ∧ m' = 0 then Polynomial.C (φ a) else 0
            char d • genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m (r + 1) =
              MapplyFam (EquivariantConnection.star pairing (equivariantBulkDegree degree)
                (fun t => bulk t (equivariantBulkDegree degree t)) correlator 2 ξ constFam)
                d m (-(r : ℤ)) -
                ξH * genusZeroFundamentalSolution pairing bulk bulkOdd correlator (φ a) (basisOdd a) d m r) := by
  intro X I hI hs g ω L degree W
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro φ hunit hhomog QDM M₀ hM₀ nabla D
  letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  intro Idx bulk bulkOdd basisOdd read B cor hIn Mapp Mf ξ ξH char prod hcol
  let deg := equivariantBulkDegree degree
  have h := equivariantNovikovFamily_of_columns W ω degree φ hhomog B cor hIn ξ hcol
  refine ⟨?_,h.2⟩
  intro f d m i
  let F := equivariantQuantumDModuleCoeff W ω degree f
  have hop : equivariantQuantumDModuleCoeff W ω degree (nabla ξ f) =
      EquivariantConnection.nablaQ B deg (fun j => bulk j (deg j)) cor ξ char F := by
    have h := masterEquivariantQuantumDModule_nablaQ_coeff X I g ω degree φ hunit hhomog ξ f
    rw [equivariantQuantumConnectionFormulas_nablaQ] at h
    let R := (geometricBorelFundamentalSolutionRealization W (masterTarget_action_coordinates g)).2
    obtain ⟨hB,hC⟩ := geometricBorelFundamentalSolutionInputs_unique W
      (masterTarget_action_coordinates g) B R.choose cor R.choose_spec.choose hIn
        R.choose_spec.choose_spec
    rw [hB,hC]
    exact h
  have ht (x : M₀) : (hM₀ ▸ x : equivariantQuantumDModuleCarrier W ω degree) = x := by
    rfl
  dsimp only [Mf]
  rw [ht, ht, hop]
  exact h.1 F d m i

end HodgeAtoms
