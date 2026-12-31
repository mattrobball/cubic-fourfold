module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_equivariant_trr_bridge
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.reindex
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.section_transport
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.change.equivariant_product_coefficient.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.nablaFamily
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

/-- On the master blowup, the bulk quantum differential equation in direction `a : Fin N ×ₗ ℕ`
holds for every constant basis section: the product of the bulk class at `a` with the basis
section `i` is a polynomial family without the loop variable, of weight
`degree i + 2 - theta a`. -/
theorem masterConstantSections_bulk_qde
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme) (N : ℕ) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let A := Polynomial ℂ
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let D := effectiveNumericalCurveClasses W.structureMap
    letI : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
    let J := Fin N ×ₗ ℕ
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H),
        GeometricBorelFundamentalSolutionInputs W B cor →
        let bulk (c : J) : H := ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1
        let odd (c : J) : Bool := decide (degree (ofLex c).1 % 2 = 1)
        let basisOdd (c : Fin N) : Bool := decide (degree c % 2 = 1)
        let theta (c : J) : ℤ := 2 - (degree (ofLex c).1 : ℤ) - 2 * ((ofLex c).2 : ℤ)
        ∀ a : J,
          ∃ q : Fin N → D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A),
            (∀ i d m u, q i d m u ≠ 0 → u.2 = 0) ∧
            (∀ i, FourierPositiveInputWeight (novikovCurveDegree W) theta degree
              (degree i + 2 - theta a) (q i)) ∧
            ∀ (i : Fin N) (d : D) (m : J →₀ ℕ) (j : ℕ),
              (((fourierLeftBulkCoefficient
                  (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m : ℤ) : A) •
                genusZeroFundamentalSolution B bulk odd cor (b i) (basisOdd i)
                  d (m + Finsupp.single a 1) (j + 1)) =
              fundamentalSolutionTangentCoefficient B bulk odd cor b basisOdd (q i) d m
                (-(j : ℤ)) := by
  dsimp only
  intro b degree hdeg B cor hgeo a
  let W := masterEquivariantTarget X I
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let A := Polynomial ℂ
  let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let D := effectiveNumericalCurveClasses W.structureMap
  let : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal W.structureMap ω
  let J := Fin N ×ₗ ℕ
  let bulk (c : J) : H := ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1
  let odd (c : J) : Bool := decide (degree (ofLex c).1 % 2 = 1)
  let basisOdd (c : Fin N) : Bool := decide (degree c % 2 = 1)
  let thetaJ (c : J) : ℤ := 2 - (degree (ofLex c).1 : ℤ) - 2 * ((ofLex c).2 : ℤ)
  let Idx := {c : ℕ // 0 < c}
  have hNpos : 0 < N := Fin.pos (ofLex a).1
  let L0 : ℕ := N - 1
  let equ : Fin (L0 + 1) ≃ Fin N := finCongr (Nat.sub_add_cancel hNpos)
  let degree' : Fin (L0 + 1) → ℕ := fun j => degree (equ j)
  let φ : Module.Basis (Fin (L0 + 1)) A H := b.reindex equ.symm
  have hφapply : ∀ j : Fin (L0 + 1), φ j = b (equ j) := by
    intro j
    rw [show φ j = (b.reindex equ.symm) j from rfl, Module.Basis.reindex_apply,
      Equiv.symm_symm]
  have hhomogφ : ∀ j k, k ≠ degree' j → (φ j) k = 0 := by
    intro j k hk
    rw [hφapply j]
    exact hdeg (equ j) k hk
  have hbW : ∀ t : Fin (L0 + 1),
      ∃ x : (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) (degree' t) : Type),
        φ t = DirectSum.of (fun r : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) r : Type)) (degree' t) x := by
    intro t
    refine ⟨φ t (degree' t), ?_⟩
    ext k
    by_cases hk : k = degree' t
    · subst hk; simp
    · rw [hhomogφ t k hk, DirectSum.of_eq_of_ne
        (β := fun r : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) r : Type))
        (degree' t) k (φ t (degree' t)) hk]
  let canonicalIdx : Fin (L0 + 1) × ℕ → Idx := fun q =>
    ⟨q.2 * (L0 + 1) + q.1.val + 1, Nat.succ_pos _⟩
  let idxEquiv : J ≃ Idx :=
    { toFun := fun j => canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2)
      invFun := fun c => toLex (equ (equivariantBulkIndex L0 c).1, (equivariantBulkIndex L0 c).2)
      left_inv := by
        intro j
        change toLex (equ (equivariantBulkIndex L0
            (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).1,
          (equivariantBulkIndex L0
            (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).2) = j
        rw [equivariantBulkIndex_canonical L0 (equ.symm (ofLex j).1, (ofLex j).2)]
        simp
      right_inv := by
        intro c
        change canonicalIdx (equ.symm (equ (equivariantBulkIndex L0 c).1),
          (equivariantBulkIndex L0 c).2) = c
        rw [Equiv.symm_apply_apply]
        exact equivariantBulkIndex_canonical_left L0 c }
  have hidx_apply : ∀ j : J, idxEquiv j =
      canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2) := fun _ => rfl
  let bulkSrc : Idx → H := fun c => equivariantBulkClass W φ c
  let thetaI : Idx → ℤ := fun c => 2 - (equivariantBulkDegree degree' c : ℤ)
  have htheta : ∀ j : J, thetaI (idxEquiv j) = thetaJ j := by
    intro j
    rw [hidx_apply j]
    dsimp only [thetaI, thetaJ, canonicalIdx, equivariantBulkDegree, degree']
    rw [equivariantBulkIndex_canonical L0 (equ.symm (ofLex j).1, (ofLex j).2)]
    dsimp only
    rw [Equiv.apply_symm_apply]
    push_cast
    ring
  have hbulk : ∀ j : J, bulkSrc (idxEquiv j) = bulk j := by
    intro j
    change borelLambda (ComplexPoint W.over) ℂ ^
        (equivariantBulkIndex L0 (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).2 *
        φ ((equivariantBulkIndex L0 (canonicalIdx (equ.symm (ofLex j).1, (ofLex j).2))).1) =
      ((Polynomial.X : A) ^ (ofLex j).2) • b (ofLex j).1
    rw [equivariantBulkIndex_canonical L0 (equ.symm (ofLex j).1, (ofLex j).2)]
    dsimp only
    rw [hφapply, Equiv.apply_symm_apply]
    change (borelLambda (ComplexPoint W.over) ℂ) ^ (ofLex j).2 * b (ofLex j).1 =
      Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)
        ((Polynomial.X : A) ^ (ofLex j).2) * b (ofLex j).1
    rw [map_pow, Polynomial.aeval_X]
  let oddI : Idx → Bool := equivariantBulkOdd degree'
  let oddJ : J → Bool := fun c => decide (Odd (thetaJ c))
  have odd_shift : ∀ (d : ℕ) (k : ℤ), Odd (2 - (d : ℤ) - 2 * k) ↔ Odd d := by
    intro d k
    rw [← Int.odd_natCast d]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨-t - k, by omega⟩
    · rintro ⟨t, ht⟩; exact ⟨-t - k, by omega⟩
  have hdecide : ∀ {p q : Prop} [Decidable p] [Decidable q], (p ↔ q) → decide p = decide q := by
    intro p q _ _ hpq
    by_cases hp : p
    · simp [hp, hpq.mp hp]
    · have hq : ¬ q := fun h => hp (hpq.mpr h)
      simp [hp, hq]
  have decide_odd_eq : ∀ (d : ℕ) [Decidable (Odd d)] [Decidable (d % 2 = 1)],
      decide (Odd d) = decide (d % 2 = 1) := fun d _ _ => hdecide Nat.odd_iff
  have hoddI : ∀ j : Idx, oddI j = decide (Odd (thetaI j)) := by
    intro j
    dsimp only [oddI, thetaI]
    rw [equivariantBulkOdd_apply]
    have h := hdecide (odd_shift (equivariantBulkDegree degree' j) 0)
    simpa using h.symm
  have hoddI_fun : oddI = fun j => decide (Odd (equivariantBulkDegree degree' j)) := by
    funext j
    exact equivariantBulkOdd_apply degree' j
  have hoddJ : ∀ j : J, oddJ j = decide (Odd (thetaJ j)) := fun _ => rfl
  have hoddJ_target : oddJ = odd := by
    funext c
    dsimp only [oddJ, odd, thetaJ]
    apply hdecide
    exact (odd_shift (degree (ofLex c).1) ((ofLex c).2 : ℤ)).trans Nat.odd_iff
  have hdeg_eq : ∀ k : Fin N, degree' (equ.symm k) = degree k := by
    intro k
    simp only [degree', Equiv.apply_symm_apply]
  have hbasis_eq : ∀ k : Fin N, φ (equ.symm k) = b k := by
    intro k
    simp only [hφapply, Equiv.apply_symm_apply]
  let s : Idx := idxEquiv a
  let prodEq : Fin (L0 + 1) → D → (Idx →₀ ℕ) → H :=
    fun tW dd mm => EquivariantConnection.productCoefficient B (equivariantBulkDegree degree')
      (fun u => equivariantBulkClass W (⇑φ) u (equivariantBulkDegree degree' u)) cor
      (equivariantBulkDegree degree' s)
      (equivariantBulkClass W (⇑φ) s (equivariantBulkDegree degree' s))
      (φ tW) dd mm
  let qI : Fin (L0 + 1) → D → (Idx →₀ ℕ) → ((Fin (L0 + 1) × ℕ) →₀ A) :=
    fun tW dd mm => (φ.repr (prodEq tW dd mm)).mapDomain
      (fun o : Fin (L0 + 1) => ((o, 0) : Fin (L0 + 1) × ℕ))
  have hmap_inj : Function.Injective (fun o : Fin (L0 + 1) => ((o, 0) : Fin (L0 + 1) × ℕ)) := by
    intro x y h
    exact (Prod.mk.inj h).1
  have hqI_apply : ∀ (tW : Fin (L0 + 1)) (dd : D) (mm : Idx →₀ ℕ) (b0 : Fin (L0 + 1)) (z : ℕ),
      qI tW dd mm (b0, z) = if z = 0 then φ.repr (prodEq tW dd mm) b0 else 0 := by
    intro tW dd mm b0 z
    by_cases hz : z = 0
    · subst hz
      rw [ite_eq_left rfl]
      exact Finsupp.mapDomain_apply_of_injective hmap_inj (φ.repr (prodEq tW dd mm)) b0
    · rw [ite_eq_right hz]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨o, ho⟩
      exact hz (Prod.mk.inj ho).2.symm
  have hloop : ∀ i d m u, qI i d m u ≠ 0 → u.2 = 0 := by
    intro i d m ⟨b0, z⟩ hu
    rw [hqI_apply] at hu
    by_contra hz
    rw [ite_eq_right hz] at hu
    exact hu rfl
  have hweight : ∀ i : Fin (L0 + 1),
      FourierPositiveInputWeight (novikovCurveDegree W) thetaI degree'
        (degree' i + 2 - thetaI s) (qI i) := by
    intro i
    rw [fourierPositiveInputWeight_iff]
    refine ⟨?_, ?_⟩
    · intro d m hbad
      obtain ⟨j, hoj, hgt⟩ := hbad
      have hg0 : prodEq i d m = 0 := by
        dsimp only [prodEq]
        rw [EquivariantConnection.productCoefficient_eq,
          EquivariantConnection.gradedProductCoefficient_eq]
        have hr : ∃ j0 ∈ m.support,
            (fun j0 => decide (Odd (equivariantBulkDegree degree' j0))) j0 = true ∧ 1 < m j0 := by
          refine ⟨j, Finsupp.mem_support_iff.mpr (by omega), ?_, hgt⟩
          rw [decide_eq_true_eq]
          exact (odd_shift (equivariantBulkDegree degree' j) 0).mp (by simpa [thetaI] using hoj)
        simp [descendantBulkCoefficient_of_repeated _ m _ hr]
      ext ⟨b0, z⟩
      rw [hqI_apply, hg0, map_zero]
      simp
    · intro d m b0 z k hk
      rw [hqI_apply] at hk
      by_cases hz : z = 0
      · subst hz
        rw [ite_eq_left rfl] at hk
        have hsum : m.sum (fun j e => (e : ℤ) * thetaI j) =
            equivariantBulkMonomialWeight degree' m := by
          have hm : m = ∑ j ∈ m.support, Finsupp.single j (m j) := by
            ext j
            rw [Finsupp.finsetSum_apply]
            by_cases hj : j ∈ m.support
            · rw [Finset.sum_eq_single j]
              · simp
              · intro c _ hcj; simp [hcj]
              · intro hjnot; exact absurd hj hjnot
            · have hmj : m j = 0 := Finsupp.notMem_support_iff.mp hj
              rw [hmj]
              symm
              apply Finset.sum_eq_zero
              intro c _
              by_cases hcj : c = j
              · subst hcj; simp [hmj]
              · simp [hcj]
          rw [Finsupp.sum]
          conv_rhs => rw [hm, equivariantBulkMonomialWeight_sum_single_subtype]
        have hsmul : ∀ (p : Polynomial ℂ) (y : H),
            p • y = Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ) p * y :=
          fun _ _ => rfl
        have hg_eq : prodEq i d m =
            EquivariantConnection.gradedProductCoefficient B (equivariantBulkOdd degree')
              (fun j => DirectSum.of (fun t : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
                (equivariantBulkDegree degree' j)
                (equivariantBulkClass W (⇑φ) j (equivariantBulkDegree degree' j)))
              cor (decide (Odd (equivariantBulkDegree degree' s)))
              (DirectSum.of (fun t : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
                (equivariantBulkDegree degree' s)
                (equivariantBulkClass W (⇑φ) s (equivariantBulkDegree degree' s)))
              (DirectSum.of (fun t : ℕ =>
                (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
                (degree' i) (φ i (degree' i))) d m := by
          obtain ⟨ci, hci⟩ := hbW i
          have hci' : φ i (degree' i) = ci := by
            have := congrArg (fun x : H => x (degree' i)) hci
            simpa using this
          have hfi : φ i = DirectSum.of (fun t : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) t : Type))
              (degree' i) (φ i (degree' i)) := by
            rw [hci', ← hci]
          dsimp only [prodEq]
          rw [EquivariantConnection.productCoefficient_eq, ← hoddI_fun]
          exact congrArg (fun x => EquivariantConnection.gradedProductCoefficient B oddI _ cor _ _ x d m) hfi
        set w' : ℤ := (equivariantBulkDegree degree' s : ℤ) + (degree' i : ℤ) -
            novikovCurveDegree W d - equivariantBulkMonomialWeight degree' m with hw'_def
        have hcomp : ∀ l : ℕ, (prodEq i d m) l ≠ 0 → (l : ℤ) = w' := by
          intro l hl
          rw [hg_eq] at hl
          exact productCoefficient_component_eq (Y := W) (degree := degree') (φ := ⇑φ)
            B cor hgeo.1 (fun d1 xs y => by simpa using hgeo.2 d1 0 xs y)
            d m (equivariantBulkDegree degree' s) (degree' i)
            (equivariantBulkClass W (⇑φ) s (equivariantBulkDegree degree' s))
            (φ i (degree' i)) l hl
        by_cases hw' : 0 ≤ w'
        · have hx : ∀ t : ℕ, t ≠ w'.toNat → (prodEq i d m) t = 0 := by
            intro t ht
            by_contra hne
            have hteq := hcomp t hne
            apply ht
            have hcast : (w'.toNat : ℤ) = w' := Int.toNat_of_nonneg hw'
            exact_mod_cast hteq.trans hcast.symm
          have hnat : degree' b0 + 2 * k = w'.toNat :=
            borelBasis_repr_degree hsmul φ degree' hhomogφ (prodEq i d m) w'.toNat hx b0 k hk
          have hnatZ : (degree' b0 : ℤ) + 2 * (k : ℤ) = w' := by
            have h := congrArg (fun n : ℕ => (n : ℤ)) hnat
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
            rwa [Int.toNat_of_nonneg hw'] at h
          rw [hsum]
          dsimp only [thetaI]
          simp only [Nat.cast_zero, mul_zero, add_zero]
          linarith [hnatZ, hw'_def]
        · push Not at hw'
          have hg0 : prodEq i d m = 0 := by
            apply DirectSum.ext
            intro l
            by_contra hne
            have hleq := hcomp l hne
            omega
          rw [hg0, map_zero] at hk
          simp at hk
      · rw [ite_eq_right hz] at hk
        simp at hk
  have hqdeI : ∀ (i : Fin (L0 + 1)) (d : D) (m : Idx →₀ ℕ) (j : ℕ),
      (((fourierLeftBulkCoefficient
          (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) s m : ℤ) : Polynomial ℂ) •
        genusZeroFundamentalSolution B bulkSrc oddI cor (φ i)
          (decide (Odd (degree' i))) d (m + Finsupp.single s 1) (j + 1)) =
      fundamentalSolutionTangentCoefficient B bulkSrc oddI cor (⇑φ)
        (fun i => decide (Odd (degree' i))) (qI i) d m (-(j : ℤ)) := by
    intro i d m j
    have htrr := bulkQDEEquivariantTRRBridge X I g ω L0 degree' φ hbW B cor hgeo i s d m j
    have hfun_eq : (fun c => if equivariantBulkOdd degree' c then (1 : ℤ) else 0) =
        (fun c => if Odd (thetaI c) then (1 : ℤ) else 0) := by
      funext c
      have h1 := hoddI c
      dsimp only [oddI] at h1
      rw [h1]
      by_cases hc : Odd (thetaI c) <;> simp [hc]
    rw [hfun_eq] at htrr
    exact htrr
  obtain ⟨qJ, hqloop, hqweight, hqdeJ⟩ :=
    constantSections_bulk_qde_transport (H := H) (D := D) (J := J) (I := Idx)
      (K := Fin N) (L := Fin (L0 + 1))
      idxEquiv equ.symm B bulk bulkSrc hbulk
      thetaJ thetaI htheta oddJ oddI hoddJ hoddI cor
      b (⇑φ) hbasis_eq degree degree' hdeg_eq
      (novikovCurveDegree W) a qI hloop hweight hqdeI
  refine ⟨qJ, hqloop, ?_, ?_⟩
  · intro i
    simpa [thetaJ] using hqweight i
  · intro i d m j
    have h := hqdeJ i d m j
    simpa [bulk, odd, basisOdd, thetaJ, hoddJ_target, decide_odd_eq] using h

end HodgeAtoms
