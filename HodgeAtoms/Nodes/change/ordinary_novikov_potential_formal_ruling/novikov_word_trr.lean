module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_numerical
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.word_swap
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.arity
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.tautological
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.absolute
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.multilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.three
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.List.OfFn
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators DirectSum

namespace HodgeAtoms.FormalRuling
open QRR Filter
open scoped Classical

/-- The signed Novikov descendant words of a homogeneous rational basis satisfy genus-zero topological recursion in suffix order with the inverse primary pairing, a minus from lowering the cotangent power, and the Koszul sign for separating the ordered bulk blocks. -/
theorem novikov_word_trr
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (b : Module.Basis I ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (deg : I → ℕ) (hb : ∀ i, ∃ c, b i = DirectSum.of _ (deg i) c)
    (C : List (ℕ ×ₗ I) → ↥(novikovRing ℂ Y.over N A hA))
    (hC : ∀ w d, (C w).val.coeff d =
      ((if d = 0 ∧ w.length < 3 then 0 else
        (-1 : ℚ) ^ (w.map (fun j => (ofLex j).1)).sum *
          (descendantCorrelators Y w.length (fun i => (ofLex (w.get i)).1)).2 d
            (fun i => b (ofLex (w.get i)).2) : ℚ) : ℂ))
    (D : Matrix I I ℚ)
    (hD : D * Matrix.of (fun i j => (descendantCorrelators Y 3 (fun _ => 0)).2 0
      ![b i,b j,1]) = 1) :
    ∀ {m : ℕ} (w : Fin m → ℕ ×ₗ I) (k : ℕ) (a : I) (x y : ℕ ×ₗ I),
    C (List.ofFn w ++ [toLex (k + 1, a), x, y]) =
      -∑ S : Finset (Fin m), ((-1 : ℤ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
          oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
          oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) •
        ∑ e, ∑ f, C (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
            [toLex (k, a), toLex (0, e)]) * algebraMap ℂ ↥(novikovRing ℂ Y.over N A hA) (D e f : ℂ) *
          C (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++ [toLex (0, f), x, y]) := by
  intro m w k a x y
  let R := ↥(novikovRing ℂ Y.over N A hA)
  let ω : AmpleRealDivisorClass Y.scheme :=
    ⟨1, one_pos, fun _ => A, fun _ => hA, fun _ => 1, fun _ => one_pos⟩
  let _ : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  let F (d : effectiveNumericalCurveClasses Y.structureMap) (u : List (ℕ ×ₗ I)) : ℚ :=
    if d = 0 ∧ u.length < 3 then 0 else
      (-1 : ℚ) ^ (u.map (fun j => (ofLex j).1)).sum *
        (descendantCorrelators Y u.length (fun i => (ofLex (u.get i)).1)).2 d
          (fun i => b (ofLex (u.get i)).2)
  have hF_eq (d : effectiveNumericalCurveClasses Y.structureMap) (u : List (ℕ ×ₗ I)) :
      F d u = (-1 : ℚ) ^ (u.map (fun j => (ofLex j).1)).sum *
        (descendantCorrelators Y u.length (fun i => (ofLex (u.get i)).1)).2 d
          (fun i => b (ofLex (u.get i)).2) := by
    dsimp only [F]
    split_ifs with h
    · rw [h.1, descendantCorrelators_two_unstable Y u.length h.2]
      simp
    · rfl
  let ev (d : effectiveNumericalCurveClasses Y.structureMap) : R →+ ℂ :=
    { toFun := fun s => s.val.coeff d
      map_zero' := TauCeti.NovikovSeries.coeff_zero d
      map_add' := fun s₁ s₂ => TauCeti.NovikovSeries.coeff_add s₁.val s₂.val d }
  have hmul_coeff (d : effectiveNumericalCurveClasses Y.structureMap)
      (u v : List (ℕ ×ₗ I)) (c : ℚ) :
      ev d (C u * algebraMap ℂ R (c : ℂ) * C v) =
        ∑ dg ∈ Finset.antidiagonal d, ((F dg.1 u * c * F dg.2 v : ℚ) : ℂ) := by
    have hsc : C u * algebraMap ℂ R (c : ℂ) * C v = (c : ℂ) • (C u * C v) := by
      rw [Algebra.smul_def, ← mul_assoc, Algebra.commutes]
    rw [hsc]
    change ((c : ℂ) • ((C u).val * (C v).val)).coeff d = _
    rw [TauCeti.NovikovSeries.coeff_smul, smul_eq_mul,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := Finset.antidiagonal d)
        (fun p hp => Finset.mem_antidiagonal.mp hp)
        (fun p₁ p₂ hp _ _ => Finset.mem_antidiagonal.mpr hp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun dg _ => ?_
    rw [hC u dg.1, hC v dg.2]
    change (c : ℂ) * ((F dg.1 u : ℂ) * (F dg.2 v : ℂ)) = _
    push_cast
    ring
  have hletterDeg (j : ℕ ×ₗ I) : letterDeg deg j = (deg (ofLex j).2 : ℤ) :=
    letterDeg_toLex deg (ofLex j).1 (ofLex j).2
  -- Reduce to a rational identity at each numerical curve class d
  suffices hRat : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      F d (List.ofFn w ++ [toLex (k + 1, a), x, y]) =
        -∑ S : Finset (Fin m),
          ((-1 : ℚ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
            oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
            oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) *
          ∑ e, ∑ f, ∑ dg ∈ Finset.antidiagonal d,
            F dg.1 (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
              [toLex (k, a), toLex (0, e)]) * D e f *
            F dg.2 (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++ [toLex (0, f), x, y]) by
    apply Subtype.ext
    apply TauCeti.NovikovSeries.ext
    intro d
    change ev d (C (List.ofFn w ++ [toLex (k + 1, a), x, y])) =
      ev d (-∑ S : Finset (Fin m), ((-1 : ℤ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
          oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
          oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) •
        ∑ e, ∑ f, C (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
            [toLex (k, a), toLex (0, e)]) * algebraMap ℂ R (D e f : ℂ) *
          C (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++ [toLex (0, f), x, y]))
    rw [show ev d (C (List.ofFn w ++ [toLex (k + 1, a), x, y])) =
      (F d (List.ofFn w ++ [toLex (k + 1, a), x, y]) : ℂ) from hC _ d]
    rw [hRat d, Rat.cast_neg, Rat.cast_sum]
    erw [map_neg (ev d), map_sum (ev d)]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Rat.cast_mul, Rat.cast_sum]
    erw [map_zsmul (ev d), map_sum (ev d)]
    rw [zsmul_eq_mul]
    congr 1
    · push_cast; rfl
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Rat.cast_sum]
      erw [map_sum (ev d)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hmul_coeff d _ _ (D e f), Rat.cast_sum]
  -- Now prove the rational identity at fixed d
  intro d
  -- Step 1: Signed word reordering from adjacent swap
  let odd1 (j : ℕ ×ₗ I) : ℕ := if Odd (deg (ofLex j).2) then 1 else 0
  let oddList (u : List (ℕ ×ₗ I)) : ℕ := (u.map odd1).sum
  have hoddList_ofFn {n : ℕ} (v : Fin n → ℕ ×ₗ I) :
      oddList (List.ofFn v) = oddCount (letterDeg deg ∘ v) := by
    simp only [oddList, odd1, List.map_ofFn, List.sum_ofFn, oddCount_def, Function.comp_apply,
      hletterDeg, Int.odd_natCast]
  have hswap (ν : effectiveNumericalCurveClasses Y.structureMap)
      (l : List (ℕ ×ₗ I)) (u v : ℕ ×ₗ I) (r : List (ℕ ×ₗ I)) :
      F ν (l ++ u :: v :: r) = (-1 : ℚ) ^ (odd1 u * odd1 v) * F ν (l ++ v :: u :: r) := by
    have h := rationalPotentialWord_swap_of_curve_equiv Y ν
      (fun j : ℕ ×ₗ I => b (ofLex j).2) (fun j => deg (ofLex j).2) (fun j => (ofLex j).1)
      (fun j => hb (ofLex j).2)
      (fun n i₁ i₂ _ β => by
        let τ := Equiv.swap i₁ i₂
        let p := Stack.chosenStableMapMarkedCotangentPresentation Y n β
          (Stack.stableMapDMRealization_dm Y n β).1
        obtain ⟨ρ, hρ, hπ, hσ⟩ := Stack.exists_relabel_tautologicalCurve Y n β τ
        exact Stack.StableMapMarkedCotangentPresentation.relabel_of_slice Y n β τ p ρ hρ hπ hσ)
      l u v r
    dsimp only at h
    rw [smul_eq_mul] at h
    convert h using 2
    by_cases hu : deg (ofLex u).2 % 2 = 1 <;> by_cases hv : deg (ofLex v).2 % 2 = 1 <;>
      simp [odd1, Nat.odd_iff, hu, hv]
  have hmove_right (ν : effectiveNumericalCurveClasses Y.structureMap) :
      ∀ (u l : List (ℕ ×ₗ I)) (z : ℕ ×ₗ I) (r : List (ℕ ×ₗ I)),
        F ν (l ++ z :: u ++ r) = (-1 : ℚ) ^ (odd1 z * oddList u) * F ν (l ++ u ++ z :: r) := by
    intro u
    induction u with
    | nil =>
      intro l z r
      simp [oddList]
    | cons h t ih =>
      intro l z r
      have heq1 : l ++ z :: (h :: t) ++ r = l ++ z :: h :: (t ++ r) := by simp
      have heq2 : l ++ h :: z :: (t ++ r) = (l ++ [h]) ++ z :: t ++ r := by simp
      have heq3 : (l ++ [h]) ++ t ++ z :: r = l ++ (h :: t) ++ z :: r := by simp
      rw [heq1, hswap ν l z h (t ++ r), heq2, ih (l ++ [h]) z r, heq3,
        ← mul_assoc, ← pow_add]
      simp only [oddList, List.map_cons, List.sum_cons, mul_add]
  have hswap_blocks (ν : effectiveNumericalCurveClasses Y.structureMap) :
      ∀ (v l u r : List (ℕ ×ₗ I)),
        F ν (l ++ v ++ u ++ r) = (-1 : ℚ) ^ (oddList v * oddList u) * F ν (l ++ u ++ v ++ r) := by
    intro v
    induction v with
    | nil =>
      intro l u r
      simp [oddList]
    | cons z t ih =>
      intro l u r
      have heq1 : l ++ (z :: t) ++ u ++ r = (l ++ [z]) ++ t ++ u ++ r := by simp
      have heq2 : (l ++ [z]) ++ u ++ t ++ r = l ++ z :: u ++ (t ++ r) := by simp
      have heq3 : l ++ u ++ z :: (t ++ r) = l ++ u ++ (z :: t) ++ r := by simp
      rw [heq1, ih (l ++ [z]) u r, heq2, hmove_right ν u l z (t ++ r), heq3,
        ← mul_assoc, ← pow_add]
      simp only [oddList, List.map_cons, List.sum_cons, add_mul, add_comm]
  -- Step 2: Set up homogeneous representatives and call genusZeroTRR_numerical
  have hb' := hb
  choose b_hom hb_hom using hb'
  have hD_deg : ∀ e f : I, D e f ≠ 0 → deg e + deg f = 2 * N :=
    (inverse_degree_sign
      (Matrix.of fun i j => (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![b i, b j, 1])
      D hD deg N
      (fun i j => primary_complementary Y N _ _ _ _ (hb i) (hb j))
      (fun i j => (primary_unit_rotation Y _ _ _ _ (hb i) (hb j)).2)).1
  let Tdual : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
    fun e => ∑ f : I, D e f • b f
  have htrr := genusZeroTRR_numerical Y d m k (ofLex x).1 (ofLex y).1
    (fun i => (ofLex (w i)).1) (deg a) (deg (ofLex x).2) (deg (ofLex y).2)
    (fun i => deg (ofLex (w i)).2)
    (b_hom a) (b_hom (ofLex x).2) (b_hom (ofLex y).2) (fun i => b_hom (ofLex (w i)).2)
    b Tdual (fun e => ⟨deg e, b_hom e, hb_hom e⟩) (by
      intro e h
      dsimp only [Tdual]
      rw [Finset.sum_mul, map_sum]
      calc _ = ∑ f : I, D e f * (descendantCorrelators Y 3 (fun _ => 0)).2 0 ![b f, b h, 1] := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul]
            congr 1
            rw [← descendantStringThree Y (b f) (b h), ← descendantNumericalCorrelator_zero]
            have hcons : Fin.cons 1 (Fin.cons (b f) (Fin.cons (b h) Fin.elim0)) =
                (![1, b f, b h] : Fin 3 → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) := by
              funext i; fin_cases i <;> rfl
            rw [hcons]
            exact (primary_unit_rotation Y (b f) (b h) (deg f) (deg h) (hb f) (hb h)).1.symm
        _ = if e = h then 1 else 0 := by
            have hmul := congrArg (fun M : Matrix I I ℚ => M e h) hD
            simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hmul)
  dsimp only at htrr
  simp only [← hb_hom] at htrr
  -- Step 3: Helpers matching Fin.cons / Fin.snoc tuples to List.ofFn words
  have hcorr_cons3 (ν : effectiveNumericalCurveClasses Y.structureMap)
      {n : ℕ} (z0 z1 z2 : ℕ ×ₗ I) (v : Fin n → ℕ ×ₗ I) :
      (descendantCorrelators Y (n + 3)
        (Fin.cons (ofLex z0).1 (Fin.cons (ofLex z1).1 (Fin.cons (ofLex z2).1
          (fun i => (ofLex (v i)).1))))).2 ν
        (Fin.cons (b (ofLex z0).2) (Fin.cons (b (ofLex z1).2) (Fin.cons (b (ofLex z2).2)
          (fun i => b (ofLex (v i)).2)))) =
      (descendantCorrelators Y ([z0, z1, z2] ++ List.ofFn v).length
        (fun i => (ofLex (([z0, z1, z2] ++ List.ofFn v).get i)).1)).2 ν
        (fun i => b (ofLex (([z0, z1, z2] ++ List.ofFn v).get i)).2) := by
    have hlen : n + 3 = ([z0, z1, z2] ++ List.ofFn v).length := by simp
    have hget : ∀ i : Fin (n + 3),
        ([z0, z1, z2] ++ List.ofFn v).get ⟨i.val, by omega⟩ =
          (Fin.cons z0 (Fin.cons z1 (Fin.cons z2 v)) : Fin (n + 3) → ℕ ×ₗ I) i := by
      intro i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i) i
      simp
    refine descendantCorrelators_snd_cast ν hlen _ _ ?_ _ _ ?_
    · intro i
      rw [hget i]
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i) i
    · intro i
      rw [hget i]
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i) i
  have hcorr_snoc (ν : effectiveNumericalCurveClasses Y.structureMap)
      {n : ℕ} (z0 : ℕ ×ₗ I) (v : Fin n → ℕ ×ₗ I) (z1 : ℕ ×ₗ I) :
      (descendantCorrelators Y (n + 2)
        (Fin.snoc (α := fun _ => ℕ) (Fin.cons (ofLex z0).1 (fun i => (ofLex (v i)).1))
          (ofLex z1).1)).2 ν
        (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
          (Fin.cons (b (ofLex z0).2) (fun i => b (ofLex (v i)).2)) (b (ofLex z1).2)) =
      (descendantCorrelators Y ([z0] ++ List.ofFn v ++ [z1]).length
        (fun i => (ofLex (([z0] ++ List.ofFn v ++ [z1]).get i)).1)).2 ν
        (fun i => b (ofLex (([z0] ++ List.ofFn v ++ [z1]).get i)).2) := by
    have hlen : n + 2 = ([z0] ++ List.ofFn v ++ [z1]).length := by simp
    have hget : ∀ i : Fin (n + 2),
        ([z0] ++ List.ofFn v ++ [z1]).get ⟨i.val, by omega⟩ =
          (Fin.snoc (α := fun _ => ℕ ×ₗ I) (Fin.cons z0 v) z1) i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [List.getElem_append_right]
      · rw [Fin.snoc_castSucc]
        refine Fin.cases ?_ (fun t => ?_) j
        · simp
        · simp [List.getElem_append_left]
    refine descendantCorrelators_snd_cast ν hlen _ _ ?_ _ _ ?_
    · intro i
      rw [hget i]
      refine Fin.lastCases (by simp) (fun j => ?_) i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.cases rfl (fun t => rfl) j
    · intro i
      rw [hget i]
      refine Fin.lastCases (by simp) (fun j => ?_) i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      refine Fin.cases rfl (fun t => rfl) j
  -- Step 4: Expand Tdual in the second factor by multilinearity
  have hmult_cons (ν : effectiveNumericalCurveClasses Y.structureMap)
      {n : ℕ} (pw : Fin (n + 1) → ℕ)
      (rest : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
      (c : I → ℚ) :
      (descendantCorrelators Y (n + 1) pw).2 ν (Fin.cons (∑ f : I, c f • b f) rest) =
        ∑ f : I, c f * (descendantCorrelators Y (n + 1) pw).2 ν (Fin.cons (b f) rest) := by
    obtain ⟨M, hM⟩ := descendantCorrelators_two_multilinear Y (n + 1) pw ν
    rw [← hM]
    let base : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ := Fin.cons 0 rest
    have hupd : ∀ u : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
        Fin.cons u rest = Function.update base 0 u := by
      intro u; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [base]
    have hsum : ∀ s : Finset I,
        M (Function.update base 0 (∑ f ∈ s, c f • b f)) =
          ∑ f ∈ s, c f * M (Function.update base 0 (b f)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [M.map_update_zero]
      | insert f s hfs ih =>
        rw [Finset.sum_insert hfs, M.map_update_add, M.map_update_smul, RingHom.id_apply,
          smul_eq_mul, ih, Finset.sum_insert hfs]
    rw [hupd, hsum Finset.univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← hupd, hM]
  -- Step 5: Parity helper in ZMod 2
  have hodd_zmod (n : ℕ) : (if Odd n then (1 : ZMod 2) else 0) = (n : ZMod 2) := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h : ¬ Odd (t + t) := by simp [Nat.odd_iff]; omega
      rw [ite_eq_right h]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination -(t : ZMod 2) * h2
    · have h : Odd (2 * t + 1) := ⟨t, rfl⟩
      rw [ite_eq_left h]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination -(t : ZMod 2) * h2
  have hodd1_zmod (j : ℕ ×ₗ I) : (odd1 j : ZMod 2) = (deg (ofLex j).2 : ZMod 2) := by
    dsimp only [odd1]
    push_cast
    exact hodd_zmod (deg (ofLex j).2)
  have hpow_zmod {r s : ℕ} (h : (r : ZMod 2) = (s : ZMod 2)) :
      (-1 : ℚ) ^ r = (-1 : ℚ) ^ s := by
    have hmod : r % 2 = s % 2 := by
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast] using hv
    rw [neg_one_pow_eq_pow_mod_two r, neg_one_pow_eq_pow_mod_two s, hmod]
  -- Step 6: Assemble the rational identity
  let a' : ℕ ×ₗ I := toLex (k + 1, a)
  let a0 : ℕ ×ₗ I := toLex (k, a)
  have hLHS_swap : F d (List.ofFn w ++ [a', x, y]) =
      (-1 : ℚ) ^ (oddList (List.ofFn w) * oddList [a', x, y]) *
        F d ([a', x, y] ++ List.ofFn w) := by
    simpa using hswap_blocks d (List.ofFn w) [] [a', x, y] []
  have hLHS_front : F d ([a', x, y] ++ List.ofFn w) =
      (-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
        (descendantCorrelators Y (m + 3)
          (Fin.cons (k + 1) (Fin.cons (ofLex x).1 (Fin.cons (ofLex y).1
            (fun i => (ofLex (w i)).1))))).2 d
          (Fin.cons (b a) (Fin.cons (b (ofLex x).2) (Fin.cons (b (ofLex y).2)
            (fun i => b (ofLex (w i)).2)))) := by
    have h1 := hcorr_cons3 d a' x y w
    simp only [a', ofLex_toLex] at h1
    rw [hF_eq, h1]
  rw [hLHS_swap, hLHS_front, htrr]
  -- Pull the outer signs inside and reorder the sums to match the RHS
  rw [Finset.mul_sum, Finset.mul_sum]
  conv_lhs =>
    enter [2, dg]
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  let wS : Fin S.card → ℕ ×ₗ I := fun i => w (S.orderEmbOfFin rfl i)
  let wJ : Fin Sᶜ.card → ℕ ×ₗ I := fun i => w (Sᶜ.orderEmbOfFin rfl i)
  -- Reorder sums: ∑ dg, ∑ e, ∑ f -> ∑ e, ∑ f, ∑ dg
  rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, dg]
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  -- Expand Tdual e into ∑ f inside each dg term, then commute ∑ dg and ∑ f
  have hexp : ∀ dg : effectiveNumericalCurveClasses Y.structureMap ×
        effectiveNumericalCurveClasses Y.structureMap,
      (-1 : ℚ) ^ (oddList (List.ofFn w) * oddList [a', x, y]) *
        ((-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
          ((-1 : ℚ) ^ (∑ i ∈ S, deg (ofLex (w i)).2 *
              (deg (ofLex x).2 + deg (ofLex y).2 +
                ∑ j ∈ Sᶜ.filter (· < i), deg (ofLex (w j)).2)) *
            (descendantCorrelators Y (S.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => (ofLex (wS t)).1)) 0)).2 dg.1
              (Fin.snoc (α := fun _ => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
                (Fin.cons (b a) (fun t => b (ofLex (wS t)).2)) (b e)) *
            (descendantCorrelators Y (Sᶜ.card + 3)
              (Fin.cons 0 (Fin.cons (ofLex x).1 (Fin.cons (ofLex y).1
                (fun t => (ofLex (wJ t)).1))))).2 dg.2
              (Fin.cons (Tdual e) (Fin.cons (b (ofLex x).2) (Fin.cons (b (ofLex y).2)
                (fun t => b (ofLex (wJ t)).2)))))) =
      ∑ f : I,
        -((-1 : ℚ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
            oddCount (fun i => letterDeg deg (wS i)) *
            oddCount (fun i => letterDeg deg (wJ i))) *
          (F dg.1 (List.ofFn wS ++ [a0, toLex (0, e)]) * D e f *
            F dg.2 (List.ofFn wJ ++ [toLex (0, f), x, y]))) := by
    intro dg
    rw [hmult_cons dg.2 (n := Sᶜ.card + 2) (Fin.cons 0 (Fin.cons (ofLex x).1 (Fin.cons (ofLex y).1
      (fun t => (ofLex (wJ t)).1))))
      (Fin.cons (b (ofLex x).2) (Fin.cons (b (ofLex y).2) (fun t => b (ofLex (wJ t)).2)))
      (fun f => D e f)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    let e0 : ℕ ×ₗ I := toLex (0, e)
    let f0 : ℕ ×ₗ I := toLex (0, f)
    -- Match the two correlator evaluations to F dg.1 and F dg.2
    have h1 := hcorr_snoc dg.1 a0 wS e0
    simp only [a0, e0, ofLex_toLex] at h1
    have h2 := hcorr_cons3 dg.2 f0 x y wJ
    simp only [f0, ofLex_toLex] at h2
    rw [h1, h2]
    -- Relate power sums
    have hpow_split :
        (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum =
          (([a0] ++ List.ofFn wS ++ [e0]).map (fun j => (ofLex j).1)).sum +
          (([f0, x, y] ++ List.ofFn wJ).map (fun j => (ofLex j).1)).sum + 1 := by
      have hw_split : (∑ i : Fin m, (ofLex (w i)).1) =
          (∑ i : Fin S.card, (ofLex (wS i)).1) + (∑ i : Fin Sᶜ.card, (ofLex (wJ i)).1) := by
        have hS : (∑ i : Fin S.card, (ofLex (wS i)).1) = ∑ i ∈ S, (ofLex (w i)).1 := by
          conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
          rw [Finset.sum_map]; rfl
        have hJ : (∑ i : Fin Sᶜ.card, (ofLex (wJ i)).1) = ∑ i ∈ Sᶜ, (ofLex (w i)).1 := by
          conv_rhs => rw [← Finset.map_orderEmbOfFin_univ Sᶜ rfl]
          rw [Finset.sum_map]; rfl
        rw [hS, hJ, Finset.sum_add_sum_compl]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_ofFn, List.sum_ofFn, Function.comp_apply, a', a0, e0, f0,
        ofLex_toLex]
      omega
    -- Absorb the power signs into F dg.1 ([a0] ++ List.ofFn wS ++ [e0]) and F dg.2 ([f0, x, y] ++ List.ofFn wJ)
    have hF1_trr : F dg.1 ([a0] ++ List.ofFn wS ++ [e0]) =
        (-1 : ℚ) ^ (odd1 a0 * oddList (List.ofFn wS)) * F dg.1 (List.ofFn wS ++ [a0, e0]) := by
      simpa using hmove_right dg.1 (List.ofFn wS) [] a0 [e0]
    have hF2_trr : F dg.2 ([f0, x, y] ++ List.ofFn wJ) =
        (-1 : ℚ) ^ (oddList [f0, x, y] * oddList (List.ofFn wJ)) *
          F dg.2 (List.ofFn wJ ++ [f0, x, y]) := by
      simpa using hswap_blocks dg.2 [f0, x, y] [] (List.ofFn wJ) []
    have hcombine :
        (-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
          ((descendantCorrelators Y ([a0] ++ List.ofFn wS ++ [e0]).length
              (fun i => (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).1)).2 dg.1
              (fun i => b (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).2) *
            (D e f *
              (descendantCorrelators Y ([f0, x, y] ++ List.ofFn wJ).length
                (fun i => (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).1)).2 dg.2
                (fun i => b (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).2))) =
        -(F dg.1 ([a0] ++ List.ofFn wS ++ [e0]) * D e f * F dg.2 ([f0, x, y] ++ List.ofFn wJ)) := by
      rw [hpow_split, pow_succ, pow_add, hF_eq dg.1 ([a0] ++ List.ofFn wS ++ [e0]),
        hF_eq dg.2 ([f0, x, y] ++ List.ofFn wJ)]
      ring
    -- Rearrange the LHS using hcombine, hF1_trr, hF2_trr
    have hstep :
        (-1 : ℚ) ^ (oddList (List.ofFn w) * oddList [a', x, y]) *
          ((-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
            ((-1 : ℚ) ^ (∑ i ∈ S, deg (ofLex (w i)).2 *
                (deg (ofLex x).2 + deg (ofLex y).2 +
                  ∑ j ∈ Sᶜ.filter (· < i), deg (ofLex (w j)).2)) *
              (descendantCorrelators Y ([a0] ++ List.ofFn wS ++ [e0]).length
                (fun i => (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).1)).2 dg.1
                (fun i => b (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).2) *
              (D e f *
                (descendantCorrelators Y ([f0, x, y] ++ List.ofFn wJ).length
                  (fun i => (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).1)).2 dg.2
                  (fun i => b (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).2)))) =
        -((-1 : ℚ) ^ (oddList (List.ofFn w) * oddList [a', x, y] +
            (∑ i ∈ S, deg (ofLex (w i)).2 *
              (deg (ofLex x).2 + deg (ofLex y).2 +
                ∑ j ∈ Sᶜ.filter (· < i), deg (ofLex (w j)).2)) +
            odd1 a0 * oddList (List.ofFn wS) +
            oddList [f0, x, y] * oddList (List.ofFn wJ)) *
          (F dg.1 (List.ofFn wS ++ [a0, e0]) * D e f * F dg.2 (List.ofFn wJ ++ [f0, x, y]))) := by
      have hre :
          (-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
            ((-1 : ℚ) ^ (∑ i ∈ S, deg (ofLex (w i)).2 *
                (deg (ofLex x).2 + deg (ofLex y).2 +
                  ∑ j ∈ Sᶜ.filter (· < i), deg (ofLex (w j)).2)) *
              (descendantCorrelators Y ([a0] ++ List.ofFn wS ++ [e0]).length
                (fun i => (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).1)).2 dg.1
                (fun i => b (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).2) *
              (D e f *
                (descendantCorrelators Y ([f0, x, y] ++ List.ofFn wJ).length
                  (fun i => (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).1)).2 dg.2
                  (fun i => b (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).2))) =
          (-1 : ℚ) ^ (∑ i ∈ S, deg (ofLex (w i)).2 *
              (deg (ofLex x).2 + deg (ofLex y).2 +
                ∑ j ∈ Sᶜ.filter (· < i), deg (ofLex (w j)).2)) *
            ((-1 : ℚ) ^ (([a', x, y] ++ List.ofFn w).map (fun j => (ofLex j).1)).sum *
              ((descendantCorrelators Y ([a0] ++ List.ofFn wS ++ [e0]).length
                  (fun i => (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).1)).2 dg.1
                  (fun i => b (ofLex (([a0] ++ List.ofFn wS ++ [e0]).get i)).2) *
                (D e f *
                  (descendantCorrelators Y ([f0, x, y] ++ List.ofFn wJ).length
                    (fun i => (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).1)).2 dg.2
                    (fun i => b (ofLex (([f0, x, y] ++ List.ofFn wJ).get i)).2)))) := by ring
      rw [hre, hcombine, hF1_trr, hF2_trr]
      simp only [pow_add]
      ring
    rw [hstep]
    -- If any factor vanishes, both sides are 0; otherwise compare the signs mod 2
    by_cases hzero : F dg.1 (List.ofFn wS ++ [a0, e0]) * D e f *
        F dg.2 (List.ofFn wJ ++ [f0, x, y]) = 0
    · rw [hzero, mul_zero, mul_zero]
    have hF1_ne : F dg.1 (List.ofFn wS ++ [a0, e0]) ≠ 0 := by
      intro h; apply hzero; simp [h]
    have hD_ne : D e f ≠ 0 := by
      intro h; apply hzero; simp [h]
    congr 1
    congr 1
    apply hpow_zmod
    -- Compare the two exponents in ZMod 2
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hdeg_ef : (deg f : ZMod 2) = (deg e : ZMod 2) := by
      have hsum := congrArg (Nat.cast : ℕ → ZMod 2) (hD_deg e f hD_ne)
      push_cast at hsum
      linear_combination hsum + ((N : ZMod 2) - (deg e : ZMod 2)) * h2
    have hF1_corr_ne :
        (descendantCorrelators Y (List.ofFn wS ++ [a0, e0]).length
          (fun i => (ofLex ((List.ofFn wS ++ [a0, e0]).get i)).1)).2 dg.1
          (fun i => b (ofLex ((List.ofFn wS ++ [a0, e0]).get i)).2) ≠ 0 := by
      intro h; apply hF1_ne; rw [hF_eq, h, mul_zero]
    have heven1 := (ordinary_word_degree Y N b deg hb (List.ofFn wS ++ [a0, e0]) dg.1
      hF1_corr_ne).2
    have hpS_zmod : (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) =
        ∑ i ∈ S, (deg (ofLex (w i)).2 : ZMod 2) := by
      rw [oddCount_def]
      push_cast
      calc (∑ i : Fin S.card, if Odd (letterDeg deg (wS i)) then (1 : ZMod 2) else 0)
          = ∑ i : Fin S.card, (deg (ofLex (wS i)).2 : ZMod 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hletterDeg, Int.odd_natCast]
            exact hodd_zmod (deg (ofLex (wS i)).2)
        _ = ∑ i ∈ S, (deg (ofLex (w i)).2 : ZMod 2) := by
            conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
            rw [Finset.sum_map]; rfl
    have hpJ_zmod : (oddCount (fun i => letterDeg deg (wJ i)) : ZMod 2) =
        ∑ i ∈ Sᶜ, (deg (ofLex (w i)).2 : ZMod 2) := by
      rw [oddCount_def]
      push_cast
      calc (∑ i : Fin Sᶜ.card, if Odd (letterDeg deg (wJ i)) then (1 : ZMod 2) else 0)
          = ∑ i : Fin Sᶜ.card, (deg (ofLex (wJ i)).2 : ZMod 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hletterDeg, Int.odd_natCast]
            exact hodd_zmod (deg (ofLex (wJ i)).2)
        _ = ∑ i ∈ Sᶜ, (deg (ofLex (w i)).2 : ZMod 2) := by
            conv_rhs => rw [← Finset.map_orderEmbOfFin_univ Sᶜ rfl]
            rw [Finset.sum_map]; rfl
    have hinv_zmod : (inversionCount (letterDeg deg ∘ w) S Sᶜ : ZMod 2) =
        ∑ i ∈ S, ∑ j ∈ Sᶜ.filter (· < i),
          (deg (ofLex (w i)).2 : ZMod 2) * (deg (ofLex (w j)).2 : ZMod 2) := by
      rw [inversionCount_def]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j < i
      · rw [ite_eq_left hji]
        have hmul_odd :
            (if j < i ∧ Odd ((letterDeg deg ∘ w) i) ∧ Odd ((letterDeg deg ∘ w) j)
              then (1 : ZMod 2) else 0) =
            (if Odd (deg (ofLex (w i)).2) then (1 : ZMod 2) else 0) *
            (if Odd (deg (ofLex (w j)).2) then (1 : ZMod 2) else 0) := by
          simp only [hji, true_and, Function.comp_apply, hletterDeg, Int.odd_natCast]
          by_cases hi : Odd (deg (ofLex (w i)).2) <;>
            by_cases hj : Odd (deg (ofLex (w j)).2) <;> simp [hi, hj]
        rw [hmul_odd, hodd_zmod, hodd_zmod]
      · simp [hji]
    have htrr_exp_zmod :
        (∑ i ∈ S, (deg (ofLex (w i)).2 : ZMod 2) *
            ((deg (ofLex x).2 : ZMod 2) + (deg (ofLex y).2 : ZMod 2) +
              ∑ j ∈ Sᶜ.filter (· < i), (deg (ofLex (w j)).2 : ZMod 2))) =
        (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) *
          ((deg (ofLex x).2 : ZMod 2) + (deg (ofLex y).2 : ZMod 2)) +
        (inversionCount (letterDeg deg ∘ w) S Sᶜ : ZMod 2) := by
      rw [hpS_zmod, hinv_zmod, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Finset.mul_sum]
    have heven1_zmod :
        (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) +
          (deg a : ZMod 2) + (deg e : ZMod 2) = 0 := by
      obtain ⟨t, ht⟩ := heven1
      have hcast := congrArg (Int.cast : ℤ → ZMod 2) ht
      simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply,
        a0, e0, ofLex_toLex, add_zero] at hcast
      push_cast at hcast
      have hsumS : (∑ i : Fin S.card, (deg (ofLex (wS i)).2 : ZMod 2)) =
          (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) := by
        rw [hpS_zmod]
        conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
        rw [Finset.sum_map]; rfl
      rw [hsumS] at hcast
      linear_combination hcast + (t : ZMod 2) * h2
    have hoddList_w : (oddList (List.ofFn w) : ZMod 2) =
        (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) +
          (oddCount (fun i => letterDeg deg (wJ i)) : ZMod 2) := by
      rw [hoddList_ofFn, oddCount_split (letterDeg deg ∘ w) S]
      push_cast; rfl
    have hoddList_wS : (oddList (List.ofFn wS) : ZMod 2) =
        (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2) := by
      rw [hoddList_ofFn]; rfl
    have hoddList_wJ : (oddList (List.ofFn wJ) : ZMod 2) =
        (oddCount (fun i => letterDeg deg (wJ i)) : ZMod 2) := by
      rw [hoddList_ofFn]; rfl
    have hoddList_axy : (oddList [a', x, y] : ZMod 2) =
        (deg a : ZMod 2) + (deg (ofLex x).2 : ZMod 2) + (deg (ofLex y).2 : ZMod 2) := by
      simp only [oddList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast
      rw [hodd1_zmod a', hodd1_zmod x, hodd1_zmod y]
      simp [a', add_assoc]
    have hoddList_fxy : (oddList [f0, x, y] : ZMod 2) =
        (deg f : ZMod 2) + (deg (ofLex x).2 : ZMod 2) + (deg (ofLex y).2 : ZMod 2) := by
      simp only [oddList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      push_cast
      rw [hodd1_zmod f0, hodd1_zmod x, hodd1_zmod y]
      simp [f0, add_assoc]
    have hodd1_a0 : (odd1 a0 : ZMod 2) = (deg a : ZMod 2) := by
      rw [hodd1_zmod a0]
      simp [a0]
    push_cast
    rw [hoddList_w, hoddList_axy, htrr_exp_zmod, hodd1_a0, hoddList_wS, hoddList_fxy,
      hoddList_wJ, hdeg_ef]
    set pS : ZMod 2 := (oddCount (fun i => letterDeg deg (wS i)) : ZMod 2)
    set pJ : ZMod 2 := (oddCount (fun i => letterDeg deg (wJ i)) : ZMod 2)
    set da : ZMod 2 := (deg a : ZMod 2)
    set dx : ZMod 2 := (deg (ofLex x).2 : ZMod 2)
    set dy : ZMod 2 := (deg (ofLex y).2 : ZMod 2)
    set de : ZMod 2 := (deg e : ZMod 2)
    linear_combination
      pJ * heven1_zmod +
      (pS * da + pS * dx + pS * dy + pJ * dx + pJ * dy - pS * pJ) * h2
  refine Eq.trans (Finset.sum_congr rfl fun dg _ => hexp dg) ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

end HodgeAtoms.FormalRuling
