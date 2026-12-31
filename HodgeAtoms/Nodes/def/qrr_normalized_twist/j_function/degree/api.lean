module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

noncomputable local instance apiRing : Ring (CohomologyRing F) :=
  @DirectSum.ring ℕ _ (cohomologyPart F) _ _
    (HodgeAtoms.singularCohomologyGRing (TopCat.of (ComplexPoint F.over)) ℂ)
noncomputable local instance apiAddCommGroup : AddCommGroup (CohomologyRing F) := Ring.toAddCommGroup
noncomputable local instance apiModule :
    @Module ℂ (CohomologyRing F) _ Ring.toAddCommGroup.toAddCommMonoid :=
  Algebra.toModule

section Abstract

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
  (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I] [DecidableEq I]
  (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)

/-- The unit of a stage lies in the degree-`0` piece. -/
theorem stage_one_mem_quotientPiece (n : ℕ) :
    (1 : Stage ω degx pos n) ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) 0 :=
  SetLike.GradedOne.one_mem

/-- The sign operator of a stage preserves every graded piece of the stage. -/
theorem stageTwist_mem_quotientPiece (q : ℤ) (n : ℕ) (w : ℤ) (x : Stage ω degx pos n)
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) w) :
    stageTwist degΓ ω degx pos q n x ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) w :=
  TauCeti.GradedAlgebra.apply_mem_quotientPiece (polyGrading degΓ degx).piece
    (filtration ω degx pos n)
    ((polyGrading degΓ degx).koszulTwist q) (stageTwist degΓ ω degx pos q n)
    (fun _ _ hy => by
      rw [(polyGrading degΓ degx).koszulTwist_apply_of_mem hy q]
      exact Submodule.smul_mem _ _ hy)
    (fun x => Submodule.mapQ_apply _ _ _ _) w x hx

/-- The evaluation of a polynomial at the class of `λ⁻¹` in a stage lies in the degree `-2p`
piece when all its nonzero coefficients sit at index `p`. -/
theorem stage_aeval_stageLambda_mem (n : ℕ) (P : Polynomial ℂ) (p : ℕ)
    (hp : ∀ q, P.coeff q ≠ 0 → q = p) :
    Polynomial.aeval (stageLambda ω degx pos n 1) P ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) (-2 * (p : ℤ)) := by
  have hpow : ∀ q : ℕ, (stageLambda ω degx pos n 1) ^ q ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) (-2 * (q : ℤ)) := by
    intro q
    induction q with
    | zero => simpa using stage_one_mem_quotientPiece degΓ ω degx pos n
    | succ q ih =>
      rw [pow_succ]
      have hm := TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ ih
        (stageLambda_mem (ω := ω) (degx := degx) (pos := pos) (degΓ := degΓ) n 1)
      convert hm using 2
      push_cast
      ring
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : P.coeff q = 0
  · rw [hq, zero_smul]
    exact Submodule.zero_mem _
  · rw [hp q hq]
    exact Submodule.smul_mem _ _ (hpow p)

omit [DecidableEq I] in
/-- The stage correlator of insertions whose coordinates are homogeneous is homogeneous: its
degree is the sum of the insertion degrees plus twice the total psi power, minus twice the
virtual dimension, minus the degree of the curve class. -/
theorem stageCorrelator_mem_piece (n : ℕ) {m : ℕ} (d : Γ) (δ : Fin m → ℤ)
    (t : Fin m → Stage ω degx pos n ⊗[ℂ] CohomologyRing F)
    (ht : ∀ (j : Fin m) (a : I),
      (φ.baseChange (Stage ω degx pos n)).repr (t j) a ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) (δ j - (deg a : ℤ)))
    (k : Fin m → ℕ)
    (corr : ∀ m : ℕ, Γ → (Fin m → CohomologyRing F) → (Fin m → ℕ) → Polynomial ℂ)
    (D : ℤ)
    (hcorr : ∀ (i' : Fin m → I) (p : ℕ),
      (corr m d (fun j => φ (i' j)) k).coeff p ≠ 0 →
      (∑ j, (deg (i' j) : ℤ)) + 2 * (∑ j, (k j : ℤ)) + 2 * (p : ℤ) =
        2 * (D - 3 + (m : ℤ)) + degΓ d) :
    stageCorrelator degΓ ω degx pos corr φ deg n d t k ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n)
        (∑ j, δ j + 2 * (∑ j, (k j : ℤ)) - 2 * (D - 3 + (m : ℤ)) - degΓ d) := by
  classical
  have hstageLambda : (Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 1 0) : Stage ω degx pos n) =
      stageLambda ω degx pos n 1 := by
    rw [stageLambda]
  unfold stageCorrelator
  refine Submodule.sum_mem _ fun i' _ => ?_
  have hprod_mem : ∀ (l : List (Fin m)) (g : Fin m → Stage ω degx pos n) (e : Fin m → ℤ),
      (∀ j ∈ l, g j ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) (e j)) →
      ((l.map g).prod) ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) ((l.map e).sum) := by
    intro l
    induction l with
    | nil =>
      intro g e _
      simpa using stage_one_mem_quotientPiece degΓ ω degx pos n
    | cons a l ih =>
      intro g e hg
      have h1 : g a ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) (e a) := hg a (by simp)
      have h2 : (l.map g).prod ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
          (filtration ω degx pos n) ((l.map e).sum) :=
        ih g e fun j hj => hg j (by simp [hj])
      have := TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ h1 h2
      simpa using this
  have hlist : (List.ofFn fun j : Fin m => stageTwist degΓ ω degx pos
      (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
      ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j)))
      = (List.finRange m).map (fun j =>
          stageTwist degΓ ω degx pos
      (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
      ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))) := List.ofFn_eq_map
  have hprod := hprod_mem (List.finRange m)
    (fun j => stageTwist degΓ ω degx pos
      (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
      ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j)))
    (fun j => δ j - (deg (i' j) : ℤ))
    (fun j _ => stageTwist_mem_quotientPiece degΓ ω degx pos _ n _ _ (ht j (i' j)))
  have hprod' : (List.ofFn fun j : Fin m => stageTwist degΓ ω degx pos
      (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
      ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))).prod ∈
      TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
        (filtration ω degx pos n) ((List.finRange m).map (fun j => δ j - (deg (i' j) : ℤ))).sum := by
    rw [hlist]; exact hprod
  set P : Polynomial ℂ := corr m d (fun j => φ (i' j)) k with hP
  rw [hstageLambda]
  by_cases hP0 : P = 0
  · rw [hP0, Polynomial.aeval_zero, mul_zero]
    exact Submodule.zero_mem _
  · have hne : P.support.Nonempty := by
      rw [Polynomial.support_nonempty]
      exact hP0
    obtain ⟨p, hp⟩ := hne
    have hpcoeff : P.coeff p ≠ 0 := by
      rw [Polynomial.mem_support_iff] at hp
      exact hp
    have huniq : ∀ q, P.coeff q ≠ 0 → q = p := by
      intro q hq
      have hq' : (corr m d (fun j => φ (i' j)) k).coeff q ≠ 0 := by simpa [hP] using hq
      have hp' : (corr m d (fun j => φ (i' j)) k).coeff p ≠ 0 := by simpa [hP] using hpcoeff
      have e1 := hcorr i' q hq'
      have e2 := hcorr i' p hp'
      omega
    have haeval := stage_aeval_stageLambda_mem degΓ ω degx pos n P p huniq
    have hmul := TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ hprod haeval
    have hgoal : (∑ j, δ j) + 2 * (∑ j, (k j : ℤ)) - 2 * (D - 3 + (m : ℤ)) - degΓ d =
        ((List.finRange m).map
        (fun j => δ j - (deg (i' j) : ℤ))).sum + -2 * (p : ℤ) := by
      have hlist : ((List.finRange m).map (fun j => δ j - (deg (i' j) : ℤ))).sum =
          (List.ofFn (fun j : Fin m => δ j - (deg (i' j) : ℤ))).sum := by
        rw [List.ofFn_eq_map]
      rw [hlist, List.sum_ofFn, Finset.sum_sub_distrib]
      have hp' : (corr m d (fun j => φ (i' j)) k).coeff p ≠ 0 := by simpa [hP] using hpcoeff
      have eh : (∑ j : Fin m, (deg (i' j) : ℤ)) + 2 * (∑ j : Fin m, (k j : ℤ)) + 2 * (p : ℤ) =
          2 * (D - 3 + (m : ℤ)) + degΓ d := hcorr i' p hp'
      omega
    have hprod'' : (List.ofFn fun j : Fin m => stageTwist degΓ ω degx pos
          (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
          ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))).prod =
        ((List.finRange m).map fun j => stageTwist degΓ ω degx pos
          (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
          ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))).prod := by
      rw [← hlist]
    set Q0 : Stage ω degx pos n := (List.ofFn fun j : Fin m => stageTwist degΓ ω degx pos
          (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
          ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))).prod
    have hgoal'' : (∑ j, δ j) + 2 * (∑ j, (k j : ℤ)) - 2 * (D - 3 + (m : ℤ)) - degΓ d =
        ((List.finRange m).map (fun j => δ j - (deg (i' j) : ℤ))).sum + -2 * (p : ℤ) := hgoal
    rw [hgoal'']
    have hmem : Q0 * Polynomial.aeval (stageLambda ω degx pos n 1) P ∈
        TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece (filtration ω degx pos n)
          (((List.finRange m).map (fun j => δ j - (deg (i' j) : ℤ))).sum + -2 * (p : ℤ)) := by
      have hQeq : Q0 = ((List.finRange m).map fun j => stageTwist degΓ ω degx pos
          (∑ l : Fin m, if l < j then (deg (i' l) : ℤ) else 0) n
          ((φ.baseChange (Stage ω degx pos n)).repr (t j) (i' j))).prod := hprod''
      rw [hQeq]
      exact hmul
    exact hmem
end Abstract


section Application

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ)
  (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I] [DecidableEq I]
  (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
  (φdual : I → CohomologyRing F) (N : ℕ) (c : ℕ → CohomologyRing F)
  (corr : ∀ m : ℕ, Γ → (Fin m → CohomologyRing F) → (Fin m → ℕ) → Polynomial ℂ)

/-- A pure tensor of a Laurent series with an element of a summand lies in the degree-`w` part
when the coefficient of `z^k` lies in the stage piece `w - i - 2k`. -/
theorem loopStageDegree_mem_single
    (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    (n : ℕ) (w : ℤ) (i : ℕ) (φ' : ⨁ j, V j) (hφ' : φ' ∈ DirectSum.summand ℂ V i)
    (f : LaurentSeries (Stage ω degx pos n))
    (hf : ∀ k : ℤ, f.coeff k ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) (w - (i : ℤ) - 2 * k)) :
    f ⊗ₜ[ℂ] φ' ∈ loopStageDegree degΓ ω degx pos V n w := by
  rw [loopStageDegree_eq_span]
  exact Submodule.subset_span ⟨i, φ', f, hφ', hf, rfl⟩

/-- A term `HahnSeries.single (-k₀ - 1) s ⊗ x` of the loop stage lies in the degree-`w` piece
when `s` lies in the stage piece `w - i + 2 * (k₀ + 1)` and `x` is in the summand `i`. -/
theorem loopStageDegree_mem_single_of_stage
    (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    (n : ℕ) (w : ℤ) (k₀ : ℕ) (i : ℕ) (x : ⨁ j, V j)
    (hx : x ∈ DirectSum.summand ℂ V i) (s : Stage ω degx pos n)
    (hs : s ∈ TauCeti.GradedAlgebra.quotientPiece (polyGrading degΓ degx).piece
      (filtration ω degx pos n) (w - (i : ℤ) + 2 * ((k₀ : ℤ) + 1))) :
    (HahnSeries.single (-(k₀ : ℤ) - 1) s : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] x ∈
      loopStageDegree degΓ ω degx pos V n w := by
  refine loopStageDegree_mem_single degΓ ω degx pos V n w i x hx _ fun k => ?_
  set f : LaurentSeries (Stage ω degx pos n) := HahnSeries.single (-(k₀ : ℤ) - 1) s
  have hc : f.coeff k = if k = -(k₀ : ℤ) - 1 then s else 0 := by
    rw [HahnSeries.coeff_single]
    split_ifs <;> rfl
  rw [hc]
  split_ifs with hk
  · subst hk
    have heq : w - (i : ℤ) - 2 * (-(k₀ : ℤ) - 1) = w - (i : ℤ) + 2 * ((k₀ : ℤ) + 1) := by ring
    rw [heq]; exact hs
  · exact Submodule.zero_mem _

end Application

end HodgeAtoms.QRR
