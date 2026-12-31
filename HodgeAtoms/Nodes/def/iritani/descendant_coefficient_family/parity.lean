module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity

public noncomputable section

open AlgebraicGeometry TauCeti
open CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

/-- The inclusion into a direct sum is invariant under the index cast. -/
private theorem of_recOn_eq_of {V : ℕ → Type*} [∀ n, AddCommMonoid (V n)] (a b : ℕ)
    (h : a = b) (x : V a) : DirectSum.of V b (Eq.recOn h x) = DirectSum.of V a x := by
  subst h; rfl

/-- Evaluating a direct sum inclusion at a cast index gives the cast component. -/
private theorem of_same_apply {V : ℕ → Type*} [∀ n, AddCommMonoid (V n)] {a b : ℕ}
    (h : a = b) (x : V a) : (DirectSum.of V a x) b = Eq.recOn h x := by
  subst h; exact DirectSum.of_eq_same a x

/-- A nonzero homogeneous basis element has support only at its own degree, so its component at
any other degree vanishes. -/
private theorem homogeneous_component_eq_zero {F : ℕ → Type*} [∀ n, AddCommMonoid (F n)]
    [∀ n, Module ℂ (F n)] {ι : Type*} (b : Module.Basis ι ℂ (⨁ n, F n)) (t : ι) {q n : ℕ}
    (h : ∃ x : F q, b t = DirectSum.of F q x) (hnq : n ≠ q) : (b t) n = 0 := by
  classical
  obtain ⟨x, h⟩ := h
  by_cases hx : x = 0
  · subst hx; rw [h, map_zero]; exact DirectSum.zero_apply n
  · have hsupp : (DirectSum.of F q x).support = {q} :=
      DirectSum.support_of (β := F) q x hx
    rw [h, ← DFinsupp.notMem_support_iff, hsupp]
    simp [Finset.mem_singleton, hnq]

/-- A basis element is nonzero. -/
private theorem basis_ne_zero' {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (t : ι) : b t ≠ 0 := by
  intro h0
  have hr := congrFun (congrArg DFunLike.coe (b.repr_self t)) t
  simp [h0] at hr

/-- Parity of a nonzero descendant-matrix coefficient in the supermonomial variable. The
descendant coefficient family of a blowup matrix, unfolded by the defining equivalence, is an
ordinary Fourier solution with a homogeneous constant input; the virtual dimension formula then
forces the parity of the monomial to be the sum, modulo two, of the row and column degrees. -/
theorem descendantCoefficientFamily_oddDegree_parity (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {K : Type} [Fintype K] [LinearOrder K] (degree : K → ℤ) (p : K → ZMod 2)
    {Λ : Type} [AddCommGroup Λ] (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (u : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (M : Matrix K K (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (PowerSeries (LaurentSeries ℂ))
        (PowerSeries (LaurentSeries ℂ)))) D energy))
    (hdesc : IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M)
    (hb : ∀ i, ∃ (q : ℕ) (x : _), b i = DirectSum.of _ q x ∧ (q : ZMod 2) = p i)
    (hparity : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (δ : K → ℕ) (hhom : ∀ i, ∃ x, b i = DirectSum.of _ (δ i) x)
    (i j : K) (d' : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ)
    (hne : ((PowerSeries.coeff n (((M i j).coeff d').coeff m)).coeff k) ≠ 0) :
    (TauCeti.oddDegree p m : ZMod 2) = (δ i : ZMod 2) + (δ j : ZMod 2) := by
  let V : ℕ → Type _ := fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  have hdesc' := (isDescendantPowerSeriesEvaluation_iff Y b degree p D energy exponent
    character u M).mp hdesc
  obtain ⟨δ₂, hhom₂, hfam⟩ := (isDescendantCoefficientFamily_iff Y b degree p D energy
    exponent character u _).mp hdesc'
  have hhom₂V : ∀ a, ∃ x, b a = DirectSum.of V (δ₂ a) x := hhom₂
  have hbV : ∀ a, ∃ (q : ℕ) (x : V q), b a = DirectSum.of V q x ∧ (q : ZMod 2) = p a :=
    fun a => hb a
  have hdeg_eq : ∀ (t : K) (q₁ q₂ : ℕ),
      (∃ x, b t = DirectSum.of V q₁ x) → (∃ x, b t = DirectSum.of V q₂ x) → q₁ = q₂ := by
    classical
    intro t q₁ q₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
    by_contra hneq
    have hx₁ne : x₁ ≠ 0 := fun h0 => basis_ne_zero' b t (by rw [h₁, h0, map_zero])
    have hx₂ne : x₂ ≠ 0 := fun h0 => basis_ne_zero' b t (by rw [h₂, h0, map_zero])
    have hs₁ : (b t).support = {q₁} := by
      rw [h₁]; exact DirectSum.support_of (β := V) q₁ x₁ hx₁ne
    have hs₂ : (b t).support = {q₂} := by
      rw [h₂]; exact DirectSum.support_of (β := V) q₂ x₂ hx₂ne
    rw [hs₁] at hs₂
    have hq₂ : q₂ = q₁ := by
      have h := Finset.mem_singleton_self q₂
      rw [← hs₂] at h
      exact Finset.mem_singleton.mp h
    exact hneq hq₂.symm
  have hδ : ∀ t, δ₂ t = δ t := fun t => hdeg_eq t (δ₂ t) (δ t) (hhom₂V t) (hhom t)
  have hδp : ∀ t, (δ₂ t : ZMod 2) = p t := fun t => by
    obtain ⟨q, y, hy, hpy⟩ := hbV t
    have hq : q = δ₂ t := hdeg_eq t q (δ₂ t) ⟨y, hy⟩ (hhom₂V t)
    rw [← hq]; exact hpy
  have hτ : ∀ (l : Λ × ℤ) (m : K →₀ ℕ) (n₀ : ℕ),
      ((fun l m => if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0) l m) n₀ ≠ 0 →
      (TauCeti.oddDegree p m : ZMod 2) = (n₀ : ZMod 2) := by
    classical
    intro l m n₀ hn
    dsimp only at hn
    by_cases h : l.1 ∈ D
    · rw [dif_pos h, DirectSum.sum_apply] at hn
      obtain ⟨a, ha⟩ : ∃ a : K,
          (((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a) n₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hn (Finset.sum_eq_zero fun a _ => hall a)
      rw [DirectSum.smul_apply] at ha
      have hsmul : (b a) n₀ ≠ 0 := fun h0 => ha (by rw [h0, smul_zero])
      have hsc : (((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2 ≠ 0 :=
        fun h0 => ha (by rw [h0, zero_smul])
      have hLS : ((u a).coeff ⟨l.1, h⟩).coeff m ≠ 0 := fun h0 => hsc (by rw [h0]; simp)
      have hpar := hparity a ⟨l.1, h⟩ m hLS
      obtain ⟨q, y, hy, hpy⟩ := hbV a
      have hn0 : n₀ = q := by
        by_contra hnq
        have hyne : y ≠ 0 := fun h0 => by
          apply hsmul
          rw [hy, h0, map_zero, DirectSum.zero_apply]
        have hsupp : (b a).support = {q} := by
          rw [hy]; exact DirectSum.support_of (β := V) q y hyne
        have hmem : n₀ ∈ (b a).support := DFinsupp.mem_support_iff.mpr hsmul
        rw [hsupp] at hmem
        exact hnq (Finset.mem_singleton.mp hmem)
      rw [hpar, hn0, hpy]
    · rw [dif_neg h, DirectSum.zero_apply] at hn
      exact absurd hn (by simp)
  have h_zle : (-(n : ℤ)) ≤ 0 := neg_nonpos.mpr (Int.natCast_nonneg n)
  have h_toNat : (-(-(n : ℤ))).toNat = n := by simp
  have hd' : (⟨d'.val, d'.property⟩ : D) = d' := Subtype.ext rfl
  set B : K → ℂ := fun i' => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ₂ i') *
    (PowerSeries.coeff n (((M i' j).coeff d').coeff m)).coeff k with hB
  have hscalar : ∀ i' : K, (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ₂ i') *
      (if -(n : ℤ) ≤ 0 then (PowerSeries.coeff (-(-(n : ℤ))).toNat
        (((M i' j).coeff ⟨d'.val, d'.property⟩).coeff m)).coeff k else 0) = B i' := by
    intro i'
    rw [if_pos h_zle, h_toNat, hd']
  have hcomp : ∀ n₀ : ℕ,
      ((fun l m z => if h : l.1 ∈ D then ∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m *
          δ₂ i') * (if z ≤ 0 then (PowerSeries.coeff (-z).toNat
            (((M i' j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2 else 0)) • b i' else 0)
        (d'.val, k) m (-(n : ℤ))) n₀
      = ∑ i' ∈ Finset.filter (fun i' => δ₂ i' = n₀) Finset.univ, B i' • (b i') n₀ := by
    intro n₀
    dsimp only
    rw [dif_pos d'.property, DirectSum.sum_apply]
    simp_rw [DirectSum.smul_apply, hscalar]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' => δ₂ i' = n₀)
      (fun i' => B i' • (b i') n₀)]
    have hnil : ∑ i' ∈ Finset.filter (fun i' => ¬ δ₂ i' = n₀) Finset.univ,
        B i' • (b i') n₀ = 0 := by
      refine Finset.sum_eq_zero fun i' hi' => ?_
      rw [Finset.mem_filter] at hi'
      obtain ⟨_, hne⟩ := hi'
      obtain ⟨x, hx⟩ := hhom₂V i'
      rw [homogeneous_component_eq_zero (F := V) b i' ⟨x, hx⟩ (fun h => hne h.symm),
        smul_zero]
    rw [hnil, add_zero]
  set n₀ := δ₂ i with hn₀
  have hne' : ((fun l m z => if h : l.1 ∈ D then ∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m *
        δ₂ i') * (if z ≤ 0 then (PowerSeries.coeff (-z).toNat
          (((M i' j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2 else 0)) • b i' else 0)
      (d'.val, k) m (-(n : ℤ))) n₀ ≠ 0 := by
    rw [hcomp]
    intro hzero
    have h0 := congrArg (DirectSum.lof ℂ ℕ V n₀) hzero
    rw [map_zero, map_sum] at h0
    have h1 : ∑ i' ∈ Finset.filter (fun i' => δ₂ i' = n₀) Finset.univ,
        DirectSum.lof ℂ ℕ V n₀ (B i' • (b i') n₀)
        = ∑ i' ∈ Finset.filter (fun i' => δ₂ i' = n₀) Finset.univ, B i' • b i' := by
      refine Finset.sum_congr rfl fun i' hi' => ?_
      rw [Finset.mem_filter] at hi'
      obtain ⟨_, hd⟩ := hi'
      obtain ⟨x, hx⟩ := hhom₂V i'
      rw [map_smul]
      congr 1
      rw [hx, of_same_apply hd, DirectSum.lof_eq_of]
      exact of_recOn_eq_of (V := V) (δ₂ i') n₀ hd x
    rw [h1] at h0
    have h2 := congrArg (Module.Basis.repr b) h0
    rw [map_zero, map_sum] at h2
    simp_rw [map_smul, b.repr_self] at h2
    have h3' := congrArg (Finsupp.lapply (α := K) (M := ℂ) (R := ℂ) i) h2
    rw [map_zero, map_sum] at h3'
    simp_rw [map_smul, Finsupp.lapply_apply, Finsupp.single_apply] at h3'
    have hsingle : ∀ i' ∈ Finset.filter (fun i' => δ₂ i' = n₀) Finset.univ,
        i' ≠ i → B i' • (if i' = i then (1 : ℂ) else 0) = 0 := by
      intro i' _ hne
      rw [if_neg (fun h => hne h), smul_zero]
    rw [Finset.sum_eq_single i hsingle
      (fun hi => False.elim (hi ((Finset.mem_filter (p := fun i' => δ₂ i' = n₀)
        (s := Finset.univ)).mpr ⟨Finset.mem_univ i, hn₀.symm⟩))),
      if_pos rfl, smul_eq_mul, mul_one] at h3'
    rw [hB] at h3'
    dsimp only at h3'
    exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hne h3'
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let bN := b.reindex eK
  let degN : Fin (Fintype.card K) → ℕ := fun a => δ₂ (eK.symm a)
  have hbN : ∀ a, ∃ c, bN a = DirectSum.of V (degN a) c := fun a => by
    obtain ⟨x, hx⟩ := hhom₂V (eK.symm a)
    exact ⟨x, by rw [Module.Basis.reindex_apply]; exact hx⟩
  have hv : (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
        @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (l = 0 ∧ m = 0)
        (@instDecidableAnd (l = 0) (m = 0) (instDecidableEqProd l 0)
          (Finsupp.instDecidableEq m 0))
        (Polynomial.C (b j)) 0)
      = (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
        @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (l = 0 ∧ m = 0)
        (@instDecidableAnd (l = 0) (m = 0) (Classical.propDecidable (l = 0))
          (Finsupp.instDecidableEq m 0))
        (Polynomial.C (b j)) 0) := by
    funext l m
    congr 1
  have hProp (out : (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
      OrdinaryFourierSolutionValue Y degree exponent character
        (fun l m => if h : l.1 ∈ D then
          ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
        (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
          @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
          (l = 0 ∧ m = 0)
          (@instDecidableAnd (l = 0) (m = 0) (instDecidableEqProd l 0)
            (Finsupp.instDecidableEq m 0))
          (Polynomial.C (b j)) 0)
        out
      = OrdinaryFourierSolutionValue Y degree exponent character
        (fun l m => if h : l.1 ∈ D then
          ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
        (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
          @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
          (l = 0 ∧ m = 0)
          (@instDecidableAnd (l = 0) (m = 0) (Classical.propDecidable (l = 0))
            (Finsupp.instDecidableEq m 0))
          (Polynomial.C (b j)) 0)
        out := by
    rw [hv]
  have ho : OrdinaryFourierSolutionValue Y degree exponent character
      (fun l m => if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) =>
        @ite (Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (l = 0 ∧ m = 0)
        (@instDecidableAnd (l = 0) (m = 0) (Classical.propDecidable (l = 0))
          (Finsupp.instDecidableEq m 0))
        (Polynomial.C (b j)) 0) _ :=
    hProp _ ▸ hfam j
  have hpar' := ordinaryFourierSolutionValue_column_parity Y degree p exponent character
    _ hτ bN degN hbN (b j) (δ₂ j) (hhom₂V j) _ ho (d'.val, k) m (-(n : ℤ)) (δ₂ i) hne'
  rw [hδ i, hδ j] at hpar'
  exact hpar'
end HodgeAtoms
