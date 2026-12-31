module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_value_def.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_reindex
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import Mathlib.Topology.Algebra.InfiniteSum.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- A convergent ordinary Fourier solution value written in powers of the ramified variable
comes from a value in powers of the original variable: the converse of
`ordinaryFourierSolutionConvergentValue_reindex`. -/
theorem ordinaryFourierSolutionConvergentValue_of_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (r : ℕ) (hr : 2 ≤ r) (shift : ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    {τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionConvergentValue Y bulkDegree
      (fun d => ((exponent d).1,
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * (exponent d).2))
      (centerRamifiedReindex r hr 0 τ)
      (centerRamifiedReindex r hr shift v)
      (centerRamifiedReindex r hr shift out)) :
    OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out := by
  let sl : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)
  have hsl : sl ≠ 0 := ramificationSlope_ne_zero r hr
  let E : (L × ℤ) →+ (L × ℤ) :=
    { toFun := fun x => (x.1, sl * x.2)
      map_zero' := Prod.ext rfl (mul_zero sl)
      map_add' := fun x y => Prod.ext rfl (mul_add sl x.2 y.2) }
  have hE : Function.Injective E := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hEq
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (mul_left_cancel₀ hsl hEq.2)
  let fShift : L × ℤ → L × ℤ := fun x => (x.1, shift + sl * x.2)
  have hfShift : Function.Injective fShift := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hEq
    simp only [fShift, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (mul_left_cancel₀ hsl (add_left_cancel hEq.2))
  have hfShift_eq : ∀ x : L × ℤ, fShift x = E x + ((0 : L), shift) := fun x => by
    apply Prod.ext <;> simp [fShift, E, add_comm]
  have hfShift_sub : ∀ x : L × ℤ, fShift x - ((0 : L), shift) = E x := fun x => by
    rw [hfShift_eq x, add_sub_cancel_right]
  let ι : ((L × ℤ) × ℕ) →+ ((L × ℤ) × ℤ) :=
    { toFun := fun p => (p.1, (p.2 : ℤ))
      map_zero' := Prod.ext rfl rfl
      map_add' := fun p q => Prod.ext rfl (Int.natCast_add p.2 q.2) }
  have hι : Function.Injective ι := by
    rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ hEq
    simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (Int.ofNat.inj hEq.2)
  let ε : ((L × ℤ) × ℕ) →+ ((L × ℤ) × ℤ) :=
    { toFun := fun p => (E p.1, (p.2 : ℤ))
      map_zero' := Prod.ext E.map_zero rfl
      map_add' := fun p q => Prod.ext (E.map_add p.1 q.1) (Int.natCast_add p.2 q.2) }
  have hε : Function.Injective ε := by
    rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ hEq
    simp only [ε, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext (hE hEq.1) (Int.ofNat.inj hEq.2)
  have hre0 : centerRamifiedReindex r hr 0 τ = Function.extend (E : L × ℤ → L × ℤ) τ 0 := by
    rw [centerRamifiedReindex_def]
    congr 1
    funext y
    exact Prod.ext rfl (zero_add _)
  have hreShift_v : centerRamifiedReindex r hr shift v =
      Function.extend (fShift : L × ℤ → L × ℤ) v 0 := by
    rw [centerRamifiedReindex_def]
  have hreShift_out : centerRamifiedReindex r hr shift out =
      Function.extend (fShift : L × ℤ → L × ℤ) out 0 := by
    rw [centerRamifiedReindex_def]
  obtain ⟨parts', hval', hsum'⟩ :=
    (ordinaryFourierSolutionConvergentValue_iff Y bulkDegree
      (fun d => ((exponent d).1, sl * (exponent d).2))
      (centerRamifiedReindex r hr 0 τ)
      (centerRamifiedReindex r hr shift v)
      (centerRamifiedReindex r hr shift out)).mp h
  have hval1 := ordinaryFourierSolutionValue_extend Y bulkDegree
    (fun d => (((exponent d).1, sl * (exponent d).2), (0 : ℕ)))
    (fun _ => 1) ι hι hval'
  let δ : (L × ℤ) × ℤ := (((0 : L), shift), (0 : ℤ))
  have hval2 := ordinaryFourierSolutionValue_shift Y bulkDegree
    (fun d => ι (((exponent d).1, sl * (exponent d).2), (0 : ℕ)))
    (fun _ => 1) _ (-δ) hval1
  let cond : (L × ℤ) × ℕ → (J →₀ ℕ) → ℕ := fun l m =>
    @ite ℕ (l.1 = 0 ∧ m = 0)
      (@instDecidableAnd (l.1 = 0) (m = 0)
        (Classical.propDecidable (l.1 = 0))
        (inferInstance : Decidable (m = 0))) 1 0
  have hτoff : ∀ p : (L × ℤ) × ℤ, p ∉ Set.range ε →
      Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
        (fun l m => if l.2 = cond l m then
          centerRamifiedReindex r hr 0 τ l.1 m else 0) 0 p = 0 := by
    intro p hp
    by_cases hpι : p ∈ Set.range ι
    · obtain ⟨q, hq⟩ := hpι
      rcases q with ⟨x, n⟩
      have hxE : x ∉ Set.range E := by
        intro hx
        obtain ⟨y, hy⟩ := hx
        apply hp
        refine ⟨(y, n), ?_⟩
        rw [← hq]
        change (E y, (n : ℤ)) = (x, (n : ℤ))
        rw [hy]
      rw [← hq, hι.extend_apply]
      funext m
      dsimp only
      have hzero : centerRamifiedReindex r hr 0 τ x m = 0 := by
        rw [hre0]
        have hnot : ¬ ∃ y : L × ℤ, (E : L × ℤ → L × ℤ) y = x := by
          intro hy
          obtain ⟨y, hy⟩ := hy
          exact hxE ⟨y, hy⟩
        rw [Function.extend_apply' _ _ _ hnot]
        simp
      by_cases hcond : n = cond (x, n) m
      · rw [ite_eq_left hcond, hzero]
        simp
      · rw [ite_eq_right hcond]
        simp
    · have hnot : ¬ ∃ q : (L × ℤ) × ℕ,
          (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ)) q = p := by
        intro hq
        exact hpι ⟨hq.choose, hq.choose_spec⟩
      rw [Function.extend_apply' _ _ _ hnot]
      rfl
  have hvoff : ∀ p : (L × ℤ) × ℤ, p ∉ Set.range ε →
      Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
        (fun l m => if l.2 = 0 then centerRamifiedReindex r hr shift v l.1 m else 0) 0
        (p - (-δ)) = 0 := by
    intro p hp
    rw [sub_neg_eq_add]
    by_cases hpι : p + δ ∈ Set.range ι
    · obtain ⟨⟨x, n⟩, hxEq⟩ := hpι
      have hp_eq : p = (x - ((0 : L), shift), (n : ℤ)) := by
        apply Prod.ext
        · have h1 := congrArg Prod.fst hxEq
          simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, δ, Prod.fst_add] at h1
          rw [h1, add_sub_cancel_right]
        · have h2 := congrArg Prod.snd hxEq
          simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, δ, Prod.snd_add, add_zero] at h2
          change p.2 = (n : ℤ)
          exact h2.symm
      have hxnot : x ∉ Set.range fShift := by
        intro hx
        obtain ⟨w, hw⟩ := hx
        apply hp
        refine ⟨(w, n), ?_⟩
        rw [hp_eq, ← hw]
        apply Prod.ext
        · change E w = fShift w - ((0 : L), shift)
          exact (hfShift_sub w).symm
        · rfl
      rw [← hxEq, hι.extend_apply]
      funext m
      dsimp only
      have hzero : centerRamifiedReindex r hr shift v x m = 0 := by
        rw [hreShift_v]
        have hnot : ¬ ∃ y : L × ℤ, (fShift : L × ℤ → L × ℤ) y = x := by
          intro hy
          obtain ⟨y, hy⟩ := hy
          exact hxnot ⟨y, hy⟩
        rw [Function.extend_apply' _ _ _ hnot]
        simp
      by_cases hn : n = 0
      · simp [hn, hzero]
      · simp [hn]
    · have hnot : ¬ ∃ q : (L × ℤ) × ℕ,
          (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ)) q = p + δ := by
        intro hq
        exact hpι ⟨hq.choose, hq.choose_spec⟩
      rw [Function.extend_apply' _ _ _ hnot]
      rfl
  have hval3 := ordinaryFourierSolutionValue_restrict Y bulkDegree
    (fun d => (exponent d, (0 : ℕ))) (fun _ => 1) ε hε hτoff hvoff hval2
  have hεδ : ∀ (x : L × ℤ) (n : ℕ), ε (x, n) - (-δ) = ι (fShift x, n) := by
    intro x n
    rw [sub_neg_eq_add]
    apply Prod.ext
    · change E x + ((0 : L), shift) = fShift x
      exact (hfShift_eq x).symm
    · change (n : ℤ) + 0 = (n : ℤ)
      exact add_zero _
  have hτeq :
      (Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
        (fun l m => if l.2 = cond l m then
          centerRamifiedReindex r hr 0 τ l.1 m else 0) 0 ∘ ε) =
      (fun l : (L × ℤ) × ℕ => fun m : J →₀ ℕ =>
        if l.2 = cond l m then τ l.1 m else 0) := by
    funext l m
    rcases l with ⟨x, n⟩
    change Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
      (fun l m => if l.2 = cond l m then
        centerRamifiedReindex r hr 0 τ l.1 m else 0) 0 (ε (x, n)) m = _
    rw [show ε (x, n) = ι (E x, n) from rfl, hι.extend_apply]
    dsimp only
    have hcond_eq : cond (E x, n) m = cond (x, n) m := by
      have hEx0 : E x = 0 ↔ x = 0 := map_eq_zero_iff E hE
      dsimp only [cond]
      by_cases hxm : x = 0 ∧ m = 0
      · have hExm : E x = 0 ∧ m = 0 := ⟨hEx0.mpr hxm.1, hxm.2⟩
        simp [hxm]
      · have hExm : ¬ (E x = 0 ∧ m = 0) := fun h' => hxm ⟨hEx0.mp h'.1, h'.2⟩
        simp [hxm, hExm]
    rw [hcond_eq]
    by_cases hn : n = cond (x, n) m
    · simp only [ite_eq_left hn]
      rw [hre0, hE.extend_apply]
    · simp [hn]
  have hveq :
      ((fun l : (L × ℤ) × ℤ => Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
        (fun l m => if l.2 = 0 then centerRamifiedReindex r hr shift v l.1 m else 0) 0
        (l - (-δ))) ∘ ε) =
      (fun l : (L × ℤ) × ℕ => fun m : J →₀ ℕ =>
        if l.2 = 0 then v l.1 m else 0) := by
    funext l m
    rcases l with ⟨x, n⟩
    change Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
      (fun l m => if l.2 = 0 then centerRamifiedReindex r hr shift v l.1 m else 0) 0
      (ε (x, n) - (-δ)) m = (if n = 0 then v x m else 0)
    rw [hεδ x n, hι.extend_apply]
    dsimp only
    by_cases hn : n = 0
    · simp only [ite_eq_left hn]
      rw [hreShift_v, hfShift.extend_apply]
    · simp [hn]
  let parts : (L × ℤ) × ℕ → (J →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun l m z => parts' (fShift l.1, l.2) m z
  have houteq :
      ((fun l : (L × ℤ) × ℤ => Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ))
        parts' 0 (l - (-δ))) ∘ ε) = parts := by
    funext l m z
    rcases l with ⟨x, n⟩
    change Function.extend (ι : ((L × ℤ) × ℕ) → ((L × ℤ) × ℤ)) parts' 0
      (ε (x, n) - (-δ)) m z = parts' (fShift x, n) m z
    rw [hεδ x n, hι.extend_apply]
  have hval := hval3
  rw [hτeq, hveq, houteq] at hval
  have hsum : ∀ (l : L × ℤ) (m : J →₀ ℕ) (z : ℤ)
      (coordinate : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ),
      HasSum (fun n : ℕ => coordinate (parts (l, n) m z)) (coordinate (out l m z)) := by
    intro l m z coordinate
    have h1 := hsum' (fShift l) m z coordinate
    have hout : centerRamifiedReindex r hr shift out (fShift l) = out l := by
      rw [hreShift_out]
      exact hfShift.extend_apply out 0 l
    rw [hout] at h1
    simpa [parts] using h1
  rw [ordinaryFourierSolutionConvergentValue_iff]
  exact ⟨parts, hval, hsum⟩

end HodgeAtoms
