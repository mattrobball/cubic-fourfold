module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.algebraic_on_adjoin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.cone_bulk_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import Mathlib.Tactic.NoncommRing

public section

namespace HodgeAtoms

/-- A bulk-free substitution by a degree-preserving linear substitution of bulk coordinates
intertwines the bulk derivative in label `j α` with the corresponding linear combination of
bulk derivatives. -/
theorem bulkDerivative_bulkLinearSubstitution_algEquiv
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (θ : T ≃ₐ[ℂ] T)
    (hθ : IsBulkFreeSubstitution ops θ.toAlgHom (bulkLinearSubstitution b j M))
    (α : Fin (L + 1)) (x : T) :
    ops.bulkDerivative (j α) (θ x) =
      θ (∑ β, M β α • ops.bulkDerivative (j β) x) := by
  have hc := bulkFreeCoordinatesDense ops
  letI : ContinuousAdd T := hc.1
  letI : ContinuousConstSMul ℂ T := hc.2.1
  letI : T2Space T := hc.2.2.1
  have hdense := hc.2.2.2
  have hθcont : Continuous (θ : T → T) := hθ.1.1
  let G : Set T :=
    {y : T | (∀ k, ops.bulkDerivative k y = 0) ∧ ops.parity y = y} ∪ Set.range b
  have hf : Continuous fun y : T => ops.bulkDerivative (j α) (θ y) :=
    (ops.bulkDerivative_continuous (j α)).comp hθcont
  have hg : Continuous fun y : T =>
      θ (∑ β, M β α • ops.bulkDerivative (j β) y) := by
    refine hθcont.comp ?_
    have hsum : ∀ s : Finset (Fin (L + 1)),
        Continuous fun y : T => ∑ β ∈ s, M β α • ops.bulkDerivative (j β) y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert β s hβ ih =>
        have hβsum : (fun y : T => ∑ β' ∈ insert β s,
              M β' α • ops.bulkDerivative (j β') y) =
            fun y : T => M β α • ops.bulkDerivative (j β) y +
              ∑ β' ∈ s, M β' α • ops.bulkDerivative (j β') y := by
          funext y
          rw [Finset.sum_insert hβ]
        rw [hβsum]
        exact ((ops.bulkDerivative_continuous (j β)).const_smul (M β α)).add ih
    simpa using hsum Finset.univ
  have hEqOn : Set.EqOn
      (fun y : T => ops.bulkDerivative (j α) (θ y))
      (fun y : T => θ (∑ β, M β α • ops.bulkDerivative (j β) y))
      (Algebra.adjoin ℂ G : Set T) := by
    intro y hy
    change ops.bulkDerivative (j α) (θ y) =
      θ (∑ β, M β α • ops.bulkDerivative (j β) y)
    obtain ⟨-, hder⟩ :=
      bulkDerivative_linearSubstitution_on_adjoin ops j hj M hM hθ α y hy
    have hder' : ops.bulkDerivative (j α) (θ y) =
        ∑ β, M β α • θ (ops.bulkDerivative (j β) y) := by
      simpa using hder
    rw [hder']
    simp only [map_sum, map_smul]
  have hEq := Continuous.ext_on hdense hf hg hEqOn
  exact congrFun hEq x

/-- A bulk-free substitution intertwines every curve derivation of the completed
Laurent cone-and-bulk algebra. -/
theorem curveDerivation_bulkLinearSubstitution_algEquiv
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (θ : T ≃ₐ[ℂ] T)
    (hθ : IsBulkFreeSubstitution ops θ.toAlgHom (bulkLinearSubstitution b j M))
    (χ : C →+ ℂ) (w : ℂ) (x : T) :
    ops.curveDerivation χ w (θ x) = θ (ops.curveDerivation χ w x) := by
  classical
  obtain ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, c, hcoat,
    hcoords, hscalar, hreflect, hparity, hzEulerAct, hbulkDeriv, hcurveAct⟩ := ops.actual
  have hc := bulkFreeCoordinatesDense ops
  letI : ContinuousAdd T := hc.1
  letI : ContinuousConstSMul ℂ T := hc.2.1
  letI : T2Space T := hc.2.2.1
  haveI : ContinuousSub T := ⟨by
    have h : Continuous fun p : T × T => p.1 + (-1 : ℂ) • p.2 :=
      continuous_add.comp (continuous_fst.prodMk
        ((ContinuousConstSMul.continuous_const_smul (-1 : ℂ)).comp continuous_snd))
    simpa only [sub_eq_add_neg, neg_one_smul] using h⟩
  have hθcont : Continuous (θ : T → T) := hθ.1.1
  have hθfix_s : ∀ f : laur.1, θ (s f) = s f :=
    fun f => hθ.2 (s f) (fun k => hbulkDeriv k f)
  let D : T →ₗ[ℂ] T := ops.curveDerivation χ w
  let P : T →ₗ[ℂ] T :=
    D.comp θ.toAlgHom.toLinearMap - θ.toAlgHom.toLinearMap.comp D
  have hP_cont : Continuous P := by
    have h1 : Continuous fun y : T => D (θ y) :=
      (ops.curveDerivation_continuous χ w).comp hθcont
    have h2 : Continuous fun y : T => θ (D y) :=
      hθcont.comp (ops.curveDerivation_continuous χ w)
    change Continuous (fun y : T => D (θ y) - θ (D y))
    exact h1.sub h2
  have hP_mul : ∀ x y : T, P (x * y) = P x * θ y + θ x * P y := by
    intro x y
    have hθmul : θ (x * y) = θ x * θ y := map_mul θ x y
    change D (θ (x * y)) - θ (D (x * y)) =
      (D (θ x) - θ (D x)) * θ y + θ x * (D (θ y) - θ (D y))
    rw [hθmul]
    have hDθ : D (θ x * θ y) = D (θ x) * θ y + θ x * D (θ y) :=
      ops.curveDerivation_mul χ w (θ x) (θ y)
    have hDxy : D (x * y) = D x * y + x * D y :=
      ops.curveDerivation_mul χ w x y
    rw [hDθ, hDxy, map_add,
      show θ (D x * y) = θ (D x) * θ y from map_mul θ (D x) y,
      show θ (x * D y) = θ x * θ (D y) from map_mul θ x (D y)]
    noncomm_ring
  have hP_s : ∀ f : laur.1, P (s f) = 0 := by
    intro f
    obtain ⟨f', -, hDf⟩ := hcurveAct χ w f
    change D (θ (s f)) - θ (D (s f)) = 0
    rw [hθfix_s f, hDf, hθfix_s f', sub_self]
  have hP_Q : ∀ cc : C, P (Q cc) = 0 := by
    intro cc
    have hθQ : θ (Q cc) = Q cc := by simpa using hθ.1.2.2.2.1 cc
    change D (θ (Q cc)) - θ (D (Q cc)) = 0
    rw [hθQ, ops.curveDerivation_Q χ w cc, map_smul, hθQ, sub_self]
  have hP_b : ∀ k : {k : ℕ // 0 < k}, P (b k) = 0 := by
    intro k
    have hθb : θ (b k) = bulkLinearSubstitution b j M k := by
      simpa using hθ.1.2.2.2.2 k
    have hDθb : D (θ (b k)) = 0 := by
      rw [hθb]
      by_cases hk : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hk
        rw [← hγ, bulkLinearSubstitution_apply_of_mem b j M hj γ]
        simp [D, ops.curveDerivation_b]
      · rw [bulkLinearSubstitution_apply_of_not_mem b j M k hk, ops.curveDerivation_b]
    change D (θ (b k)) - θ (D (b k)) = 0
    rw [hDθb, ops.curveDerivation_b, map_zero, sub_self]
  have hP0 := laurentConeBulk_twisted_map_eq_zero degA laur degC wt data hcoords s hscalar
    P hP_cont (fun y => θ y) (fun y => θ y) hP_mul hP_s hP_Q hP_b
  have hx : P x = 0 := by rw [hP0]; rfl
  have hx' : D (θ x) - θ (D x) = 0 := hx
  exact sub_eq_zero.mp hx'

/-- A bulk-free substitution intertwines the Euler derivation `z∂_z` of the completed
Laurent cone-and-bulk algebra. -/
theorem zEuler_bulkLinearSubstitution_algEquiv
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (θ : T ≃ₐ[ℂ] T)
    (hθ : IsBulkFreeSubstitution ops θ.toAlgHom (bulkLinearSubstitution b j M))
    (x : T) :
    ops.zEuler (θ x) = θ (ops.zEuler x) := by
  classical
  obtain ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, c, hcoat,
    hcoords, hscalar, hreflect, hparity, hzEulerAct, hbulkDeriv, hcurveAct⟩ := ops.actual
  have hc := bulkFreeCoordinatesDense ops
  letI : ContinuousAdd T := hc.1
  letI : ContinuousConstSMul ℂ T := hc.2.1
  letI : T2Space T := hc.2.2.1
  haveI : ContinuousSub T := ⟨by
    have h : Continuous fun p : T × T => p.1 + (-1 : ℂ) • p.2 :=
      continuous_add.comp (continuous_fst.prodMk
        ((ContinuousConstSMul.continuous_const_smul (-1 : ℂ)).comp continuous_snd))
    simpa only [sub_eq_add_neg, neg_one_smul] using h⟩
  have hθcont : Continuous (θ : T → T) := hθ.1.1
  have hθfix_s : ∀ f : laur.1, θ (s f) = s f :=
    fun f => hθ.2 (s f) (fun k => hbulkDeriv k f)
  let D : T →ₗ[ℂ] T := ops.zEuler
  let P : T →ₗ[ℂ] T :=
    D.comp θ.toAlgHom.toLinearMap - θ.toAlgHom.toLinearMap.comp D
  have hP_cont : Continuous P := by
    have h1 : Continuous fun y : T => D (θ y) :=
      ops.zEuler_continuous.comp hθcont
    have h2 : Continuous fun y : T => θ (D y) :=
      hθcont.comp ops.zEuler_continuous
    change Continuous (fun y : T => D (θ y) - θ (D y))
    exact h1.sub h2
  have hP_mul : ∀ x y : T, P (x * y) = P x * θ y + θ x * P y := by
    intro x y
    have hθmul : θ (x * y) = θ x * θ y := map_mul θ x y
    change D (θ (x * y)) - θ (D (x * y)) =
      (D (θ x) - θ (D x)) * θ y + θ x * (D (θ y) - θ (D y))
    rw [hθmul]
    have hDθ : D (θ x * θ y) = D (θ x) * θ y + θ x * D (θ y) :=
      ops.zEuler_mul (θ x) (θ y)
    have hDxy : D (x * y) = D x * y + x * D y :=
      ops.zEuler_mul x y
    rw [hDθ, hDxy, map_add,
      show θ (D x * y) = θ (D x) * θ y from map_mul θ (D x) y,
      show θ (x * D y) = θ x * θ (D y) from map_mul θ x (D y)]
    noncomm_ring
  have hP_s : ∀ f : laur.1, P (s f) = 0 := by
    intro f
    obtain ⟨f', -, hDf⟩ := hzEulerAct f
    change D (θ (s f)) - θ (D (s f)) = 0
    rw [hθfix_s f, hDf, hθfix_s f', sub_self]
  have hP_Q : ∀ cc : C, P (Q cc) = 0 := by
    intro cc
    have hθQ : θ (Q cc) = Q cc := by simpa using hθ.1.2.2.2.1 cc
    change D (θ (Q cc)) - θ (D (Q cc)) = 0
    rw [hθQ, ops.zEuler_Q cc, map_zero, sub_self]
  have hP_b : ∀ k : {k : ℕ // 0 < k}, P (b k) = 0 := by
    intro k
    have hθb : θ (b k) = bulkLinearSubstitution b j M k := by
      simpa using hθ.1.2.2.2.2 k
    have hDθb : D (θ (b k)) = 0 := by
      rw [hθb]
      by_cases hk : ∃ γ, j γ = k
      · obtain ⟨γ, hγ⟩ := hk
        rw [← hγ, bulkLinearSubstitution_apply_of_mem b j M hj γ]
        simp [D, ops.zEuler_b]
      · rw [bulkLinearSubstitution_apply_of_not_mem b j M k hk, ops.zEuler_b]
    change D (θ (b k)) - θ (D (b k)) = 0
    rw [hDθb, ops.zEuler_b, map_zero, sub_self]
  have hP0 := laurentConeBulk_twisted_map_eq_zero degA laur degC wt data hcoords s hscalar
    P hP_cont (fun y => θ y) (fun y => θ y) hP_mul hP_s hP_Q hP_b
  have hx : P x = 0 := by rw [hP0]; rfl
  have hx' : D (θ x) - θ (D x) = 0 := hx
  exact sub_eq_zero.mp hx'

end HodgeAtoms
