module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.embedding.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.representative_compatibility
import HodgeAtoms.Nodes.def.qrr_admissible_completion.degreewise_level_alg_hom
import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.BlowupCoefficientRings


theorem coneBulkCompletionData_J_cofinal_of_finite_sublevels
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt₁ wt₂ : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (hwt₁_fin : ∀ B : ℝ, {β : M | wt₁ β < B}.Finite)
    (hwt₂_fin : ∀ B : ℝ, {β : M | wt₂ β < B}.Finite)
    (data₁ : ConeBulkCompletionData ℂ S GS M degM wt₁ d)
    (data₂ : ConeBulkCompletionData ℂ S GS M degM wt₂ d) :
    (∀ n : ℕ, ∃ m : ℕ, data₁.J m ≤ data₂.J n) ∧
      (∀ n : ℕ, ∃ m : ℕ, data₂.J m ≤ data₁.J n) := by
  classical
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let SM : Type := S ⊗[ℂ] AddMonoidAlgebra ℂ M
  let P : Type := SM ⊗[ℂ] SuperPoly
  have hJB_desc : ∀ n : ℕ, (superPolyBulkFiltration ℂ d).1 (n + 1) ≤
      (superPolyBulkFiltration ℂ d).1 n :=
    (superPolyBulkFiltration ℂ d).2.2.2.2.1
  have hJB_le : ∀ {a b : ℕ}, b ≤ a → (superPolyBulkFiltration ℂ d).1 a ≤
      (superPolyBulkFiltration ℂ d).1 b := by
    intro a b hab
    induction a, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hJB_desc k).trans ih
  have hJIncl_of_bound : ∀ {m n : ℕ}, n ≤ m →
      (∀ β : M, wt₂ β < ((n + 1 : ℕ) : ℝ) → wt₁ β < ((m + 1 : ℕ) : ℝ)) →
      data₁.J m ≤ data₂.J n := by
    intro m n hmn hbound x hx
    have hx_span : x ∈ Submodule.span ℂ {p : P |
        ∃ (s : S) (m0 : AddMonoidAlgebra ℂ M) (b : _),
          p = (s ⊗ₜ[ℂ] m0) ⊗ₜ[ℂ] b ∧
          (m0 ∈ AddMonoidAlgebra.supported ℂ ℂ
              {β : M | ((m + 1 : ℕ) : ℝ) ≤ wt₁ β} ∨
            b ∈ (superPolyBulkFiltration ℂ d).1 m)} := by
      have h := data₁.J_eq m
      have hx' : x ∈ (data₁.J m).restrictScalars ℂ := hx
      rwa [h] at hx'
    change x ∈ (data₂.J n).restrictScalars ℂ
    refine Submodule.span_induction
      (p := fun p _ => p ∈ (data₂.J n).restrictScalars ℂ) ?_ ?_ ?_ ?_ hx_span
    · rintro p ⟨s, m0, b, rfl, hm | hb⟩
      · rw [data₂.J_eq n]
        refine Submodule.subset_span ⟨s, m0, b, rfl, Or.inl ?_⟩
        rw [AddMonoidAlgebra.mem_supported] at hm ⊢
        intro β hβ
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ wt₁ β := hm hβ
        have h2 : ¬ wt₂ β < ((n + 1 : ℕ) : ℝ) := by
          intro hlt
          exact not_lt_of_ge h1 (hbound β hlt)
        exact le_of_not_gt h2
      · rw [data₂.J_eq n]
        refine Submodule.subset_span ⟨s, m0, b, rfl, Or.inr ?_⟩
        exact hJB_le hmn hb
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha
  have hJIncl_of_bound' : ∀ {m n : ℕ}, n ≤ m →
      (∀ β : M, wt₁ β < ((n + 1 : ℕ) : ℝ) → wt₂ β < ((m + 1 : ℕ) : ℝ)) →
      data₂.J m ≤ data₁.J n := by
    intro m n hmn hbound x hx
    have hx_span : x ∈ Submodule.span ℂ {p : P |
        ∃ (s : S) (m0 : AddMonoidAlgebra ℂ M) (b : _),
          p = (s ⊗ₜ[ℂ] m0) ⊗ₜ[ℂ] b ∧
          (m0 ∈ AddMonoidAlgebra.supported ℂ ℂ
              {β : M | ((m + 1 : ℕ) : ℝ) ≤ wt₂ β} ∨
            b ∈ (superPolyBulkFiltration ℂ d).1 m)} := by
      have h := data₂.J_eq m
      have hx' : x ∈ (data₂.J m).restrictScalars ℂ := hx
      rwa [h] at hx'
    change x ∈ (data₁.J n).restrictScalars ℂ
    refine Submodule.span_induction
      (p := fun p _ => p ∈ (data₁.J n).restrictScalars ℂ) ?_ ?_ ?_ ?_ hx_span
    · rintro p ⟨s, m0, b, rfl, hm | hb⟩
      · rw [data₁.J_eq n]
        refine Submodule.subset_span ⟨s, m0, b, rfl, Or.inl ?_⟩
        rw [AddMonoidAlgebra.mem_supported] at hm ⊢
        intro β hβ
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ wt₂ β := hm hβ
        have h2 : ¬ wt₁ β < ((n + 1 : ℕ) : ℝ) := by
          intro hlt
          exact not_lt_of_ge h1 (hbound β hlt)
        exact le_of_not_gt h2
      · rw [data₁.J_eq n]
        refine Submodule.subset_span ⟨s, m0, b, rfl, Or.inr ?_⟩
        exact hJB_le hmn hb
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha
  constructor
  · intro n
    have hbdd : BddAbove (wt₁ '' {β : M | wt₂ β < ((n + 1 : ℕ) : ℝ)}) :=
      Set.Finite.bddAbove ((hwt₂_fin ((n + 1 : ℕ) : ℝ)).image wt₁)
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m0, hm0⟩ := exists_nat_gt B
    let m := max n m0
    have hmn : n ≤ m := le_max_left _ _
    have hbound : ∀ β : M, wt₂ β < ((n + 1 : ℕ) : ℝ) →
        wt₁ β < ((m + 1 : ℕ) : ℝ) := by
      intro β hβ
      have h1 : wt₁ β ≤ B := hB (show wt₁ β ∈ wt₁ '' {β : M | wt₂ β < ((n + 1 : ℕ) : ℝ)} from
        ⟨β, hβ, rfl⟩)
      have h2 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n m0
      have h3 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      calc wt₁ β ≤ B := h1
        _ < (m0 : ℝ) := hm0
        _ ≤ (m : ℝ) := h2
        _ ≤ ((m + 1 : ℕ) : ℝ) := h3
    exact ⟨m, hJIncl_of_bound hmn hbound⟩
  · intro n
    have hbdd : BddAbove (wt₂ '' {β : M | wt₁ β < ((n + 1 : ℕ) : ℝ)}) :=
      Set.Finite.bddAbove ((hwt₁_fin ((n + 1 : ℕ) : ℝ)).image wt₂)
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m0, hm0⟩ := exists_nat_gt B
    let m := max n m0
    have hmn : n ≤ m := le_max_left _ _
    have hbound : ∀ β : M, wt₁ β < ((n + 1 : ℕ) : ℝ) →
        wt₂ β < ((m + 1 : ℕ) : ℝ) := by
      intro β hβ
      have h1 : wt₂ β ≤ B := hB (show wt₂ β ∈ wt₂ '' {β : M | wt₁ β < ((n + 1 : ℕ) : ℝ)} from
        ⟨β, hβ, rfl⟩)
      have h2 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n m0
      have h3 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      calc wt₂ β ≤ B := h1
        _ < (m0 : ℝ) := hm0
        _ ≤ (m : ℝ) := h2
        _ ≤ ((m + 1 : ℕ) : ℝ) := h3
    exact ⟨m, hJIncl_of_bound' hmn hbound⟩


theorem coneBulk_limQuotientsMap_scalarSequence_eq
    {R P : Type*} [CommRing R] [Ring P] [Algebra R P]
    {G₁ G₂ : ℤ → Submodule R P}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)}
    {J₁ J₂ : ℕ → Ideal P}
    {alg₁ : ∀ a : R, algebraMap R P a ∈ G₁ 0}
    {mul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P) * (y : P) ∈ G₁ (a + b)}
    {alg₂ : ∀ a : R, algebraMap R P a ∈ G₂ 0}
    {mul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P) * (y : P) ∈ G₂ (a + b)}
    (Q₁ : QuotientComponentProductData G₁ K₁ J₁ alg₁ mul₁)
    (Q₂ : QuotientComponentProductData G₂ K₂ J₂ alg₂ mul₂)
    (f : ∀ w : ℤ, G₁ w →ₗ[R] G₂ w)
    (hval : ∀ (w : ℤ) (x : G₁ w), ((f w x : G₂ w) : P) = (x : P))
    (hcont : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₁ w m ≤ (K₂ w n).comap (f w))
    (c : R) :
    TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone 0)
      (Q₂.kernel_antitone 0) (f 0) (hcont 0) (Q₁.scalarSequence c) =
    Q₂.scalarSequence c := by
  let x₁ : (TauCeti.ModuleTower.quotients (K₁ 0) (Q₁.kernel_antitone 0)).lim :=
    Q₁.scalarSequence c
  let x₂ : (TauCeti.ModuleTower.quotients (K₂ 0) (Q₂.kernel_antitone 0)).lim :=
    Q₂.scalarSequence c
  change TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone 0)
    (Q₂.kernel_antitone 0) (f 0) (hcont 0) x₁ = x₂
  apply TauCeti.ModuleTower.lim_ext
  intro n
  obtain ⟨m, hmJ⟩ := hcont 0 n
  let g₁ : G₁ 0 := ⟨algebraMap R P c, alg₁ c⟩
  have hcoord₁ : TauCeti.ModuleTower.quotientsObjEquiv (K₁ 0) (Q₁.kernel_antitone 0) m
      (x₁.val m) = Submodule.Quotient.mk g₁ := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₁ 0) (Q₁.kernel_antitone 0) m
      ((Q₁.scalarSequence c).val m) = Submodule.Quotient.mk g₁
    rw [QuotientComponentProductData.scalarSequence_apply, Q₁.scalar_mk m c]
  have hb₁ : TauCeti.ModuleTower.quotientsπ (K₁ 0) (Q₁.kernel_antitone 0) m g₁ =
      (TauCeti.ModuleTower.quotients (K₁ 0) (Q₁.kernel_antitone 0)).limπ m x₁ := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ 0) (Q₁.kernel_antitone 0) m).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    exact hcoord₁.symm
  have hL := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone 0)
    (Q₂.kernel_antitone 0) (f 0) (hcont 0) hmJ hb₁
  rw [hL]
  apply (TauCeti.ModuleTower.quotientsObjEquiv (K₂ 0) (Q₂.kernel_antitone 0) n).injective
  rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
  change Submodule.Quotient.mk (f 0 g₁) =
    TauCeti.ModuleTower.quotientsObjEquiv (K₂ 0) (Q₂.kernel_antitone 0) n
      ((Q₂.scalarSequence c).val n)
  rw [QuotientComponentProductData.scalarSequence_apply, Q₂.scalar_mk n c]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change ((f 0 g₁ : G₂ 0) : P) = algebraMap R P c
  rw [hval 0 g₁]

theorem coneBulk_limQuotientsMap_coordinatewiseProduct_eq
    {R P : Type*} [CommRing R] [Ring P] [Algebra R P]
    {G₁ G₂ : ℤ → Submodule R P}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)}
    {J₁ J₂ : ℕ → Ideal P}
    {alg₁ : ∀ a : R, algebraMap R P a ∈ G₁ 0}
    {mul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P) * (y : P) ∈ G₁ (a + b)}
    {alg₂ : ∀ a : R, algebraMap R P a ∈ G₂ 0}
    {mul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P) * (y : P) ∈ G₂ (a + b)}
    (Q₁ : QuotientComponentProductData G₁ K₁ J₁ alg₁ mul₁)
    (Q₂ : QuotientComponentProductData G₂ K₂ J₂ alg₂ mul₂)
    (f : ∀ w : ℤ, G₁ w →ₗ[R] G₂ w)
    (hval : ∀ (w : ℤ) (x : G₁ w), ((f w x : G₂ w) : P) = (x : P))
    (hcont : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₁ w m ≤ (K₂ w n).comap (f w))
    (u v : ℤ)
    (x : (TauCeti.ModuleTower.quotients (K₁ u) (Q₁.kernel_antitone u)).lim)
    (y : (TauCeti.ModuleTower.quotients (K₁ v) (Q₁.kernel_antitone v)).lim) :
    TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone (u + v))
      (Q₂.kernel_antitone (u + v)) (f (u + v)) (hcont (u + v))
      (Q₁.coordinatewiseProduct u v x y) =
    Q₂.coordinatewiseProduct u v
      (TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone u)
        (Q₂.kernel_antitone u) (f u) (hcont u) x)
      (TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone v)
        (Q₂.kernel_antitone v) (f v) (hcont v) y) := by
  let xq : (Q₁.quotientTower u).lim := x
  let yq : (Q₁.quotientTower v).lim := y
  let xo : (TauCeti.ModuleTower.quotients (K₁ u) (Q₁.kernel_antitone u)).lim := xq
  let yo : (TauCeti.ModuleTower.quotients (K₁ v) (Q₁.kernel_antitone v)).lim := yq
  let zq : (TauCeti.ModuleTower.quotients (K₁ (u + v)) (Q₁.kernel_antitone (u + v))).lim :=
    Q₁.coordinatewiseProduct u v xq yq
  let φx : (Q₂.quotientTower u).lim :=
    TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone u)
      (Q₂.kernel_antitone u) (f u) (hcont u) xo
  let φy : (Q₂.quotientTower v).lim :=
    TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone v)
      (Q₂.kernel_antitone v) (f v) (hcont v) yo
  let ψz : (TauCeti.ModuleTower.quotients (K₂ (u + v)) (Q₂.kernel_antitone (u + v))).lim :=
    TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone (u + v))
      (Q₂.kernel_antitone (u + v)) (f (u + v)) (hcont (u + v)) zq
  let ψp : (TauCeti.ModuleTower.quotients (K₂ (u + v)) (Q₂.kernel_antitone (u + v))).lim :=
    Q₂.coordinatewiseProduct u v φx φy
  change ψz = ψp
  apply TauCeti.ModuleTower.lim_ext
  intro n
  obtain ⟨mu, hmu⟩ := hcont u n
  obtain ⟨mv, hmv⟩ := hcont v n
  obtain ⟨muv, hmuv⟩ := hcont (u + v) n
  let m := max (max mu mv) muv
  have hmu' : K₁ u m ≤ (K₂ u n).comap (f u) := by
    refine (Q₁.kernel_antitone u ?_).trans hmu
    exact le_trans (le_max_left mu mv) (le_max_left (max mu mv) muv)
  have hmv' : K₁ v m ≤ (K₂ v n).comap (f v) := by
    refine (Q₁.kernel_antitone v ?_).trans hmv
    exact le_trans (le_max_right mu mv) (le_max_left (max mu mv) muv)
  have hmuv' : K₁ (u + v) m ≤ (K₂ (u + v) n).comap (f (u + v)) := by
    refine (Q₁.kernel_antitone (u + v) ?_).trans hmuv
    exact le_max_right (max mu mv) muv
  obtain ⟨gx, hgx⟩ := HodgeAtoms.degreewiseCompletion_exists_rep Q₁ m u xq
  obtain ⟨gy, hgy⟩ := HodgeAtoms.degreewiseCompletion_exists_rep Q₁ m v yq
  let gprod : G₁ (u + v) := ⟨((gx : P) * (gy : P)), mul₁ u v gx gy⟩
  have hb_x : TauCeti.ModuleTower.quotientsπ (K₁ u) (Q₁.kernel_antitone u) m gx =
      (TauCeti.ModuleTower.quotients (K₁ u) (Q₁.kernel_antitone u)).limπ m xo := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ u) (Q₁.kernel_antitone u) m).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    change Submodule.Quotient.mk gx =
      TauCeti.ModuleTower.quotientsObjEquiv (K₁ u) (Q₁.kernel_antitone u) m (xq.val m)
    exact hgx.symm
  have hb_y : TauCeti.ModuleTower.quotientsπ (K₁ v) (Q₁.kernel_antitone v) m gy =
      (TauCeti.ModuleTower.quotients (K₁ v) (Q₁.kernel_antitone v)).limπ m yo := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ v) (Q₁.kernel_antitone v) m).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    change Submodule.Quotient.mk gy =
      TauCeti.ModuleTower.quotientsObjEquiv (K₁ v) (Q₁.kernel_antitone v) m (yq.val m)
    exact hgy.symm
  have hzcoord : TauCeti.ModuleTower.quotientsObjEquiv (K₁ (u + v)) (Q₁.kernel_antitone (u + v)) m
      (zq.val m) = Submodule.Quotient.mk gprod := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₁ (u + v)) (Q₁.kernel_antitone (u + v)) m
      ((Q₁.coordinatewiseProduct u v xq yq).val m) = Submodule.Quotient.mk gprod
    have h1 := QuotientComponentProductData.coordinatewiseProduct_apply Q₁ u v xq yq m
    rw [QuotientComponentProductData.quotientTowerLimEquiv_apply,
        QuotientComponentProductData.quotientTowerLimEquiv_apply,
        QuotientComponentProductData.quotientTowerLimEquiv_apply] at h1
    rw [h1, hgx, hgy, Q₁.product_mk]
  have hbprod : TauCeti.ModuleTower.quotientsπ (K₁ (u + v)) (Q₁.kernel_antitone (u + v)) m gprod =
      (TauCeti.ModuleTower.quotients (K₁ (u + v)) (Q₁.kernel_antitone (u + v))).limπ m zq := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ (u + v)) (Q₁.kernel_antitone (u + v)) m).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    exact hzcoord.symm
  have hL := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone (u + v))
      (Q₂.kernel_antitone (u + v)) (f (u + v)) (hcont (u + v)) hmuv' hbprod
  have hcoordφu : TauCeti.ModuleTower.quotientsObjEquiv (K₂ u) (Q₂.kernel_antitone u) n
      (φx.val n) = Submodule.Quotient.mk (f u gx) := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₂ u) (Q₂.kernel_antitone u) n
      ((TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone u)
        (Q₂.kernel_antitone u) (f u) (hcont u) xo).val n) =
      Submodule.Quotient.mk (f u gx)
    have hlim := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone u)
      (Q₂.kernel_antitone u) (f u) (hcont u) hmu' hb_x
    rw [TauCeti.ModuleTower.limπ_apply] at hlim
    have hc := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K₂ u) (Q₂.kernel_antitone u) n) hlim
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ] at hc
    exact hc
  have hcoordφv : TauCeti.ModuleTower.quotientsObjEquiv (K₂ v) (Q₂.kernel_antitone v) n
      (φy.val n) = Submodule.Quotient.mk (f v gy) := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₂ v) (Q₂.kernel_antitone v) n
      ((TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone v)
        (Q₂.kernel_antitone v) (f v) (hcont v) yo).val n) =
      Submodule.Quotient.mk (f v gy)
    have hlim := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone v)
      (Q₂.kernel_antitone v) (f v) (hcont v) hmv' hb_y
    rw [TauCeti.ModuleTower.limπ_apply] at hlim
    have hc := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K₂ v) (Q₂.kernel_antitone v) n) hlim
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ] at hc
    exact hc
  have hRcoord : TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v)) (Q₂.kernel_antitone (u + v)) n
      (ψp.val n) = Submodule.Quotient.mk (f (u + v) gprod) := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v)) (Q₂.kernel_antitone (u + v)) n
      ((Q₂.coordinatewiseProduct u v φx φy).val n) = Submodule.Quotient.mk (f (u + v) gprod)
    have h1 := QuotientComponentProductData.coordinatewiseProduct_apply Q₂ u v φx φy n
    rw [QuotientComponentProductData.quotientTowerLimEquiv_apply,
        QuotientComponentProductData.quotientTowerLimEquiv_apply,
        QuotientComponentProductData.quotientTowerLimEquiv_apply] at h1
    rw [h1, hcoordφu, hcoordφv, Q₂.product_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change ((f u gx : G₂ u) : P) * ((f v gy : G₂ v) : P) =
      ((f (u + v) gprod : G₂ (u + v)) : P)
    rw [hval u gx, hval v gy, hval (u + v) gprod]
  have hLcoord : TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v)) (Q₂.kernel_antitone (u + v)) n
      (ψz.val n) = Submodule.Quotient.mk (f (u + v) gprod) := by
    change TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v)) (Q₂.kernel_antitone (u + v)) n
      ((TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone (u + v))
        (Q₂.kernel_antitone (u + v)) (f (u + v)) (hcont (u + v)) zq).val n) =
      Submodule.Quotient.mk (f (u + v) gprod)
    have hL' := hL
    rw [TauCeti.ModuleTower.limπ_apply] at hL'
    have hc := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v))
      (Q₂.kernel_antitone (u + v)) n) hL'
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ] at hc
    exact hc
  apply (TauCeti.ModuleTower.quotientsObjEquiv (K₂ (u + v)) (Q₂.kernel_antitone (u + v)) n).injective
  rw [TauCeti.ModuleTower.limπ_apply, TauCeti.ModuleTower.limπ_apply]
  exact hLcoord.trans hRcoord.symm

theorem coneBulk_limQuotientsMap_comp_apply_eq
    {R P : Type*} [CommRing R] [Ring P] [Algebra R P]
    {G₁ G₂ : ℤ → Submodule R P}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)}
    {J₁ J₂ : ℕ → Ideal P}
    {alg₁ : ∀ a : R, algebraMap R P a ∈ G₁ 0}
    {mul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P) * (y : P) ∈ G₁ (a + b)}
    {alg₂ : ∀ a : R, algebraMap R P a ∈ G₂ 0}
    {mul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P) * (y : P) ∈ G₂ (a + b)}
    (Q₁ : QuotientComponentProductData G₁ K₁ J₁ alg₁ mul₁)
    (Q₂ : QuotientComponentProductData G₂ K₂ J₂ alg₂ mul₂)
    (f : ∀ w : ℤ, G₁ w →ₗ[R] G₂ w)
    (g : ∀ w : ℤ, G₂ w →ₗ[R] G₁ w)
    (hcontf : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₁ w m ≤ (K₂ w n).comap (f w))
    (hcontg : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₂ w m ≤ (K₁ w n).comap (g w))
    (hgf : ∀ (w : ℤ) (x : G₁ w), g w (f w x) = x)
    (w : ℤ) (u : (TauCeti.ModuleTower.quotients (K₁ w) (Q₁.kernel_antitone w)).lim) :
    TauCeti.ModuleTower.limQuotientsMap (Q₂.kernel_antitone w)
      (Q₁.kernel_antitone w) (g w) (hcontg w)
      (TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone w)
        (Q₂.kernel_antitone w) (f w) (hcontf w) u) = u := by
  let uq : (Q₁.quotientTower w).lim := u
  apply TauCeti.ModuleTower.lim_ext
  intro n
  obtain ⟨m₂, hmJ₂⟩ := hcontg w n
  obtain ⟨m₁, hmJ₁⟩ := hcontf w m₂
  let m := max n m₁
  have hnm : n ≤ m := le_max_left n m₁
  have hmJ₁' : K₁ w m ≤ (K₂ w m₂).comap (f w) :=
    (Q₁.kernel_antitone w (le_max_right n m₁)).trans hmJ₁
  obtain ⟨x, hx⟩ := HodgeAtoms.degreewiseCompletion_exists_rep Q₁ m w uq
  have hb : TauCeti.ModuleTower.quotientsπ (K₁ w) (Q₁.kernel_antitone w) m x =
      (TauCeti.ModuleTower.quotients (K₁ w) (Q₁.kernel_antitone w)).limπ m u := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ w) (Q₁.kernel_antitone w) m).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    change Submodule.Quotient.mk x =
      TauCeti.ModuleTower.quotientsObjEquiv (K₁ w) (Q₁.kernel_antitone w) m (uq.val m)
    exact hx.symm
  have hcoordφ : TauCeti.ModuleTower.quotientsObjEquiv (K₂ w) (Q₂.kernel_antitone w) m₂
      ((TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone w)
        (Q₂.kernel_antitone w) (f w) (hcontf w) u).val m₂) =
      Submodule.Quotient.mk (f w x) := by
    have hlim := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone w)
      (Q₂.kernel_antitone w) (f w) (hcontf w) hmJ₁' hb
    rw [TauCeti.ModuleTower.limπ_apply] at hlim
    have hc := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K₂ w) (Q₂.kernel_antitone w) m₂) hlim
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ] at hc
    exact hc
  have hb₂ : TauCeti.ModuleTower.quotientsπ (K₂ w) (Q₂.kernel_antitone w) m₂ (f w x) =
      (TauCeti.ModuleTower.quotients (K₂ w) (Q₂.kernel_antitone w)).limπ m₂
        (TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone w)
          (Q₂.kernel_antitone w) (f w) (hcontf w) u) := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K₂ w) (Q₂.kernel_antitone w) m₂).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
    exact hcoordφ.symm
  have hL := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₂.kernel_antitone w)
      (Q₁.kernel_antitone w) (g w) (hcontg w) hmJ₂ hb₂
  rw [hL, hgf w x]
  have hxn := QuotientComponentProductData.representative_compatibility Q₁ w uq hnm x hx
  apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ w) (Q₁.kernel_antitone w) n).injective
  rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
  change Submodule.Quotient.mk x =
    TauCeti.ModuleTower.quotientsObjEquiv (K₁ w) (Q₁.kernel_antitone w) n (uq.val n)
  exact hxn.symm

theorem coneBulkCompletedAlgebra_equiv_of_finite_sublevels
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt₁ wt₂ : M →+ ℝ}
    (hwt₁_nonneg : ∀ β, 0 ≤ wt₁ β) (hwt₂_nonneg : ∀ β, 0 ≤ wt₂ β)
    (hwt₁_fin : ∀ B : ℝ, {β : M | wt₁ β < B}.Finite)
    (hwt₂_fin : ∀ B : ℝ, {β : M | wt₂ β < B}.Finite)
    {d : {a : ℕ // 0 < a} → ℕ}
    (data₁ : ConeBulkCompletionData ℂ S GS M degM wt₁ d)
    (data₂ : ConeBulkCompletionData ℂ S GS M degM wt₂ d)
    (hS_int : DirectSum.IsInternal GS)
    (hS_one : (1 : S) ∈ GS 0)
    (hS_mul : ∀ u v (x : GS u) (y : GS v), (x : S) * (y : S) ∈ GS (u + v))
    (hdata₁ : data₁ = coneBulkGradedCompletion ℂ S GS hS_int hS_one hS_mul M degM wt₁ hwt₁_nonneg d)
    (hdata₂ : data₂ = coneBulkGradedCompletion ℂ S GS hS_int hS_one hS_mul M degM wt₂ hwt₂_nonneg d) :
    ∃ eW : coneBulkCompletedAlgebra data₁ ≃ₐ[ℂ] coneBulkCompletedAlgebra data₂,
      ∀ β ν x, coneBulkCoefficient data₂ β ν (eW x) = coneBulkCoefficient data₁ β ν x := by
  classical
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let SM : Type := S ⊗[ℂ] AddMonoidAlgebra ℂ M
  let P : Type := SM ⊗[ℂ] SuperPoly
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra ℂ P := Algebra.TensorProduct.instAlgebra
  have hgrade : data₁.grading = data₂.grading := by
    obtain ⟨h1, he1⟩ := data₁.grading_eq
    obtain ⟨h2, he2⟩ := data₂.grading_eq
    have hp : h1 = h2 := Subsingleton.elim _ _
    subst hp
    exact he1.trans he2.symm
  have hGw : ∀ w : ℤ, data₁.grading w = data₂.grading w := fun w => congrFun hgrade w
  letI : ∀ w : ℤ, AddCommGroup ↥(data₁.grading w) := fun w =>
    Submodule.addCommGroup (p := data₁.grading w)
  letI : ∀ w : ℤ, AddCommGroup ↥(data₂.grading w) := fun w =>
    Submodule.addCommGroup (p := data₂.grading w)
  let K₁ : ∀ w : ℤ, ℕ → Submodule ℂ ↥(data₁.grading w) :=
    fun w n => ((data₁.J n).restrictScalars ℂ).comap (data₁.grading w).subtype
  let K₂ : ∀ w : ℤ, ℕ → Submodule ℂ ↥(data₂.grading w) :=
    fun w n => ((data₂.J n).restrictScalars ℂ).comap (data₂.grading w).subtype
  let Q₁ : QuotientComponentProductData data₁.grading K₁ data₁.J data₁.alg_mem data₁.hmul :=
    data₁.quotData
  let Q₂ : QuotientComponentProductData data₂.grading K₂ data₂.J data₂.alg_mem data₂.hmul :=
    data₂.quotData
  let id₁₂ : ∀ w : ℤ, data₁.grading w →ₗ[ℂ] data₂.grading w :=
    fun w => Submodule.inclusion (le_of_eq (hGw w))
  let id₂₁ : ∀ w : ℤ, data₂.grading w →ₗ[ℂ] data₁.grading w :=
    fun w => Submodule.inclusion (le_of_eq (hGw w).symm)
  have hid₂₁₁₂ : ∀ w (g : data₁.grading w), id₂₁ w (id₁₂ w g) = g := by
    intro w g
    apply Subtype.ext
    rfl
  have hid₁₂₂₁ : ∀ w (g : data₂.grading w), id₁₂ w (id₂₁ w g) = g := by
    intro w g
    apply Subtype.ext
    rfl
  have hval₁₂ : ∀ w (g : data₁.grading w),
      ((id₁₂ w g : data₂.grading w) : P) = (g : P) := by
    intro w g
    rfl
  have hval₂₁ : ∀ w (g : data₂.grading w),
      ((id₂₁ w g : data₁.grading w) : P) = (g : P) := by
    intro w g
    rfl
  obtain ⟨hJIncl₁₂, hJIncl₂₁⟩ :=
    coneBulkCompletionData_J_cofinal_of_finite_sublevels hwt₁_fin hwt₂_fin data₁ data₂
  have hJ_desc₁ : ∀ {a b : ℕ}, b ≤ a → data₁.J a ≤ data₁.J b := by
    intro a b hab
    induction a, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (data₁.quotData.descending k).trans ih
  have hJ_desc₂ : ∀ {a b : ℕ}, b ≤ a → data₂.J a ≤ data₂.J b := by
    intro a b hab
    induction a, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (data₂.quotData.descending k).trans ih
  have hcontAt₁₂ : ∀ {w : ℤ} {m n : ℕ}, data₁.J m ≤ data₂.J n →
      K₁ w m ≤ (K₂ w n).comap (id₁₂ w) := by
    intro w m n hm x hx
    rw [Submodule.mem_comap]
    rw [data₂.quotData.kernel_iff w n (id₁₂ w x)]
    have hxJ := (data₁.quotData.kernel_iff w m x).mp hx
    have hJ2 := hm hxJ
    simpa only [hval₁₂ w x] using hJ2
  have hcontAt₂₁ : ∀ {w : ℤ} {m n : ℕ}, data₂.J m ≤ data₁.J n →
      K₂ w m ≤ (K₁ w n).comap (id₂₁ w) := by
    intro w m n hm x hx
    rw [Submodule.mem_comap]
    rw [data₁.quotData.kernel_iff w n (id₂₁ w x)]
    have hxJ := (data₂.quotData.kernel_iff w m x).mp hx
    have hJ1 := hm hxJ
    simpa only [hval₂₁ w x] using hJ1
  have hφcont₁₂ : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₁ w m ≤ (K₂ w n).comap (id₁₂ w) :=
    fun w n => by
      obtain ⟨m, hm⟩ := hJIncl₁₂ n
      exact ⟨m, hcontAt₁₂ hm⟩
  have hφcont₂₁ : ∀ (w : ℤ) (n : ℕ), ∃ m : ℕ, K₂ w m ≤ (K₁ w n).comap (id₂₁ w) :=
    fun w n => by
      obtain ⟨m, hm⟩ := hJIncl₂₁ n
      exact ⟨m, hcontAt₂₁ hm⟩
  let φ₁₂ : ∀ w : ℤ, (Q₁.quotientTower w).lim →ₗ[ℂ] (Q₂.quotientTower w).lim :=
    fun w => TauCeti.ModuleTower.limQuotientsMap (Q₁.kernel_antitone w)
      (Q₂.kernel_antitone w) (id₁₂ w) (hφcont₁₂ w)
  let φ₂₁ : ∀ w : ℤ, (Q₂.quotientTower w).lim →ₗ[ℂ] (Q₁.quotientTower w).lim :=
    fun w => TauCeti.ModuleTower.limQuotientsMap (Q₂.kernel_antitone w)
      (Q₁.kernel_antitone w) (id₂₁ w) (hφcont₂₁ w)
  have hscalar₁₂ : ∀ c : ℂ, φ₁₂ 0 (Q₁.scalarSequence c) = Q₂.scalarSequence c :=
    fun c => coneBulk_limQuotientsMap_scalarSequence_eq Q₁ Q₂ id₁₂ hval₁₂ hφcont₁₂ c
  have hscalar₂₁ : ∀ c : ℂ, φ₂₁ 0 (Q₂.scalarSequence c) = Q₁.scalarSequence c :=
    fun c => coneBulk_limQuotientsMap_scalarSequence_eq Q₂ Q₁ id₂₁ hval₂₁ hφcont₂₁ c
  have hprod₁₂ : ∀ (u v : ℤ) (x : (Q₁.quotientTower u).lim) (y : (Q₁.quotientTower v).lim),
      φ₁₂ (u + v) (Q₁.coordinatewiseProduct u v x y) =
        Q₂.coordinatewiseProduct u v (φ₁₂ u x) (φ₁₂ v y) :=
    fun u v x y => coneBulk_limQuotientsMap_coordinatewiseProduct_eq Q₁ Q₂ id₁₂ hval₁₂ hφcont₁₂ u v x y
  have hprod₂₁ : ∀ (u v : ℤ) (x : (Q₂.quotientTower u).lim) (y : (Q₂.quotientTower v).lim),
      φ₂₁ (u + v) (Q₂.coordinatewiseProduct u v x y) =
        Q₁.coordinatewiseProduct u v (φ₂₁ u x) (φ₂₁ v y) :=
    fun u v x y => coneBulk_limQuotientsMap_coordinatewiseProduct_eq Q₂ Q₁ id₂₁ hval₂₁ hφcont₂₁ u v x y
  have hφcomp₁₂ : ∀ (w : ℤ) (u : (Q₁.quotientTower w).lim),
      φ₂₁ w (φ₁₂ w u) = u :=
    fun w u => coneBulk_limQuotientsMap_comp_apply_eq Q₁ Q₂ id₁₂ id₂₁ hφcont₁₂ hφcont₂₁
      hid₂₁₁₂ w u
  have hφcomp₂₁ : ∀ (w : ℤ) (u : (Q₂.quotientTower w).lim),
      φ₁₂ w (φ₂₁ w u) = u :=
    fun w u => coneBulk_limQuotientsMap_comp_apply_eq Q₂ Q₁ id₂₁ id₁₂ hφcont₂₁ hφcont₁₂
      hid₁₂₂₁ w u
  let e : coneBulkCompletedAlgebra data₁ →ₐ[ℂ] coneBulkCompletedAlgebra data₂ :=
    (degreewiseCompletionAlgHom Q₁ Q₂ φ₁₂ hscalar₁₂ hprod₁₂).hom
  let e' : coneBulkCompletedAlgebra data₂ →ₐ[ℂ] coneBulkCompletedAlgebra data₁ :=
    (degreewiseCompletionAlgHom Q₂ Q₁ φ₂₁ hscalar₂₁ hprod₂₁).hom
  have he_apply_of : ∀ (w : ℤ) (u : (Q₁.quotientTower w).lim),
      e (HodgeAtoms.degreewiseCompletionOf Q₁ w u) =
        HodgeAtoms.degreewiseCompletionOf Q₂ w (φ₁₂ w u) :=
    fun w u => degreewiseCompletionAlgHom_apply_of Q₁ Q₂ φ₁₂ hscalar₁₂ hprod₁₂ w u
  have he'_apply_of : ∀ (w : ℤ) (u : (Q₂.quotientTower w).lim),
      e' (HodgeAtoms.degreewiseCompletionOf Q₂ w u) =
        HodgeAtoms.degreewiseCompletionOf Q₁ w (φ₂₁ w u) :=
    fun w u => degreewiseCompletionAlgHom_apply_of Q₂ Q₁ φ₂₁ hscalar₂₁ hprod₂₁ w u
  have hleft_point : ∀ x : coneBulkCompletedAlgebra data₁, e' (e x) = x := by
    intro x
    induction x using HodgeAtoms.degreewiseCompletion_induction Q₁ with
    | h0 => rw [map_zero, map_zero]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    | hof w u => rw [he_apply_of w u, he'_apply_of w (φ₁₂ w u), hφcomp₁₂ w u]
  have hright_point : ∀ x : coneBulkCompletedAlgebra data₂, e (e' x) = x := by
    intro x
    induction x using HodgeAtoms.degreewiseCompletion_induction Q₂ with
    | h0 => rw [map_zero, map_zero]
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    | hof w u => rw [he'_apply_of w u, he_apply_of w (φ₂₁ w u), hφcomp₂₁ w u]
  have hleft : e'.comp e = AlgHom.id ℂ (coneBulkCompletedAlgebra data₁) := by
    apply AlgHom.ext
    intro x
    exact hleft_point x
  have hright : e.comp e' = AlgHom.id ℂ (coneBulkCompletedAlgebra data₂) := by
    apply AlgHom.ext
    intro x
    exact hright_point x
  let eW : coneBulkCompletedAlgebra data₁ ≃ₐ[ℂ] coneBulkCompletedAlgebra data₂ :=
    AlgEquiv.ofAlgHom e e' hright hleft
  refine ⟨eW, ?_⟩
  intro β ν x
  have heW_apply : eW x = e x := AlgEquiv.ofAlgHom_apply e e' hright hleft x
  rw [heW_apply]
  let n₁ := coneBulkCoefficientLevel wt₁ β ν
  let n₂ := coneBulkCoefficientLevel wt₂ β ν
  let f := coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν
  have hf₁ : ∀ z ∈ data₁.J n₁, f z = 0 :=
    fun z hz => coneTensorCoefficient_eq_zero_of_mem data₁ β ν z hz
  have hf₂ : ∀ z ∈ data₂.J n₂, f z = 0 :=
    fun z hz => coneTensorCoefficient_eq_zero_of_mem data₂ β ν z hz
  rw [coneBulkCoefficient_eq_levelLift data₂ β ν (e x),
      coneBulkCoefficient_eq_levelLift data₁ β ν x]
  change degreewiseCompletionLevelLift Q₂ n₂ f hf₂ (e x) =
    degreewiseCompletionLevelLift Q₁ n₁ f hf₁ x
  have key : ∀ y : coneBulkCompletedAlgebra data₁,
      degreewiseCompletionLevelLift Q₂ n₂ f hf₂ (e y) =
        degreewiseCompletionLevelLift Q₁ n₁ f hf₁ y := by
    intro y
    induction y using HodgeAtoms.degreewiseCompletion_induction Q₁ with
    | h0 => rw [map_zero, map_zero, map_zero]
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hof w u =>
      rw [he_apply_of w u]
      obtain ⟨m₀, hmJ₀⟩ := hJIncl₁₂ n₂
      let m := max n₁ m₀
      have hnm : n₁ ≤ m := le_max_left n₁ m₀
      have hmJ : data₁.J m ≤ data₂.J n₂ :=
        (hJ_desc₁ (le_max_right n₁ m₀ : m₀ ≤ m)).trans hmJ₀
      obtain ⟨g, hg⟩ := HodgeAtoms.degreewiseCompletion_exists_rep Q₁ m w u
      have hb : TauCeti.ModuleTower.quotientsπ (K₁ w) (Q₁.kernel_antitone w) m g =
          (Q₁.quotientTower w).limπ m u := by
        apply (TauCeti.ModuleTower.quotientsObjEquiv (K₁ w) (Q₁.kernel_antitone w) m).injective
        rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, TauCeti.ModuleTower.limπ_apply]
        exact hg.symm
      have hcoord : TauCeti.ModuleTower.quotientsObjEquiv (K₂ w) (Q₂.kernel_antitone w) n₂
          ((φ₁₂ w u).val n₂) = Submodule.Quotient.mk (id₁₂ w g) := by
        have hlim := TauCeti.ModuleTower.limπ_limQuotientsMap (Q₁.kernel_antitone w)
          (Q₂.kernel_antitone w) (id₁₂ w) (hφcont₁₂ w)
          (hcontAt₁₂ (w := w) hmJ) hb
        rw [TauCeti.ModuleTower.limπ_apply] at hlim
        have hc := congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K₂ w) (Q₂.kernel_antitone w) n₂) hlim
        rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ] at hc
        exact hc
      have hR : degreewiseCompletionLevelLift Q₁ n₁ f hf₁
          (HodgeAtoms.degreewiseCompletionOf Q₁ w u) = f (g : P) :=
        degreewiseCompletionLevelLift_of_rep Q₁ n₁ f hf₁ w u hnm g hg
      have hL : degreewiseCompletionLevelLift Q₂ n₂ f hf₂
          (HodgeAtoms.degreewiseCompletionOf Q₂ w (φ₁₂ w u)) =
          f ((id₁₂ w g : data₂.grading w) : P) :=
        degreewiseCompletionLevelLift_of_rep Q₂ n₂ f hf₂ w (φ₁₂ w u) le_rfl (id₁₂ w g) hcoord
      rw [hL, hR, hval₁₂ w g]
  exact key x

end HodgeAtoms.BlowupCoefficientRings
