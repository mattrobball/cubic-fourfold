module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_extract.degreewise_scalar_shift

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- For quotient-component-product data, a degree-shifting map `Psi'` with its induced quotient
and limit maps and completion map `Phi'` as in the scalar-shift construction: if a submodule
`T'` of the raw algebra contains the image of `Psi'`, then every value of `Phi'` lies in the
degreewise limit of `T'`. -/
theorem degreewiseCompletion_scalarShift_limitIn
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G' : ℤ → Submodule R P} {K' : ∀ w : ℤ, ℕ → Submodule R (G' w)} {J' : ℕ → Ideal P}
    {alg' : ∀ a : R, algebraMap R P a ∈ G' 0}
    {hmul' : ∀ u v (x : G' u) (y : G' v), (x : P) * y ∈ G' (u + v)}
    (Q' : QuotientComponentProductData G' K' J' alg' hmul') (Ψ' : P →ₗ[R] P) (c' : ℤ)
    (hΨ' : ∀ (w : ℤ) (g : G' w), Ψ' (g : P) ∈ G' (w + c'))
    (ψq' : ∀ (w : ℤ) (n : ℕ), (Q'.quotientTower w).obj (Opposite.op n) →ₗ[R]
      (Q'.quotientTower (w + c')).obj (Opposite.op n))
    (hψqπ' : ∀ (w : ℤ) (n : ℕ) (g : G' w),
      ψq' w n (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) n g) =
        TauCeti.ModuleTower.quotientsπ (K' (w + c')) (Q'.kernel_antitone (w + c')) n
          ⟨Ψ' (g : P), hΨ' w g⟩)
    (limMap' : ∀ w : ℤ, (Q'.quotientTower w).lim →ₗ[R] (Q'.quotientTower (w + c')).lim)
    (hlimMapπ' : ∀ (w : ℤ) (n : ℕ) (t : (Q'.quotientTower w).lim),
      (Q'.quotientTower (w + c')).limπ n (limMap' w t) =
        ψq' w n ((Q'.quotientTower w).limπ n t))
    (Φ' : degreewiseBulkCoordinateCompletion Q' →ₗ[R] degreewiseBulkCoordinateCompletion Q')
    (hcomp' : ∀ (x : degreewiseBulkCoordinateCompletion Q') (w : ℤ),
      degreewiseCompletionComponent Q' (Φ' x) (w + c') =
        limMap' w (degreewiseCompletionComponent Q' x w))
    (T' : Submodule R P) (hT' : ∀ z : P, Ψ' z ∈ T') :
    ∀ x : degreewiseBulkCoordinateCompletion Q', degreewiseLimitIn Q' T' (Φ' x) := by
  intro x w n
  obtain ⟨u, rfl⟩ : ∃ u : ℤ, u + c' = w := ⟨w - c', by ring⟩
  obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep Q' n u
    (degreewiseCompletionComponent Q' x u)
  have htπ : (Q'.quotientTower u).limπ n (degreewiseCompletionComponent Q' x u) =
      TauCeti.ModuleTower.quotientsπ (K' u) (Q'.kernel_antitone u) n g := by
    rw [TauCeti.ModuleTower.limπ_apply]
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K' u) (Q'.kernel_antitone u) n).injective
    rw [hg, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  refine ⟨⟨Ψ' (g : P), hΨ' u g⟩, hT' (g : P), ?_⟩
  rw [hcomp', hlimMapπ', htπ, hψqπ']
  exact ((TauCeti.ModuleTower.limπ_apply _ _ _).trans
    (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)).symm

/-- For quotient-component-product data, a degree-shifting map `Psi'` with its induced quotient
and limit maps and completion map `Phi'` as in the scalar-shift construction: a level lift of a
linear map `f` vanishing on `J' n` intertwines `Phi'` with any linear map `phi0` intertwining
`f` and `Psi'`. -/
theorem degreewiseCompletion_scalarShift_levelLift
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G' : ℤ → Submodule R P} {K' : ∀ w : ℤ, ℕ → Submodule R (G' w)} {J' : ℕ → Ideal P}
    {alg' : ∀ a : R, algebraMap R P a ∈ G' 0}
    {hmul' : ∀ u v (x : G' u) (y : G' v), (x : P) * y ∈ G' (u + v)}
    (Q' : QuotientComponentProductData G' K' J' alg' hmul') (Ψ' : P →ₗ[R] P) (c' : ℤ)
    (hΨ' : ∀ (w : ℤ) (g : G' w), Ψ' (g : P) ∈ G' (w + c'))
    (ψq' : ∀ (w : ℤ) (n : ℕ), (Q'.quotientTower w).obj (Opposite.op n) →ₗ[R]
      (Q'.quotientTower (w + c')).obj (Opposite.op n))
    (hψqπ' : ∀ (w : ℤ) (n : ℕ) (g : G' w),
      ψq' w n (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) n g) =
        TauCeti.ModuleTower.quotientsπ (K' (w + c')) (Q'.kernel_antitone (w + c')) n
          ⟨Ψ' (g : P), hΨ' w g⟩)
    (limMap' : ∀ w : ℤ, (Q'.quotientTower w).lim →ₗ[R] (Q'.quotientTower (w + c')).lim)
    (hlimMapπ' : ∀ (w : ℤ) (n : ℕ) (t : (Q'.quotientTower w).lim),
      (Q'.quotientTower (w + c')).limπ n (limMap' w t) =
        ψq' w n ((Q'.quotientTower w).limπ n t))
    (Φ' : degreewiseBulkCoordinateCompletion Q' →ₗ[R] degreewiseBulkCoordinateCompletion Q')
    (hΦof' : ∀ (w : ℤ) (t : (Q'.quotientTower w).lim),
      Φ' (degreewiseCompletionOf Q' w t) = degreewiseCompletionOf Q' (w + c') (limMap' w t))
    {N₀ : Type} [AddCommGroup N₀] [Module R N₀] (n : ℕ) (f : P →ₗ[R] N₀)
    (hf : ∀ x ∈ J' n, f x = 0) (φ₀ : N₀ →ₗ[R] N₀) (hfΨ : ∀ g : P, f (Ψ' g) = φ₀ (f g)) :
    ∀ x : degreewiseBulkCoordinateCompletion Q',
      degreewiseCompletionLevelLift Q' n f hf (Φ' x) =
        φ₀ (degreewiseCompletionLevelLift Q' n f hf x) := by
  intro x
  induction x using degreewiseCompletion_induction Q' with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof w t =>
    obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep Q' n w t
    have htπ : (Q'.quotientTower w).limπ n t =
        TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) n g := by
      rw [TauCeti.ModuleTower.limπ_apply]
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K' w) (Q'.kernel_antitone w) n).injective
      rw [hg, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hlimπ : (Q'.quotientTower (w + c')).limπ n (limMap' w t) =
        TauCeti.ModuleTower.quotientsπ (K' (w + c')) (Q'.kernel_antitone (w + c')) n
          ⟨Ψ' (g : P), hΨ' w g⟩ := by
      rw [hlimMapπ', htπ, hψqπ']
    have hg' : TauCeti.ModuleTower.quotientsObjEquiv (K' (w + c'))
        (Q'.kernel_antitone (w + c')) n ((limMap' w t).val n) =
        Submodule.Quotient.mk ⟨Ψ' (g : P), hΨ' w g⟩ := by
      have hval : (limMap' w t).val n =
          TauCeti.ModuleTower.quotientsπ (K' (w + c')) (Q'.kernel_antitone (w + c')) n
            ⟨Ψ' (g : P), hΨ' w g⟩ := by
        rw [← TauCeti.ModuleTower.limπ_apply]
        exact hlimπ
      rw [hval, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    rw [hΦof',
      degreewiseCompletionLevelLift_of Q' n f hf (w + c') (limMap' w t)
        ⟨Ψ' (g : P), hΨ' w g⟩ hg',
      degreewiseCompletionLevelLift_of Q' n f hf w t g hg, hfΨ]

/-- Packaged form of the degreewise scalar-shift construction: a linear map `Psi'` on the raw
graded algebra shifting degree by `c` and preserving every filtration ideal induces a linear
endomorphism `Phi'` of the degreewise completion such that every level lift intertwines `Phi'`
with any intertwined map, and every value of `Phi'` lies in the degreewise limit of any submodule
containing the image of `Psi'`. -/
theorem degreewiseCompletion_scalarShift_packaged
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G' : ℤ → Submodule R P} {K' : ∀ w : ℤ, ℕ → Submodule R (G' w)} {J' : ℕ → Ideal P}
    {alg' : ∀ a : R, algebraMap R P a ∈ G' 0}
    {hmul' : ∀ u v (x : G' u) (y : G' v), (x : P) * y ∈ G' (u + v)}
    (Q' : QuotientComponentProductData G' K' J' alg' hmul') (Ψ' : P →ₗ[R] P) (c : ℤ)
    (hgrade' : ∀ (w : ℤ) (x : P), x ∈ G' w → Ψ' x ∈ G' (w + c))
    (hJ' : ∀ (n : ℕ) (x : P), x ∈ J' n → Ψ' x ∈ J' n) :
    ∃ Φ' : degreewiseBulkCoordinateCompletion Q' →ₗ[R] degreewiseBulkCoordinateCompletion Q',
      (∀ {N : Type} [AddCommGroup N] [Module R N] (n : ℕ) (f : P →ₗ[R] N)
        (hf : ∀ x ∈ J' n, f x = 0) (φ : N →ₗ[R] N) (hfΨ : ∀ g : P, f (Ψ' g) = φ (f g))
        (x : degreewiseBulkCoordinateCompletion Q'),
        degreewiseCompletionLevelLift Q' n f hf (Φ' x) =
          φ (degreewiseCompletionLevelLift Q' n f hf x)) ∧
      (∀ T' : Submodule R P, (∀ z : P, Ψ' z ∈ T') →
        ∀ x : degreewiseBulkCoordinateCompletion Q', degreewiseLimitIn Q' T' (Φ' x)) := by
  obtain ⟨ψq', limMap', Φ', hψqπ', hlimMapπ', hΦof', hcomp'⟩ :=
    degreewiseCompletion_scalarShift_exists Q' Ψ' c hgrade' hJ'
  have hΨ' : ∀ (w : ℤ) (g : G' w), Ψ' (g : P) ∈ G' (w + c) :=
    fun w g => hgrade' w (g : P) g.2
  refine ⟨Φ', ?_, ?_⟩
  · intro N _ _ n f hf φ hfΨ x
    exact degreewiseCompletion_scalarShift_levelLift Q' Ψ' c hΨ' ψq' hψqπ' limMap' hlimMapπ'
      Φ' hΦof' n f hf φ hfΨ x
  · intro T' hT' x
    exact degreewiseCompletion_scalarShift_limitIn Q' Ψ' c hΨ' ψq' hψqπ' limMap' hlimMapπ'
      Φ' hcomp' T' hT' x

end HodgeAtoms
