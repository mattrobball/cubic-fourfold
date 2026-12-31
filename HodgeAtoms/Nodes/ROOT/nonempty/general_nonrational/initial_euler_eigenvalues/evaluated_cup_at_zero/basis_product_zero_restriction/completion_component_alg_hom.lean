module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degreewise_completion_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower_public.quotientTowerLimEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api

public section

open CategoryTheory
open scoped DirectSum

universe u v

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The degree-`w` component of the image under the map induced on degreewise completions is the
degree-`w` map applied to the degree-`w` component. -/
theorem degreewiseCompletionComponent_algHom
    {R : Type v} [CommRing R]
    {P₁ : Type u} [Ring P₁] [Algebra R P₁]
    {G₁ : ℤ → Submodule R P₁}
    {K₁ : ∀ w : ℤ, ℕ → Submodule R (G₁ w)} {J₁ : ℕ → Ideal P₁}
    {alg_mem₁ : ∀ a : R, algebraMap R P₁ a ∈ G₁ 0}
    {hmul₁ : ∀ a b (x : G₁ a) (y : G₁ b), (x : P₁) * (y : P₁) ∈ G₁ (a + b)}
    (d₁ : QuotientComponentProductData G₁ K₁ J₁ alg_mem₁ hmul₁)
    {P₂ : Type u} [Ring P₂] [Algebra R P₂]
    {G₂ : ℤ → Submodule R P₂}
    {K₂ : ∀ w : ℤ, ℕ → Submodule R (G₂ w)} {J₂ : ℕ → Ideal P₂}
    {alg_mem₂ : ∀ a : R, algebraMap R P₂ a ∈ G₂ 0}
    {hmul₂ : ∀ a b (x : G₂ a) (y : G₂ b), (x : P₂) * (y : P₂) ∈ G₂ (a + b)}
    (d₂ : QuotientComponentProductData G₂ K₂ J₂ alg_mem₂ hmul₂)
    (f : ∀ w : ℤ, (d₁.quotientTower w).lim →ₗ[R] (d₂.quotientTower w).lim)
    (hscalar : ∀ c : R, f 0 (d₁.scalarSequence c) = d₂.scalarSequence c)
    (hmul : ∀ (u v : ℤ) (x : (d₁.quotientTower u).lim) (y : (d₁.quotientTower v).lim),
      f (u + v) (d₁.coordinatewiseProduct u v x y) =
        d₂.coordinatewiseProduct u v (f u x) (f v y))
    (x : degreewiseBulkCoordinateCompletion d₁) (w : ℤ) :
    degreewiseCompletionComponent d₂ ((degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul).hom x) w =
      f w (degreewiseCompletionComponent d₁ x w) := by
  rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply]
  have hF : ((degreewiseCompletionAlgHom d₁ d₂ f hscalar hmul).hom).toLinearMap =
      DirectSum.lmap (R := R) f := by
    apply DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro a
    change DirectSum.toModule R ℤ _
      (fun w => (DirectSum.lof R ℤ (fun j => ↥((d₂.quotientTower j).lim)) w).comp (f w))
      (DirectSum.lof R ℤ (fun j => ↥((d₁.quotientTower j).lim)) i a) =
        DirectSum.lmap (R := R) f (DirectSum.lof R ℤ (fun j => ↥((d₁.quotientTower j).lim)) i a)
    simp only [DirectSum.toModule_lof, DirectSum.lmap_lof, LinearMap.comp_apply]
  exact (congrArg (fun t : ⨁ i : ℤ, ↥((d₂.quotientTower i).lim) => t w)
    (LinearMap.congr_fun hF x)).trans (DirectSum.lmap_apply f _ w)

/-- The degree-`w` component of the canonical image of `z` is the quotient sequence of the
degree-`w` part of `z`. -/
theorem degreewiseCompletionComponent_canonicalMap
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (z : P) (w : ℤ) :
    degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q z) w =
      TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm z w) := by
  rw [degreewiseCompletionComponent_eq_apply]
  change (DirectSum.lmap (R := R)
    (fun u => TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u))
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm z)) w = _
  rw [DirectSum.lmap_apply]

/-- The degree-`w` component of the canonical image of a homogeneous element of degree `w` is its
quotient sequence. -/
theorem degreewiseCompletionComponent_canonicalMap_coe
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (g : G w) :
    degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (g : P)) w =
      TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g := by
  rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionCanonicalMap_of_mem]
  exact DirectSum.of_eq_same _ _

/-- If `x` and the canonical image of `z` have the same level-`n` projection in degree `w`, then
the level-`n` component of `x` is the class of the degree-`w` part of `z`. -/
theorem quotientTowerLimEquiv_eq_mk_of_canonicalMap
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (x : (q.quotientTower w).lim)
    (z : P) (n : ℕ)
    (h : (q.quotientTower w).limπ n x = (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q z) w)) :
    (q.quotientTowerLimEquiv w x).1 n = Submodule.Quotient.mk
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm z w) := by
  rw [degreewiseCompletionComponent_canonicalMap] at h
  have h2 := h.trans (LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n) _)
  have h3 := (TauCeti.ModuleTower.limπ_apply (q.quotientTower w) n x).symm.trans h2
  exact (QuotientComponentProductData.quotientTowerLimEquiv_apply q w x n).trans
    ((congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n) h3).trans
      (TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ _ _))

/-- If the level-`n` component of `x` in degree `w` is the class of the homogeneous element `b`,
then `x` and the canonical image of `b` have the same level-`n` projection. -/
theorem limπ_eq_limπ_canonicalMap_of_quotientTowerLimEquiv
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ) (x : (q.quotientTower w).lim)
    (b : G w) (n : ℕ)
    (h : (q.quotientTowerLimEquiv w x).1 n = Submodule.Quotient.mk b) :
    (q.quotientTower w).limπ n x = (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q (b : P)) w) := by
  rw [degreewiseCompletionComponent_canonicalMap_coe]
  have h2 := LinearMap.congr_fun
    (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n) b
  refine Eq.trans ?_ h2.symm
  apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n).injective
  refine (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n)
    (TauCeti.ModuleTower.limπ_apply (q.quotientTower w) n x)).trans ?_
  exact (QuotientComponentProductData.quotientTowerLimEquiv_apply q w x n).symm.trans
    (h.trans (TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ _ _ _ _).symm)

end HodgeAtoms
