module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

public section

namespace HodgeAtoms

/-- A graded algebra map whose filtration control is cofinal induces
scalar- and product-preserving maps on the towers of homogeneous quotients. -/
theorem cofinalGradedCompletionMap
    {R : Type} [CommRing R]
    {P Q : Type} [Ring P] [Ring Q]
    [Algebra R P] [Algebra R Q]
    {GP : ℤ → Submodule R P} {GQ : ℤ → Submodule R Q}
    {KP : ∀ w : ℤ, ℕ → Submodule R (GP w)}
    {KQ : ∀ w : ℤ, ℕ → Submodule R (GQ w)}
    {JP : ℕ → Ideal P} {JQ : ℕ → Ideal Q}
    {algP : ∀ a : R, algebraMap R P a ∈ GP 0}
    {algQ : ∀ a : R, algebraMap R Q a ∈ GQ 0}
    {mulP : ∀ u v (x : GP u) (y : GP v), (x : P) * y ∈ GP (u + v)}
    {mulQ : ∀ u v (x : GQ u) (y : GQ v), (x : Q) * y ∈ GQ (u + v)}
    (φ : P →ₐ[R] Q)
    (sQ : QuotientComponentProductData GP KP JP algP mulP)
    (tQ : QuotientComponentProductData GQ KQ JQ algQ mulQ)
    (hgraded : ∀ (w : ℤ) (p : GP w), φ p.1 ∈ GQ w)
    (hcontrol : ∀ (w : ℤ) (N : ℕ), ∃ K : ℕ,
      ∀ (p : GP w), p.1 ∈ JP K → φ p.1 ∈ JQ N) :
    ∃ G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim,
      (∀ a : R, G 0 (sQ.scalarSequence a) = tQ.scalarSequence a) ∧
      (∀ (u v : ℤ) x y,
        G (u + v) (sQ.coordinatewiseProduct u v x y) =
          tQ.coordinatewiseProduct u v (G u x) (G v y)) ∧
      (∀ (w : ℤ) (N : ℕ), ∃ K : ℕ,
        (sQ.quotientTower w).limFiltration K ≤
          ((tQ.quotientTower w).limFiltration N).comap (G w)) ∧
      (∀ (w : ℤ) (p : GP w), ∃ q : GQ w,
        q.val = φ p.val ∧
        G w (TauCeti.ModuleTower.toLimQuotients (KP w) (sQ.kernel_antitone w) p) =
          TauCeti.ModuleTower.toLimQuotients (KQ w) (tQ.kernel_antitone w) q) := by
  let f : ∀ w : ℤ, GP w →ₗ[R] GQ w := fun w =>
    (φ.toLinearMap.comp (GP w).subtype).codRestrict (GQ w) (fun p => hgraded w p)
  have hf_apply : ∀ w (p : GP w), ((f w p : GQ w) : Q) = φ p := fun _ _ => rfl
  have hf : ∀ w n, ∃ m, KP w m ≤ (KQ w n).comap (f w) := by
    intro w n
    obtain ⟨K, hK⟩ := hcontrol w n
    refine ⟨K, fun p hp => ?_⟩
    rw [Submodule.mem_comap, tQ.kernel_iff, hf_apply]
    exact hK p ((sQ.kernel_iff w K p).1 hp)
  let G : ∀ w : ℤ, (sQ.quotientTower w).lim →ₗ[R] (tQ.quotientTower w).lim := fun w =>
    TauCeti.ModuleTower.limQuotientsMap (sQ.kernel_antitone w) (tQ.kernel_antitone w)
      (f w) (hf w)
  have hG : ∀ (w : ℤ) (x : (sQ.quotientTower w).lim) (n m : ℕ)
      (_ : KP w m ≤ (KQ w n).comap (f w)) (b : GP w)
      (_ : TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
        ((sQ.quotientTower w).limπ m x) = Submodule.Quotient.mk b),
      TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
        ((tQ.quotientTower w).limπ n (G w x)) = Submodule.Quotient.mk (f w b) := by
    intro w x n m hm b hb
    have hb' : TauCeti.ModuleTower.quotientsπ (KP w) (sQ.kernel_antitone w) m b =
        (sQ.quotientTower w).limπ m x := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m).injective
      rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, hb]
    have := TauCeti.ModuleTower.limπ_limQuotientsMap (sQ.kernel_antitone w)
      (tQ.kernel_antitone w) (f w) (hf w) hm hb'
    change TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
        ((TauCeti.ModuleTower.quotients (KQ w) (tQ.kernel_antitone w)).limπ n
          (TauCeti.ModuleTower.limQuotientsMap (sQ.kernel_antitone w) (tQ.kernel_antitone w)
            (f w) (hf w) x)) = _
    rw [this, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  have hrep : ∀ (w : ℤ) (x : (sQ.quotientTower w).lim) (m : ℕ), ∃ b : GP w,
      TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
        ((sQ.quotientTower w).limπ m x) = Submodule.Quotient.mk b := by
    intro w x m
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _
      (TauCeti.ModuleTower.quotientsObjEquiv (KP w) (sQ.kernel_antitone w) m
        ((sQ.quotientTower w).limπ m x))
    exact ⟨b, hb.symm⟩
  have hext : ∀ (w : ℤ) (y z : (tQ.quotientTower w).lim),
      (∀ n, TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
          ((tQ.quotientTower w).limπ n y) =
        TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n
          ((tQ.quotientTower w).limπ n z)) → y = z := by
    intro w y z h
    exact TauCeti.ModuleTower.lim_ext _ fun n =>
      (TauCeti.ModuleTower.quotientsObjEquiv (KQ w) (tQ.kernel_antitone w) n).injective (h n)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro a
    refine hext 0 _ _ fun n => ?_
    obtain ⟨m, hm⟩ := hf 0 n
    rw [hG 0 _ n m hm ⟨algebraMap R P a, algP a⟩ (by
      rw [TauCeti.ModuleTower.limπ_apply, sQ.scalarSequence_apply, sQ.scalar_mk]),
      TauCeti.ModuleTower.limπ_apply, tQ.scalarSequence_apply, tQ.scalar_mk]
    congr 1
    apply Subtype.ext
    rw [hf_apply]
    exact φ.commutes a
  · intro u v x y
    refine hext (u + v) _ _ fun n => ?_
    obtain ⟨m₁, hm₁⟩ := hf u n
    obtain ⟨m₂, hm₂⟩ := hf v n
    obtain ⟨m₃, hm₃⟩ := hf (u + v) n
    have hu : KP u (max m₁ (max m₂ m₃)) ≤ (KQ u n).comap (f u) :=
      (sQ.kernel_antitone u (le_max_left _ _)).trans hm₁
    have hv : KP v (max m₁ (max m₂ m₃)) ≤ (KQ v n).comap (f v) :=
      (sQ.kernel_antitone v ((le_max_left _ _).trans (le_max_right _ _))).trans hm₂
    have huv : KP (u + v) (max m₁ (max m₂ m₃)) ≤ (KQ (u + v) n).comap (f (u + v)) :=
      (sQ.kernel_antitone (u + v) ((le_max_right _ _).trans (le_max_right _ _))).trans hm₃
    obtain ⟨a, ha⟩ := hrep u x (max m₁ (max m₂ m₃))
    obtain ⟨b, hb⟩ := hrep v y (max m₁ (max m₂ m₃))
    have hsrc : TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v)) (sQ.kernel_antitone (u + v))
        (max m₁ (max m₂ m₃))
        ((sQ.quotientTower (u + v)).limπ (max m₁ (max m₂ m₃))
          (sQ.coordinatewiseProduct u v x y)) =
        Submodule.Quotient.mk ⟨(a : P) * b, mulP u v a b⟩ := by
      rw [TauCeti.ModuleTower.limπ_apply]
      change TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v)) (sQ.kernel_antitone (u + v)) _
          ((TauCeti.ModuleTower.quotientsObjEquiv (KP (u + v))
            (sQ.kernel_antitone (u + v)) _).symm
            (sQ.product u v _
              (TauCeti.ModuleTower.quotientsObjEquiv (KP u) (sQ.kernel_antitone u) _ (x.1 _))
              (TauCeti.ModuleTower.quotientsObjEquiv (KP v) (sQ.kernel_antitone v) _
                (y.1 _)))) = _
      rw [LinearEquiv.apply_symm_apply, ← TauCeti.ModuleTower.limπ_apply,
        ← TauCeti.ModuleTower.limπ_apply, ha, hb, sQ.product_mk]
    rw [hG (u + v) _ n _ huv _ hsrc, TauCeti.ModuleTower.limπ_apply]
    change _ = TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v)) (tQ.kernel_antitone (u + v)) n
        ((TauCeti.ModuleTower.quotientsObjEquiv (KQ (u + v))
          (tQ.kernel_antitone (u + v)) n).symm
          (tQ.product u v n
            (TauCeti.ModuleTower.quotientsObjEquiv (KQ u) (tQ.kernel_antitone u) n
              ((G u x).1 n))
            (TauCeti.ModuleTower.quotientsObjEquiv (KQ v) (tQ.kernel_antitone v) n
              ((G v y).1 n))))
    rw [LinearEquiv.apply_symm_apply, ← TauCeti.ModuleTower.limπ_apply,
      ← TauCeti.ModuleTower.limπ_apply, hG u x n _ hu a ha, hG v y n _ hv b hb, tQ.product_mk]
    congr 1
    apply Subtype.ext
    change φ ((a : P) * b) = φ a * φ b
    exact map_mul φ _ _
  · intro w N
    cases N with
    | zero =>
      exact ⟨0, fun x _ => by
        rw [Submodule.mem_comap, TauCeti.ModuleTower.limFiltration_zero]
        exact Submodule.mem_top⟩
    | succ n =>
      obtain ⟨m, hm⟩ := hf w n
      exact ⟨m + 1, TauCeti.ModuleTower.limFiltration_le_comap_limQuotientsMap _ _ _ _ _ hm⟩
  · intro w p
    exact ⟨f w p, rfl, TauCeti.ModuleTower.limQuotientsMap_toLimQuotients _ _ _ _ p⟩

end HodgeAtoms
