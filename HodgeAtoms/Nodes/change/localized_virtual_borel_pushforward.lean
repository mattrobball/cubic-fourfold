module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
public import Mathlib.Algebra.Algebra.Bilinear

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped TensorProduct

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

namespace HodgeAtoms

local notation "Htop(" X ")" =>
  DirectSum ℕ (fun j => (TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) X j : Type))

local notation "Hdual(" B ")" =>
  DirectSum ℕ (fun j => (Cohomology ℚ (TopCat.of B) j : Type))

variable {G : TopCat} {F : Type} [TopologicalSpace F] [T2Space F]
variable (b v : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
variable (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b) (ev : G ⟶ TopCat.of F)

/-- The finite-stage rational cap, pushforward and Poincaré duality are bilinear in
the homology class and in the total cohomology insertion. -/
theorem virtualBorelPushforward_bilinear :
    ∃ L : Homology ℚ G v →ₗ[ℚ] Htop(G) →ₗ[ℚ] Hdual(F),
      ∀ z a, L z a = virtualBorelPushforward ℚ b v o ev z a := by
  classical
  let pd (k : ℕ) (hk : k ≤ b) :
      Homology ℚ (TopCat.of F) k →ₗ[ℚ] Cohomology ℚ (TopCat.of F) (b - k) :=
    { toFun := fun z => poincareDual ℚ b F o k hk z
      map_add' := by
        intro x y
        exact (poincareDualExistsUnique ℚ b F o k hk (x + y)).unique
          (poincareDual_spec ℚ b F o k hk (x + y))
          (by rw [map_add, LinearMap.add_apply, poincareDual_spec, poincareDual_spec])
      map_smul' := by
        intro c x
        exact (poincareDualExistsUnique ℚ b F o k hk (c • x)).unique
          (poincareDual_spec ℚ b F o k hk (c • x))
          (by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply, poincareDual_spec]) }
  let term (j : ℕ) :
      Homology ℚ G v →ₗ[ℚ] (Hβ(ℚ : G) j →ₗ[ℚ] Hdual(F)) :=
    LinearMap.mk₂ ℚ
      (fun z a =>
        if h : j ≤ v ∧ v ≤ b + j then
          have hbj : v - j ≤ b := by omega
          DirectSum.lof ℚ ℕ (fun k => (Cohomology ℚ (TopCat.of F) k : Type))
            (b - (v - j))
            (pd (v - j) hbj
              (homologyMap ℚ (v - j) ev
                ((G.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
                  (λ_ (ModuleCat.of ℚ ℚ)).hom j (v - j) v
                  (Nat.add_sub_of_le h.1) a).hom z)))
        else 0)
      (by
        intro z₁ z₂ a
        by_cases h : j ≤ v ∧ v ≤ b + j
        · simp [h]
        · simp [h])
      (by
        intro c z a
        by_cases h : j ≤ v ∧ v ≤ b + j
        · simp [h]
        · simp [h])
      (by
        intro z a₁ a₂
        by_cases h : j ≤ v ∧ v ≤ b + j
        · simp [h, ModuleCat.hom_add]
        · simp [h])
      (by
        intro c z a
        by_cases h : j ≤ v ∧ v ≤ b + j
        · simp [h, ModuleCat.hom_smul]
        · simp [h])
  let lift (j : ℕ) :
      Homology ℚ G v →ₗ[ℚ] Htop(G) →ₗ[ℚ] Hdual(F) :=
    { toFun := fun z => (term j z).comp (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j)
      map_add' := by
        intro z₁ z₂
        apply LinearMap.ext
        intro a
        change term j (z₁ + z₂) (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a) =
          term j z₁ (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a) +
            term j z₂ (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a)
        simpa only [LinearMap.add_apply] using
          congrArg (fun q => q (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a))
            ((term j).map_add z₁ z₂)
      map_smul' := by
        intro c z
        apply LinearMap.ext
        intro a
        change term j (c • z) (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a) =
          c • term j z (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a)
        simpa only [LinearMap.smul_apply] using
          congrArg (fun q => q (DirectSum.component ℚ ℕ (Hβ(ℚ : G)) j a))
            ((term j).map_smul c z) }
  let L : Homology ℚ G v →ₗ[ℚ] Htop(G) →ₗ[ℚ] Hdual(F) :=
    ∑ j ∈ Finset.range (v + 1), lift j
  refine ⟨L, ?_⟩
  intro z a
  rw [virtualBorelPushforward_apply]
  let f (z : Homology ℚ G v) (a : Htop(G)) (j : ℕ) : Hdual(F) :=
    if h : j ≤ v ∧ v - j ≤ b then
      DirectSum.of (fun k => ↥(Cohomology ℚ (TopCat.of F) k))
        (b - (v - j))
        (pd (v - j) h.2
          (homologyMap ℚ (v - j) ev
            ((G.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
              (λ_ (ModuleCat.of ℚ ℚ)).hom j (v - j) v
              (Nat.add_sub_of_le h.1) (a j)).hom z)))
    else 0
  have hterm (j : ℕ) : (lift j) z a = f z a j := by
    change term j z (a j) = f z a j
    simp only [term, LinearMap.mk₂_apply, f]
    simp only [Nat.sub_le_iff_le_add]
    simp only [DirectSum.lof_eq_of]
  have hzeroRange : ∀ j, j ∉ Finset.range (v + 1) → f z a j = 0 := by
    intro j hj
    have hjlt : ¬ j < v + 1 := by
      intro hjlt
      exact hj (Finset.mem_range.mpr hjlt)
    have hjv : ¬ j ≤ v := by omega
    simp [f, hjv]
  have hzeroSupport : ∀ j, j ∉ a.support → f z a j = 0 := by
    intro j hj
    have haj : a j = 0 := (DFinsupp.notMem_support_iff).1 hj
    simp [f, haj]
  have hsum :
      (∑ j ∈ Finset.range (v + 1), f z a j) = (∑ j ∈ a.support, f z a j) := by
    calc
      (∑ j ∈ Finset.range (v + 1), f z a j) =
          (∑ j ∈ Finset.range (v + 1) ∪ a.support, f z a j) := by
            apply Finset.sum_subset Finset.subset_union_left
            intro j hjU hjNotRange
            exact hzeroRange j hjNotRange
      _ = (∑ j ∈ a.support, f z a j) := by
            symm
            apply Finset.sum_subset Finset.subset_union_right
            intro j hjU hjNotSupport
            exact hzeroSupport j hjNotSupport
  calc
    L z a = (∑ j ∈ Finset.range (v + 1), lift j z) a := by
      dsimp only [L]
      rw [LinearMap.sum_apply]
    _ = ∑ j ∈ Finset.range (v + 1), f z a j := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun j hj => hterm j)
    _ = ∑ j ∈ a.support, f z a j := hsum

/-- Extend the rational cap, pushforward and Poincaré duality in both inputs
to a coefficient algebra. For compact fixed components the homology input is
the ordinary factor of Borel–Moore homology in the trivial-action Künneth
presentation. Localization is on the coefficient algebra, so no equivariant
parameter is inverted in a truncated finite Borel approximation. -/
@[blueprint "localized_virtual_borel_pushforward"]
def localizedVirtualBorelPushforward (A : Type) [CommRing A] [Algebra ℚ A] :
    (A ⊗[ℚ] Homology ℚ G v) →ₗ[ℚ] (A ⊗[ℚ] Htop(G)) →ₗ[ℚ] (A ⊗[ℚ] Hdual(F)) :=
  TensorProduct.map₂ (LinearMap.mul ℚ A) (virtualBorelPushforward_bilinear b v o ev).choose

/-- On pure tensors the scalar factors multiply and the rational class is
capped, pushed forward and dualized by the finite-stage operation. -/
theorem localizedVirtualBorelPushforward_tmul (A : Type) [CommRing A] [Algebra ℚ A]
    (s t : A) (z : Homology ℚ G v) (a : Htop(G)) :
    localizedVirtualBorelPushforward b v o ev A (s ⊗ₜ[ℚ] z) (t ⊗ₜ[ℚ] a) =
      (s * t) ⊗ₜ[ℚ] virtualBorelPushforward ℚ b v o ev z a := by
  unfold localizedVirtualBorelPushforward
  rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
    (virtualBorelPushforward_bilinear b v o ev).choose_spec]
  rfl

end HodgeAtoms
