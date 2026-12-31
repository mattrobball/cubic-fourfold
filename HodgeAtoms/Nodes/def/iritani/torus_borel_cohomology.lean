module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.Algebra.DirectSum.Ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.Algebra.Module.ExtendByZero

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- Families, indexed by the coordinates of the torus, of nonzero vectors of `ℂ^(n+1)`. -/
def TorusVectors (ι : Type) (n : ℕ) : Type := ι → 𝔼[n]

/-- The product topology on families of nonzero vectors. -/
instance torusVectorsTopology (ι : Type) (n : ℕ) : TopologicalSpace (TorusVectors ι n) :=
  inferInstanceAs (TopologicalSpace (ι → 𝔼[n]))

attribute [local instance high] SubMulAction.mulAction in
/-- The coordinatewise scalar action of `(ℂˣ)^ι` on families of nonzero vectors. -/
instance torusVectorsAction (ι : Type) (n : ℕ) : MulAction (ι → ℂˣ) (TorusVectors ι n) :=
  inferInstanceAs (MulAction (ι → ℂˣ) (ι → 𝔼[n]))

/-- The `n`-th finite complex Borel model `(∏_i (ℂ^(n+1) ∖ {0})) ×_{(ℂˣ)^ι} Y` of a space `Y`
with an action of the torus `(ℂˣ)^ι`. -/
def torusBorelApproximation (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    (n : ℕ) : TopCat.{0} :=
  TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y)

/-- The map of finite Borel models induced by maps of the vector families and of the spaces which
are equivariant along a homomorphism of tori. -/
@[no_expose] def torusBorelDescend {ι κ Y Z : Type} [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] (φ : (ι → ℂˣ) →* (κ → ℂˣ)) {n m : ℕ}
    (e : C(TorusVectors ι n, TorusVectors κ m)) (he : ∀ t v, e (t • v) = φ t • e v)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) :
    torusBorelApproximation ι Y n ⟶ torusBorelApproximation κ Z m :=
  TopCat.ofHom
    { toFun := Quotient.lift
        (fun p : TorusVectors ι n × Y => TauCeti.BalancedProduct.mk (κ → ℂˣ) (e p.1) (f p.2)) (by
          rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
          obtain rfl : t • b = a := congrArg Prod.fst ht
          obtain rfl : t • y' = y := congrArg Prod.snd ht
          change TauCeti.BalancedProduct.mk (κ → ℂˣ) (e (t • b)) (f (t • y')) =
            TauCeti.BalancedProduct.mk (κ → ℂˣ) (e b) (f y')
          rw [he, hf, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp (Continuous.prodMap e.continuous f.continuous)) _ }

/-- The map of finite torus Borel models which extends every coordinate vector by zero. -/
@[no_expose] def torusBorelInclusion (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    {n m : ℕ} (h : n ≤ m) : torusBorelApproximation ι Y n ⟶ torusBorelApproximation ι Y m :=
  torusBorelDescend (MonoidHom.id _)
    ⟨fun v i => padNonzero h (v i), continuous_pi fun i =>
      ((Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right h 1))).continuous.comp
          (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _⟩
    (fun t v => by
      funext i
      apply Subtype.ext
      change Function.ExtendByZero.continuousLinearMap ℂ ℂ _ ((t i : ℂ) • (v i).val) =
        (t i : ℂ) • Function.ExtendByZero.continuousLinearMap ℂ ℂ _ (v i).val
      exact map_smul (Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right h 1))) (t i : ℂ) (v i).val)
    (ContinuousMap.id Y) (fun _ _ => rfl)

/-- Torus-equivariant Borel cohomology `H^*_{(ℂˣ)^ι}(Y; ℂ)`: families of classes on the finite
Borel models, of uniformly bounded degree, compatible with restriction to smaller models. -/
@[blueprint "torus_borel_cohomology", no_expose]
def torusBorelCohomology (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] :
    Subalgebra ℂ (∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) where
  carrier := {x | (∀ n m (h : n ≤ m),
      ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom (x m) = x n) ∧
    ∃ N : ℕ, ∀ n k, N < k → (x n) k = 0}
  add_mem' := by
    rintro x y ⟨hx, N, hN⟩ ⟨hy, M, hM⟩
    refine ⟨fun n m h => ?_, max N M, fun n k hk => ?_⟩
    · change ordinaryCohomologyPullback ℂ _ (x m + y m) = x n + y n
      rw [map_add, hx, hy]
    · change (x n + y n) k = 0
      rw [DirectSum.add_apply, hN n k (lt_of_le_of_lt (le_max_left _ _) hk),
        hM n k (lt_of_le_of_lt (le_max_right _ _) hk), add_zero]
  mul_mem' := by
    classical
    rintro x y ⟨hx, N, hN⟩ ⟨hy, M, hM⟩
    refine ⟨fun n m h => ?_, N + M, fun n k hk => ?_⟩
    · change ordinaryCohomologyPullback ℂ _ (x m * y m) = x n * y n
      rw [map_mul, hx, hy]
    · change (x n * y n) k = 0
      rw [DirectSum.mul_eq_sum_support_ghas_mul]
      rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : p.1 ≤ N := by
        by_contra hc
        exact (DFinsupp.mem_support_iff.mp (Finset.mem_product.mp hp).1) (hN n _ (by omega))
      have h2 : p.2 ≤ M := by
        by_contra hc
        exact (DFinsupp.mem_support_iff.mp (Finset.mem_product.mp hp).2) (hM n _ (by omega))
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  algebraMap_mem' := by
    classical
    intro c
    refine ⟨fun n m h => ?_, 0, fun n k hk => ?_⟩
    · exact (ordinaryCohomologyPullback ℂ (torusBorelInclusion ι Y h).hom).commutes c
    · change (algebraMap ℂ (OrdinaryCohomologyRing (torusBorelApproximation ι Y n) ℂ) c) k = 0
      rw [DirectSum.algebraMap_apply]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)

end HodgeAtoms
