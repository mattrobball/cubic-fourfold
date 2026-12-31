module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.linear.api
public import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

/-- The forward comparison map between the two singular cohomology models on degree `m`. -/
noncomputable abbrev cohomologyModelFun (K : Type) [CommRing K] (X : TopCat) (m : ℕ) :
    TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) X m →ₗ[K]
      Cohomology K X m :=
  ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso K X)).hom.hom

/-- The inverse comparison map between the two singular cohomology models on degree `m`. -/
noncomputable abbrev cohomologyModelInvFun (K : Type) [CommRing K] (X : TopCat) (m : ℕ) :
    Cohomology K X m →ₗ[K]
      TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) X m :=
  ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso K X)).inv.hom

/-- The forward and inverse comparison maps cancel. -/
theorem cohomologyModelInvFun_fun (K : Type) [CommRing K] (X : TopCat) (m : ℕ)
    (α : TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) X m) :
    cohomologyModelInvFun K X m (cohomologyModelFun K X m α) = α := by
  let i := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso K X))
  have h : i.hom ≫ i.inv = 𝟙 _ := i.hom_inv_id
  exact congrArg (fun (φ : (TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) X m :
      ModuleCat K) ⟶ (TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) X m :
      ModuleCat K)) => φ.hom α) h

/-- The inverse and forward comparison maps cancel. -/
theorem cohomologyModelFun_invFun (K : Type) [CommRing K] (X : TopCat) (m : ℕ)
    (x : Cohomology K X m) :
    cohomologyModelFun K X m (cohomologyModelInvFun K X m x) = x := by
  let i := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso K X))
  have h : i.inv ≫ i.hom = 𝟙 _ := i.inv_hom_id
  exact congrArg (fun (φ : (Cohomology K X m : ModuleCat K) ⟶ (Cohomology K X m : ModuleCat K)) =>
    φ.hom x) h

/-- Capping with the fundamental class in Tau Ceti's model is the standard cap transported
along the canonical cochain comparison, written with `cohomologyModelFun`. -/
theorem tauCap_capFundamentalClass_modelFun (K : Type) [Field K] {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (p q : ℕ) {n : ℕ} (h : p + q = n)
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p) :
    (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q n h α).hom
        (coefficientFundamentalClass K n M o) =
      capFundamentalClass K n M o p q h (cohomologyModelFun K (TopCat.of M) p α) := by
  subst h
  rw [capFundamentalClass_standard]
  exact singularCapCohomologyModelComparison_bettiHcCochainIso K (TopCat.of M) p q α _

/-- Capping the inverse comparison of the Poincaré dual with the coefficient fundamental class
is `capFundamentalClass` of the Poincaré dual. -/
theorem tauCap_eInv_poincareDual_capFundamentalClass (K : Type) [Field K] (b : ℕ) (B : Type)
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (q : ℕ) (hq : q ≤ b)
    (y : Homology K (TopCat.of B) q) :
    ((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv (λ_ (𝟙_ (ModuleCat K))).hom
        (b - q) q b (Nat.sub_add_cancel hq)
        (cohomologyModelInvFun K (TopCat.of B) (b - q) (poincareDual K b B o q hq y))).hom
        (coefficientFundamentalClass K b B o) =
      capFundamentalClass K b B o (b - q) q (Nat.sub_add_cancel hq)
        (poincareDual K b B o q hq y) := by
  rw [tauCap_capFundamentalClass_modelFun K (M := B) (p := b - q) (q := q)
    (Nat.sub_add_cancel hq) o
    (cohomologyModelInvFun K (TopCat.of B) (b - q) (poincareDual K b B o q hq y))]
  rw [cohomologyModelFun_invFun]

/-- Standard cap against the transported coefficient fundamental class is `capFundamentalClass`. -/
theorem standardCap_fundamental_eq_capFundamentalClass (K : Type) [CommRing K] (b : ℕ) (B : Type)
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (p q : ℕ) (h : p + q = b)
    (α : Cohomology K (TopCat.of B) p) :
    standardCapCohomologyLinear K (TopCat.of B) p q α
        (cast (congrArg (fun i => (Homology K (TopCat.of B) i : Type)) h.symm)
          (coefficientFundamentalClass K b B o)) =
      capFundamentalClass K b B o p q h α :=
  (capFundamentalClass_standard K b B o p q h α).symm

/-- P1: for a degree-two class `a` on a compact oriented manifold `B` and a homology class `y`
of degree `2 + k` (with `2 + k ≤ b`), capping the degree-two cup `β ⌣ a` (where
`β = e⁻¹ (PD y)`) with the coefficient fundamental class is the standard cap of `e a`
applied to `y`. -/
theorem tauCap_cup_poincareDual_fundamental (K : Type) [Field K] (b : ℕ) (B : Type)
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (a : TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) (TopCat.of B) 2)
    (k : ℕ) (hk : 2 + k ≤ b) (y : Homology K (TopCat.of B) (2 + k)) :
    ((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv (λ_ (𝟙_ (ModuleCat K))).hom
        ((b - (2 + k)) + 2) k b (by omega)
        ((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv (λ_ (𝟙_ (ModuleCat K))).hom
          (b - (2 + k)) 2 ((b - (2 + k)) + 2) rfl
          (cohomologyModelInvFun K (TopCat.of B) (b - (2 + k))
            (poincareDual K b B o (2 + k) hk y))
          a)).hom (coefficientFundamentalClass K b B o) =
      standardCapCohomologyLinear K (TopCat.of B) 2 k (cohomologyModelFun K (TopCat.of B) 2 a) y := by
  have hA : (b - (2 + k)) + (2 + k) = b := Nat.sub_add_cancel hk
  have h1 : capFundamentalClass K b B o (b - (2 + k)) (2 + k) hA
      (poincareDual K b B o (2 + k) hk y) = y := by
    rw [← standardCap_fundamental_eq_capFundamentalClass K b B o (b - (2 + k)) (2 + k) hA
      (poincareDual K b B o (2 + k) hk y)]
    exact poincareDual_spec K b B o (2 + k) hk y
  have hcap1 : ((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv
      (λ_ (𝟙_ (ModuleCat K))).hom (b - (2 + k)) (2 + k) b hA
      (cohomologyModelInvFun K (TopCat.of B) (b - (2 + k))
        (poincareDual K b B o (2 + k) hk y))).hom
      (coefficientFundamentalClass K b B o) = y := by
    rw [tauCap_eInv_poincareDual_capFundamentalClass K b B o (2 + k) hk y]
    exact h1
  have hcap1 : ((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv
      (ρ_ (𝟙_ (ModuleCat K))).hom (b - (2 + k)) (2 + k) b hA
      (cohomologyModelInvFun K (TopCat.of B) (b - (2 + k))
        (poincareDual K b B o (2 + k) hk y))).hom
      (coefficientFundamentalClass K b B o) = y := by
    rw [show (ρ_ (𝟙_ (ModuleCat K))).hom = (λ_ (𝟙_ (ModuleCat K))).hom from unitors_equal.symm]
    rw [tauCap_eInv_poincareDual_capFundamentalClass K b B o (2 + k) hk y]
    exact h1
  have hassoc := congrArg
    (fun φ : (Homology K (TopCat.of B) b : ModuleCat K) ⟶ (Homology K (TopCat.of B) k : ModuleCat K) =>
      φ.hom (coefficientFundamentalClass K b B o))
    (TopCat.singularCap_assoc (X := TopCat.of B) (k := K) (p := b - (2 + k)) (q := 2) (r := k)
      (m := 2 + k) (n := b) hA rfl
      (cohomologyModelInvFun K (TopCat.of B) (b - (2 + k))
        (poincareDual K b B o (2 + k) hk y)) a)
  rw [show (λ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal]
  rw [← hassoc]
  change ((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv
      (ρ_ (𝟙_ (ModuleCat K))).hom 2 k (2 + k) rfl a).hom
      (((TopCat.of B).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv (ρ_ (𝟙_ (ModuleCat K))).hom
        (b - (2 + k)) (2 + k) b hA
        (cohomologyModelInvFun K (TopCat.of B) (b - (2 + k))
          (poincareDual K b B o (2 + k) hk y))).hom (coefficientFundamentalClass K b B o)) =
    standardCapCohomologyLinear K (TopCat.of B) 2 k (cohomologyModelFun K (TopCat.of B) 2 a) y
  rw [hcap1]
  rw [show (ρ_ (𝟙_ (ModuleCat K))).hom = (λ_ (𝟙_ (ModuleCat K))).hom from unitors_equal.symm]
  exact singularCapCohomologyModelComparison_bettiHcCochainIso K (TopCat.of B) 2 k a y

end HodgeAtoms
