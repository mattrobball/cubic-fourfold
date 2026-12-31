module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward_linear
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped Classical

namespace HodgeAtoms

local notation "Hβ(" K ":" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) X j : Type))

/-! ### Cap--cup associativity -/

section CapAssoc

/-- Cap--cup associativity in Tau Ceti's model: capping first with `a` (degree `p`) and then
with `b` (degree `q`) is capping with the cup `a ⨆ b`. -/
theorem singularCap_assoc_field (K : Type) [Field K] {X : TopCat}
    {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
    (a : Hβ(K : X) p) (b : Hβ(K : X) q) (z : Homology K X n) :
    ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (ρ_ (ModuleCat.of K K)).hom
        q r m hq b).hom
        (((X.singularCap K (λ_ (ModuleCat.of K K)).inv (ρ_ (ModuleCat.of K K)).hom
          p m n hp a).hom z))) =
      ((X.singularCap K (λ_ (ModuleCat.of K K)).inv
        (ρ_ (ModuleCat.of K K)).hom (p + q) r n (by omega)
        (X.singularCup K (λ_ (ModuleCat.of K K)).inv (ρ_ (ModuleCat.of K K)).hom
          p q (p + q) rfl a b)).hom z) := by
  have h := congrArg (fun φ => φ.hom z)
    (TopCat.singularCap_assoc (X := X) (k := K) (p := p) (q := q) (r := r) (m := m) (n := n)
      hp hq a b)
  exact h

/-- The pushforward projection formula for `homologyMap`: for a map `p : X ⟶ B`, a degree-two
class `b` on `B` and a homology class `w` of `X` in degree `n` with `2 + q = n`,
`p_*((p^* b) ⌢ w) = b ⌢ p_* w`. -/
theorem homologyMap_singularCap_pullback (K : Type) [Field K] {X B : TopCat} (p : X ⟶ B)
    {q n : ℕ} (h : 2 + q = n) (b : Hβ(K : B) 2) (w : Homology K X n) :
    homologyMap K q p
        (((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          2 q n h ((TopCat.singularCohomologyMap p 2).hom b)).hom w)) =
      ((B.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 q n h
        b).hom (homologyMap K n p w)) := by
  have h' := TopCat.singularCap_naturality (X := X) (Y := B) p K
    (u := (λ_ (ModuleCat.of K K)).inv) (μ := (λ_ (ModuleCat.of K K)).hom)
    (p := 2) (q := q) (n := n) h b
  exact congrArg (fun φ => φ.hom w) h'

end CapAssoc

/-! ### Total-cohomology maps and P2 -/

section P2

variable {K : Type} [CommRing K]

/-- Componentwise inverse comparison of total cohomology (HodgeConjecture model to Tau Ceti). -/
noncomputable def cohomologyInvTotal {B : TopCat} :
    DirectSum ℕ (fun j => ↥(Cohomology K B j)) →ₗ[K] DirectSum ℕ (Hβ(K : B)) :=
  DirectSum.toModule K ℕ (DirectSum ℕ (Hβ(K : B))) fun q =>
    (DirectSum.lof K ℕ (Hβ(K : B)) q).comp (cohomologyModelInvFun K B q)

/-- Componentwise forward comparison of total cohomology (Tau Ceti to HodgeConjecture model). -/
noncomputable def cohomologyFunTotal {B : TopCat} :
    DirectSum ℕ (Hβ(K : B)) →ₗ[K] DirectSum ℕ (fun j => ↥(Cohomology K B j)) :=
  DirectSum.toModule K ℕ (DirectSum ℕ (fun j => ↥(Cohomology K B j))) fun q =>
    (DirectSum.lof K ℕ (fun j => ↥(Cohomology K B j)) q).comp (cohomologyModelFun K B q)

theorem cohomologyInvTotal_of {B : TopCat} (q : ℕ) (x : ↥(Cohomology K B q)) :
    cohomologyInvTotal (DirectSum.of (fun j => ↥(Cohomology K B j)) q x) =
      DirectSum.of (Hβ(K : B)) q (cohomologyModelInvFun K B q x) := by
  change (DFinsupp.lsum ℕ (fun q => (DirectSum.lof K ℕ (Hβ(K : B)) q).comp
    (cohomologyModelInvFun K B q))) (DFinsupp.single q x) = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]
  change DirectSum.lof K ℕ (Hβ(K : B)) q (cohomologyModelInvFun K B q x) = _
  rw [DirectSum.lof_eq_of]

theorem cohomologyFunTotal_of {B : TopCat} (q : ℕ) (x : Hβ(K : B) q) :
    cohomologyFunTotal (DirectSum.of (Hβ(K : B)) q x) =
      DirectSum.of (fun j => ↥(Cohomology K B j)) q (cohomologyModelFun K B q x) := by
  change (DFinsupp.lsum ℕ (fun q => (DirectSum.lof K ℕ (fun j => ↥(Cohomology K B j)) q).comp
    (cohomologyModelFun K B q))) (DFinsupp.single q x) = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]
  change DirectSum.lof K ℕ (fun j => ↥(Cohomology K B j)) q (cohomologyModelFun K B q x) = _
  rw [DirectSum.lof_eq_of]

theorem cohomologyInvTotal_comp {B : TopCat} (y : DirectSum ℕ (Hβ(K : B))) :
    cohomologyInvTotal (cohomologyFunTotal y) = y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of q x =>
    rw [cohomologyFunTotal_of, cohomologyInvTotal_of, cohomologyModelInvFun_fun]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]

/-- Multiply a total cohomology class on `X` by the pullback of a degree-two class `l` on `B`
(degree `j ↦ j+2`). -/
noncomputable def cupIn {X B : TopCat} (p : X ⟶ B) (l : Hβ(K : B) 2) :
    DirectSum ℕ (Hβ(K : X)) →ₗ[K] DirectSum ℕ (Hβ(K : X)) :=
  DirectSum.toModule K ℕ (DirectSum ℕ (Hβ(K : X))) fun j =>
    (DirectSum.lof K ℕ (Hβ(K : X)) (j + 2)).comp
      (TopCat.singularCup X K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 j (j + 2)
        (by omega) ((TopCat.singularCohomologyMap p 2).hom l))

theorem cupIn_of {X B : TopCat} (p : X ⟶ B) (l : Hβ(K : B) 2) (j : ℕ) (x : Hβ(K : X) j) :
    cupIn p l (DirectSum.of (Hβ(K : X)) j x) =
      DirectSum.of (Hβ(K : X)) (j + 2)
        (TopCat.singularCup X K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          2 j (j + 2) (by omega) ((TopCat.singularCohomologyMap p 2).hom l) x) := by
  change (DFinsupp.lsum ℕ (fun j => (DirectSum.lof K ℕ (Hβ(K : X)) (j + 2)).comp
    (TopCat.singularCup X K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 j (j + 2)
      (by omega) ((TopCat.singularCohomologyMap p 2).hom l)))) (DFinsupp.single j x) = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]
  change DirectSum.lof K ℕ (Hβ(K : X)) (j + 2)
    (TopCat.singularCup X K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 j (j + 2)
      (by omega) ((TopCat.singularCohomologyMap p 2).hom l) x) = _
  rw [DirectSum.lof_eq_of]

/-- The effect of a degree-two class `l` on `B` on a total cohomology class of `B`
read through the inverse comparison: component `q` goes to component `q+2` by `l ⌣ ·`. -/
noncomputable def cupL {B : TopCat} (l : Hβ(K : B) 2) :
    DirectSum ℕ (fun j => ↥(Cohomology K B j)) →ₗ[K] DirectSum ℕ (Hβ(K : B)) :=
  DirectSum.toModule K ℕ (DirectSum ℕ (Hβ(K : B))) fun q =>
    (DirectSum.lof K ℕ (Hβ(K : B)) (q + 2)).comp
      (((TopCat.singularCup B K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom q 2 (q + 2)
        (by omega)).flip l).comp (cohomologyModelInvFun K B q))

theorem cupL_of {B : TopCat} (l : Hβ(K : B) 2) (q : ℕ) (y : ↥(Cohomology K B q)) :
    cupL l (DirectSum.of (fun j => ↥(Cohomology K B j)) q y) =
      DirectSum.of (Hβ(K : B)) (q + 2)
        (TopCat.singularCup B K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          q 2 (q + 2) (by omega) (cohomologyModelInvFun K B q y) l) := by
  change (DFinsupp.lsum ℕ (fun q => (DirectSum.lof K ℕ (Hβ(K : B)) (q + 2)).comp
    (((TopCat.singularCup B K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom q 2 (q + 2)
      (by omega)).flip l).comp (cohomologyModelInvFun K B q)))) (DFinsupp.single q y) = _
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_single]
  change DirectSum.lof K ℕ (Hβ(K : B)) (q + 2)
    (((TopCat.singularCup B K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom q 2 (q + 2)
      (by omega)).flip l) (cohomologyModelInvFun K B q y)) = _
  rw [LinearMap.flip_apply, DirectSum.lof_eq_of]

end P2

section P2Main

variable {K : Type} [Field K]

/-- The virtual pushforward is homogeneous: a pure class in degree `q` contributes only in
degree `b - (v - q)` (and only when `q ≤ v` and `v - q ≤ b`). -/
theorem virtualBorelPushforward_of {X : TopCat} {B : Type} [TopologicalSpace B]
    [T2Space B] (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z : Homology K X v)
    (q : ℕ) (x : Hβ(K : X) q) :
    virtualBorelPushforward K b v orientation p z (DirectSum.of (Hβ(K : X)) q x) =
      if h : q ≤ v ∧ v - q ≤ b then
        DirectSum.of (fun k => ↥(Cohomology K (TopCat.of B) k)) (b - (v - q))
          (poincareDual K b B orientation (v - q) h.2
            (homologyMap K (v - q) p
              ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                q (v - q) v (Nat.add_sub_of_le h.1) x).hom z)))
      else 0 := by
  rw [virtualBorelPushforward]
  by_cases hx : x = 0
  · subst hx
    have hsupp : (DirectSum.of (β := Hβ(K : X)) q (0 : Hβ(K : X) q)).support = ∅ := by
      simp
    rw [hsupp, Finset.sum_empty]
    split_ifs with h
    · have hzero : homologyMap K (v - q) p
          ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
            q (v - q) v (Nat.add_sub_of_le h.1) 0).hom z) = 0 := by simp
      rw [hzero, poincareDual_zero]
      simp
    · rfl
  · have hsupp : (DirectSum.of (β := Hβ(K : X)) q x).support = {q} :=
      DirectSum.support_of (β := Hβ(K : X)) q x hx
    rw [hsupp]
    simp only [Finset.sum_singleton, DirectSum.of_eq_same]

/-- Homology of the compact `b`-manifold `B` in degree `k > b` vanishes. -/
theorem homology_eq_zero_of_gt {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B] {k : ℕ} (hk : b < k)
    (y : Homology K (TopCat.of B) k) : y = 0 := by
  have hz := TauCeti.isZero_singularHomology_of_compactSpace (M := B) (E := Fin b → ℝ) (Λ := K)
    (N := ModuleCat.of K K) (n := b) (by simp) (k := k) hk
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact Subsingleton.elim y 0

/-- Cohomology of the compact `b`-manifold `B` in degree `k > b` vanishes. -/
theorem cohomology_eq_zero_of_gt {B : Type} [TopologicalSpace B] [T2Space B]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B] {k : ℕ} (hk : b < k)
    (x : Hβ(K : TopCat.of B) k) : x = 0 := by
  have hpd : ∀ V : ModuleCat.{0} K, HasProjectiveDimensionLE V 1 := fun V => inferInstance
  have hz := TauCeti.isZero_singularCohomology_of_compactSpace (M := B) (E := Fin b → ℝ) (k := K)
    (R := ModuleCat.of K K) (N := ModuleCat.of K K) (n := b) (by simp) (m := k) hk
  haveI := ModuleCat.subsingleton_of_isZero hz
  exact Subsingleton.elim x 0

/-- The cap product does not change when the degree equation is transported. -/
theorem singularCap_cast {X : TopCat} {p q n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : p + q = n₁)
    (hn₂ : p + q = n₂) (α : Hβ(K : X) p) (z : Homology K X n₁) :
    ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p q n₂ hn₂
        α).hom (cast (congrArg (fun i => (Homology K X i : Type)) h) z)) =
      ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p q n₁ hn₁
        α).hom z) := by
  subst h
  rfl

/-- The model comparison in general degrees: capping a class of degree `p` with a class of
degree `q` along `h : p + q = n` agrees with the standard cap of its forward comparison. -/
theorem singularCap_model_comparison_gen {Y : TopCat} {p q n : ℕ} (h : p + q = n)
    (α : Hβ(K : Y) p) (z : Homology K Y n) :
    ((Y.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p q n h α).hom z) =
      standardCapCohomologyLinear K Y p q (cohomologyModelFun K Y p α)
        (cast (congrArg (fun i => (Homology K Y i : Type)) h.symm) z) := by
  rw [← singularCap_cast (K := K) (X := Y) (p := p) (q := q) h.symm h rfl α z]
  exact singularCapCohomologyModelComparison_bettiHcCochainIso K Y p q α
    (cast (congrArg (fun i => (Homology K Y i : Type)) h.symm) z)

/-- The cap product does not change when the cohomology degree is transported. -/
theorem singularCap_cohom_cast {X : TopCat} {p₁ p₂ q n : ℕ} (h : p₁ = p₂) (hn₁ : p₁ + q = n)
    (hn₂ : p₂ + q = n) (α : Hβ(K : X) p₁) (z : Homology K X n) :
    ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p₁ q n hn₁
        α).hom z) =
      ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p₂ q n hn₂
        (h ▸ α)).hom z) := by
  subst h
  rfl

/-- Transporting along an equality and back is the identity. -/
theorem cast_symm_cast {α : Type*} {β : α → Type*} {i j : α} (h : i = j) (x : β j) :
    h ▸ (h.symm ▸ x) = x := by
  subst h
  rfl

/-- `DirectSum.of` transports along degree equalities. -/
theorem directSum_of_cast {β : ℕ → Type*} [∀ i, AddCommMonoid (β i)] {i j : ℕ} (h : i = j)
    (x : β i) : DirectSum.of β j (h ▸ x) = DirectSum.of β i x := by
  subst h
  rfl

/-- P1 in the Poincare-dual form: for a degree-two class `a` on the compact oriented manifold `B`
and a homology class `y` of degree `2 + q`, applying the inverse comparison to the Poincare dual
of the standard cap of `e a` with `y` is the cup of the inverse comparison of `y`'s Poincare dual
with `a`. -/
theorem eInv_poincareDual_cup_eq (b : ℕ) {B : Type} [TopologicalSpace B]
    [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (a : Hβ(K : TopCat.of B) 2)
    (q : ℕ) (hq : 2 + q ≤ b) (y : Homology K (TopCat.of B) (2 + q)) :
    (show b - q = (b - (2 + q)) + 2 from by omega) ▸
      (cohomologyModelInvFun K (TopCat.of B) (b - q)
        (poincareDual K b B o q (by omega)
          (standardCapCohomologyLinear K (TopCat.of B) 2 q (cohomologyModelFun K (TopCat.of B) 2 a) y)))
      = (TopCat.of B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          (b - (2 + q)) 2 ((b - (2 + q)) + 2) rfl
          (cohomologyModelInvFun K (TopCat.of B) (b - (2 + q)) (poincareDual K b B o (2 + q) hq y)) a := by
  have hcast : b - q = (b - (2 + q)) + 2 := by omega
  set X : Hβ(K : TopCat.of B) ((b - (2 + q)) + 2) :=
    (TopCat.of B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
      (b - (2 + q)) 2 ((b - (2 + q)) + 2) rfl
      (cohomologyModelInvFun K (TopCat.of B) (b - (2 + q))
        (poincareDual K b B o (2 + q) hq y)) a with hX_def
  have hfund := tauCap_cup_poincareDual_fundamental K b B o a q hq y
  have hA : (b - q) + q = b := by omega
  have hX1 : ((TopCat.of B).singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        (b - q) q b hA (hcast.symm ▸ X)).hom (coefficientFundamentalClass K b B o) =
      ((TopCat.of B).singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        ((b - (2 + q)) + 2) q b (by omega) X).hom (coefficientFundamentalClass K b B o) :=
    (singularCap_cohom_cast (K := K) (X := TopCat.of B) (p₁ := (b - (2 + q)) + 2) (p₂ := b - q)
      (q := q) (n := b) hcast.symm (by omega) hA X (coefficientFundamentalClass K b B o)).symm
  have hPD : cohomologyModelFun K (TopCat.of B) (b - q) (hcast.symm ▸ X) =
      poincareDual K b B o q (by omega)
        (standardCapCohomologyLinear K (TopCat.of B) 2 q (cohomologyModelFun K (TopCat.of B) 2 a) y) := by
    refine (poincareDualExistsUnique K b B o q (by omega) _).unique ?_
      (poincareDual_spec K b B o q (by omega) _)
    have h1 := singularCap_model_comparison_gen (K := K) (Y := TopCat.of B) (p := b - q) (q := q)
      (n := b) hA (hcast.symm ▸ X) (coefficientFundamentalClass K b B o)
    have hgoal : standardCapCohomologyLinear K (TopCat.of B) (b - q) q
        (cohomologyModelFun K (TopCat.of B) (b - q) (hcast.symm ▸ X))
        (cast (congrArg (fun i => (Homology K (TopCat.of B) i : Type)) hA.symm)
          (coefficientFundamentalClass K b B o)) =
        standardCapCohomologyLinear K (TopCat.of B) 2 q (cohomologyModelFun K (TopCat.of B) 2 a) y := by
      rw [← h1, hX1]
      exact hfund
    exact hgoal
  have hinv := congrArg (cohomologyModelInvFun K (TopCat.of B) (b - q)) hPD
  rw [cohomologyModelInvFun_fun] at hinv
  rw [← hinv]
  exact cast_symm_cast (β := fun i => Hβ(K : TopCat.of B) i) hcast X

/-- PD-form P1 with the `b - n` / `(b - n) + 2` bracketing, where `n = 2 + q`. -/
theorem eInv_poincareDual_cup_eq_nat (b : ℕ) {B : Type} [TopologicalSpace B]
    [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b) (a : Hβ(K : TopCat.of B) 2)
    (n q : ℕ) (hn : 2 + q = n) (hq : n ≤ b) (y : Homology K (TopCat.of B) n) :
    (show b - q = (b - n) + 2 from by omega) ▸
      (cohomologyModelInvFun K (TopCat.of B) (b - q)
        (poincareDual K b B o q (by omega)
          (standardCapCohomologyLinear K (TopCat.of B) 2 q
            (cohomologyModelFun K (TopCat.of B) 2 a)
            (cast (congrArg (fun j => (Homology K (TopCat.of B) j : Type)) hn.symm) y))))
      = (TopCat.of B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          (b - n) 2 ((b - n) + 2) rfl
          (cohomologyModelInvFun K (TopCat.of B) (b - n) (poincareDual K b B o n hq y)) a := by
  subst hn
  exact eInv_poincareDual_cup_eq b o a q (by omega) y

/-- P2: the virtual pushforward is linear over the cohomology of the base, for multiplication
by the pullback of a degree-two class `l`. -/
theorem virtualBorelPushforward_cup_degree_two {X : TopCat} {B : Type} [TopologicalSpace B]
    [T2Space B] (b v : ℕ) [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (orientation : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (z : Homology K X v)
    (l : Hβ(K : TopCat.of B) 2) (α : DirectSum ℕ (Hβ(K : X))) :
    cohomologyInvTotal (virtualBorelPushforward K b v orientation p z (cupIn p l α)) =
      cupL l (virtualBorelPushforward K b v orientation p z α) := by
  classical
  induction α using DirectSum.induction_on with
  | zero =>
    obtain ⟨L, hL⟩ := virtualBorelPushforward_linear K b v orientation p z
    rw [map_zero, ← hL]
    simp only [map_zero]
  | add x y hx hy =>
    rw [map_add, virtualBorelPushforward_add, virtualBorelPushforward_add, map_add, map_add,
      hx, hy]
  | of i x =>
    rw [cupIn_of]
    simp only [virtualBorelPushforward_of]
    -- the graded-commutativity unit law for the left unitor
    have hμ : (β_ (𝟙_ (ModuleCat K)) (𝟙_ (ModuleCat K))).hom ≫
        (λ_ (𝟙_ (ModuleCat K))).hom = (λ_ (𝟙_ (ModuleCat K))).hom := by
      rw [show (λ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal]
      rw [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact unitors_equal
    set y : Hβ(K : X) (i + 2) :=
      TopCat.singularCup X K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        2 i (i + 2) (by omega) ((TopCat.singularCohomologyMap p 2).hom l) x with hy_def
    -- graded commutativity: `x ⌣ p^*l = y`
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit (X := X) K
      (μ := (λ_ (𝟙_ (ModuleCat K))).hom) hμ (p := 2) (q := i) (n := i + 2) (by omega)
      ((TopCat.singularCohomologyMap p 2).hom l) x
    have hsign : ((-1 : ℤ) ^ (2 * i)) = 1 := by
      rw [pow_mul]; norm_num
    rw [hsign, one_zsmul] at hcomm
    have hcommρ : X.singularCup K (λ_ (𝟙_ (ModuleCat K))).inv (ρ_ (𝟙_ (ModuleCat K))).hom
        i 2 (i + 2) (by omega) x ((TopCat.singularCohomologyMap p 2).hom l) =
        X.singularCup K (λ_ (𝟙_ (ModuleCat K))).inv (ρ_ (𝟙_ (ModuleCat K))).hom
          2 i (i + 2) (by omega) ((TopCat.singularCohomologyMap p 2).hom l) x := by
      rw [show (λ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal] at hcomm
      exact hcomm
    by_cases hvi : i ≤ v
    · by_cases hvi' : v - i ≤ b
      · rw [dif_pos (show i ≤ v ∧ v - i ≤ b from ⟨hvi, hvi'⟩)]
        by_cases h2 : i + 2 ≤ v
        · have h2b : v - (i + 2) ≤ b := by omega
          rw [dif_pos (show i + 2 ≤ v ∧ v - (i + 2) ≤ b from ⟨h2, h2b⟩), cohomologyInvTotal_of,
            cupL_of]
          have hq : 2 + (v - (i + 2)) = v - i := by omega
          -- associativity: capping with `p^*l ⌣ x` is capping with x then with p^*l
          have hassoc := congrArg (fun φ => φ.hom z)
            (TopCat.singularCap_assoc (X := X) (k := K) (p := i) (q := 2)
              (r := v - (i + 2)) (m := v - i) (n := v) (Nat.add_sub_of_le hvi) hq x
              ((TopCat.singularCohomologyMap p 2).hom l))
          have hcap : ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                (i + 2) (v - (i + 2)) v (by omega) y).hom z) =
              ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                2 (v - (i + 2)) (v - i) hq ((TopCat.singularCohomologyMap p 2).hom l)).hom
                ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  i (v - i) v (Nat.add_sub_of_le hvi) x).hom z)) := by
            rw [hy_def]
            simp only [show (λ_ (ModuleCat.of K K)).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal,
              show (λ_ (ModuleCat.of K K)).inv = (λ_ (𝟙_ (ModuleCat K))).inv from rfl]
            rw [← hcommρ, ← hassoc]
            rfl
          set w : Homology K (TopCat.of B) (v - i) :=
            homologyMap K (v - i) p
              ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                i (v - i) v (Nat.add_sub_of_le hvi) x).hom z) with hw_def
          have hpull := homologyMap_singularCap_pullback (K := K) (X := X) (B := TopCat.of B) p
            hq l ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                i (v - i) v (Nat.add_sub_of_le hvi) x).hom z)
          have hcmp := singularCap_model_comparison_gen (K := K) (Y := TopCat.of B) (p := 2)
            (q := v - (i + 2)) (n := v - i) hq l w
          have hval : standardCapCohomologyLinear K (TopCat.of B) 2 (v - (i + 2))
              (cohomologyModelFun K (TopCat.of B) 2 l)
              (cast (congrArg (fun j => (Homology K (TopCat.of B) j : Type)) hq.symm) w) =
              homologyMap K (v - (i + 2)) p
                ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  (i + 2) (v - (i + 2)) v (by omega) y).hom z) := by
            rw [← hcmp, hcap]
            exact hpull.symm
          have hP1 := eInv_poincareDual_cup_eq_nat b orientation l (v - i) (v - (i + 2)) hq
            (by omega) w
          rw [hval] at hP1
          rw [← hP1]
          exact (directSum_of_cast (β := Hβ(K : TopCat.of B)) (i := b - (v - (i + 2)))
            (j := (b - (v - i)) + 2) (by omega) _).symm
        · -- `i + 2 > v`: the right side lives above the top degree
          rw [dif_neg (fun h : i + 2 ≤ v ∧ v - (i + 2) ≤ b => h2 h.1), map_zero, cupL_of]
          have hdeg : b < (b - (v - i)) + 2 := by omega
          have hzero : TopCat.singularCup (TopCat.of B) K (λ_ (ModuleCat.of K K)).inv
              (λ_ (ModuleCat.of K K)).hom (b - (v - i)) 2 ((b - (v - i)) + 2) (by omega)
              (cohomologyModelInvFun K (TopCat.of B) (b - (v - i))
                (poincareDual K b B orientation (v - i) hvi'
                  (homologyMap K (v - i) p
                    ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                      i (v - i) v (Nat.add_sub_of_le hvi) x).hom z)))) l = 0 :=
            cohomology_eq_zero_of_gt (K := K) b hdeg _
          rw [hzero, map_zero]
      · -- `v - i > b`
        rw [dif_neg (fun h : i ≤ v ∧ v - i ≤ b => hvi' h.2), map_zero]
        by_cases hcond : i + 2 ≤ v ∧ v - (i + 2) ≤ b
        · rw [dif_pos hcond, cohomologyInvTotal_of]
          have hq : 2 + (v - (i + 2)) = v - i := by omega
          have hassoc := congrArg (fun φ => φ.hom z)
            (TopCat.singularCap_assoc (X := X) (k := K) (p := i) (q := 2)
              (r := v - (i + 2)) (m := v - i) (n := v) (Nat.add_sub_of_le hvi) hq x
              ((TopCat.singularCohomologyMap p 2).hom l))
          have hzero : homologyMap K (v - (i + 2)) p
              ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                (i + 2) (v - (i + 2)) v (by omega) y).hom z) = 0 := by
            have hcap : ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  (i + 2) (v - (i + 2)) v (by omega) y).hom z) =
                ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  2 (v - (i + 2)) (v - i) hq ((TopCat.singularCohomologyMap p 2).hom l)).hom
                  ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                    i (v - i) v (Nat.add_sub_of_le hvi) x).hom z)) := by
              rw [hy_def]
              simp only [show (λ_ (ModuleCat.of K K)).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal,
                show (λ_ (ModuleCat.of K K)).inv = (λ_ (𝟙_ (ModuleCat K))).inv from rfl]
              rw [← hcommρ, ← hassoc]
              rfl
            rw [hcap]
            have hpull := homologyMap_singularCap_pullback (K := K) (X := X) (B := TopCat.of B) p
              hq l ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  i (v - i) v (Nat.add_sub_of_le hvi) x).hom z)
            rw [hpull]
            have hw : homologyMap K (v - i) p
                ((X.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                  i (v - i) v (Nat.add_sub_of_le hvi) x).hom z) = 0 :=
              homology_eq_zero_of_gt (K := K) b (by have hv : b < v - i := Nat.lt_of_not_ge hvi'; omega) _
            rw [hw, map_zero]
          rw [hzero, poincareDual_zero, map_zero]
          simp
        · rw [dif_neg hcond, map_zero]
    · -- `i > v`
      rw [dif_neg (fun h : i ≤ v ∧ v - i ≤ b => hvi h.1), map_zero]
      rw [dif_neg (fun h : i + 2 ≤ v ∧ v - (i + 2) ≤ b => hvi (by omega)), map_zero]

end P2Main

end HodgeAtoms
