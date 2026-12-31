module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.ordinary_maps
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  [ContinuousSMul (Bool → ℂˣ) Y]
  (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)
  [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (TopCat.of Y) j : Type)]

/-- The monomial `X_true^i * X_false^j` in the rank-two polynomial ring. -/
def monomialB (i j : ℕ) : MvPolynomial Bool ℂ :=
  (MvPolynomial.X true) ^ i * (MvPolynomial.X false) ^ j

/-- The monomial `X_true^i * X_false^j` is the product of the variable powers. -/
theorem monomialB_eq (i j : ℕ) :
    monomialB i j = (MvPolynomial.X true) ^ i * (MvPolynomial.X false) ^ j := by
  rfl

/-- The `i`-th coordinate character class of the rank-two torus. -/
abbrev charB (i : Bool) : torusBorelCohomology Bool Y :=
  torusBorelCharacterClass Bool Y (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i)
    (continuous_apply i)

theorem pow_of_two_cupPower {X : TopCat} (κ : stageCoh X 2) (j : ℕ) :
    (DirectSum.of (fun t => stageCoh X t) 2 κ) ^ j =
      DirectSum.of (fun t => stageCoh X t) (2 * j)
        ((singularCohomologyCupPower X (K := ℂ) κ).1 j) :=
  ((singularCohomologyCupPower X (K := ℂ) κ).2.2.2.1 j).symm

theorem of_cast_stageCoh {X : TopCat} {m₁ m₂ : ℕ} (h : m₁ = m₂) (γ : stageCoh X m₂) :
    DirectSum.of (fun t => stageCoh X t) m₁ (cast (congrArg (stageCoh X) h.symm) γ) =
      DirectSum.of (fun t => stageCoh X t) m₂ γ := by
  subst h
  rfl

theorem of_cast_ratCoh {m₁ m₂ : ℕ} (h : m₁ = m₂) (α : ratCoh (TopCat.of Y) m₂) :
    DirectSum.of (fun t => ratCoh (TopCat.of Y) t) m₁
        (cast (congrArg (ratCoh (TopCat.of Y)) h.symm) α) =
      DirectSum.of (fun t => ratCoh (TopCat.of Y) t) m₂ α := by
  subst h
  rfl

theorem ratComplex_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (α : ratCoh (TopCat.of Y) d₁) :
    rationalToComplexCohomology (TopCat.of Y) d₂
        (cast (congrArg (ratCoh (TopCat.of Y)) h) α) =
      cast (congrArg (stageCoh (TopCat.of Y)) h)
        (rationalToComplexCohomology (TopCat.of Y) d₁ α) := by
  subst h
  rfl

/-- Cup product at a summed target equals the cast of the cup product at the
sum of the degrees. -/
theorem singularCup_target_cast {X : TopCat} {a b k : ℕ} (h' : a + b = k)
    (x : stageCoh X a) (y : stageCoh X b) :
    X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a b k h' x y =
      cast (congrArg (stageCoh X) h')
        (X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a b
          (a + b) rfl x y) := by
  subst h'
  rfl

/-- Cup product with a cast left factor is the cast of the cup product. -/
theorem cast_singularCup_left {X : TopCat} {a a' b t : ℕ} (ha : a = a')
    (x : stageCoh X a) (y : stageCoh X b) (h₁ : a' + b = t) (h₂ : a + b = a' + b)
    (h₃ : a + b = a + b) :
    X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a' b t h₁
        (cast (congrArg (stageCoh X) ha) x) y =
      cast (congrArg (stageCoh X) (h₂.trans h₁))
        (X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a b
          (a + b) h₃ x y) := by
  subst ha
  subst h₁
  rfl

/-- Cast of the zero class is zero. -/
theorem cast_zero_stageCoh {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    cast (congrArg (stageCoh (TopCat.of Y)) h) (0 : stageCoh (TopCat.of Y) d₁) = 0 := by
  subst h
  rfl

/-- Casts compose along equalities of degrees. -/
theorem cast_cast_stageCoh {X : TopCat} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (x : stageCoh X a) :
    cast (congrArg (stageCoh X) h₂) (cast (congrArg (stageCoh X) h₁) x) =
      cast (congrArg (stageCoh X) (h₁.trans h₂)) x := by
  subst h₁
  subst h₂
  rfl

theorem characterClass_pow_val_eq (i : Bool) (j n : ℕ) :
    ((charB Y i) ^ j).val n =
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) (2 * j)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) (2 * j)).hom
          ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
            (K := ℂ) (weightOneChernClass n)).1 j)) := by
  have hdeg : (charB Y i).val n =
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) 2
        (((charB Y i).val n) 2) := by
    ext k
    by_cases hk : k = 2
    · subst hk
      rw [DirectSum.of_eq_same]
    · have hmem := torusBorelCharacterClass_mem_degree Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
      have hz := (torusBorelDegree_mem_iff Bool Y).mp hmem n k (by exact_mod_cast hk)
      rw [hz, DirectSum.of_eq_of_ne _ _ _ hk]
  have hcomp := torusBorelCharacterClass_eval_component Y i n
  have hpow : ((charB Y i) ^ j).val n = ((charB Y i).val n) ^ j := by
    simp only [Subalgebra.coe_pow, Pi.pow_apply]
  rw [hpow, hdeg, pow_of_two_cupPower, cupPower_map, hcomp]

theorem ordinaryToBorel_val_of (d n : ℕ) (α : ratCoh (TopCat.of Y) d) :
    (ordinaryToBorelAlgHom Y htrivial
        (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)).val n =
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) d
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) d).hom
          (rationalToComplexCohomology (TopCat.of Y) d α)) := by
  rw [ordinaryToBorelAlgHom_val]
  have hmap : DirectSum.map (rationalToComplexCohomology (TopCat.of Y))
        (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) =
      DirectSum.of (fun t => stageCoh (TopCat.of Y) t) d
        (rationalToComplexCohomology (TopCat.of Y) d α) :=
    DirectSum.map_of _ _ _
  rw [hmap]
  ext k
  rw [Stack.ordinaryCohomologyPullback_apply]
  by_cases hk : k = d
  · subst hk
    rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ hk, map_zero, DirectSum.of_eq_of_ne _ _ _ hk]

/-- Powers of a character class are central in Borel cohomology. -/
theorem charB_pow_central (i : Bool) (j : ℕ) (x : torusBorelCohomology Bool Y) :
    x * (charB Y i) ^ j = (charB Y i) ^ j * x :=
  (Commute.pow_right
    (torusBorelCharacterClass_central Bool Y
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i) x) j).eq

theorem tensorMapC_val_eq (i j d n : ℕ) (α : ratCoh (TopCat.of Y) d) :
    (trivialTorusBorelTensorMapC Y htrivial
        (monomialB i j ⊗ₜ[ℚ] DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)).val n =
      (DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) d
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) d).hom
            (rationalToComplexCohomology (TopCat.of Y) d α)) *
        DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) (2 * j)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y false n)) (2 * j)).hom
            ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
              (K := ℂ) (weightOneChernClass n)).1 j))) *
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) (2 * i)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y true n)) (2 * i)).hom
          ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
            (K := ℂ) (weightOneChernClass n)).1 i)) := by
  have hparam : (torusBorelParameterHom Bool Y (monomialB i j)).val =
      (charB Y true) ^ i * (charB Y false) ^ j := by
    show (torusBorelParameterHom Bool Y
        ((MvPolynomial.X true) ^ i * (MvPolynomial.X false) ^ j)).val = _
    rw [map_mul, map_pow, map_pow]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    have hXt : (torusBorelParameterHom Bool Y (MvPolynomial.X true)).val =
        charB Y true :=
      congrArg Subtype.val (torusBorelParameterHom_X Bool Y true)
    have hXf : (torusBorelParameterHom Bool Y (MvPolynomial.X false)).val =
        charB Y false :=
      congrArg Subtype.val (torusBorelParameterHom_X Bool Y false)
    rw [hXt, hXf]
  have cF : Commute (ordinaryToBorelAlgHom Y htrivial
        (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)) ((charB Y false) ^ j) :=
    Commute.pow_right (torusBorelCharacterClass_central Bool Y _ _
      (ordinaryToBorelAlgHom Y htrivial
        (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α))) j
  have cT : ∀ x : torusBorelCohomology Bool Y, Commute x ((charB Y true) ^ i) :=
    fun x => Commute.pow_right (torusBorelCharacterClass_central Bool Y _ _ x) i
  have hborel : trivialTorusBorelTensorMapC Y htrivial
        (monomialB i j ⊗ₜ[ℚ] DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) =
      (ordinaryToBorelAlgHom Y htrivial
          (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) * (charB Y false) ^ j) *
        (charB Y true) ^ i := by
    rw [trivialTorusBorelTensorMapC_tmul, hparam]
    calc ((charB Y true) ^ i * (charB Y false) ^ j) *
          ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)
        = (charB Y true) ^ i * ((charB Y false) ^ j *
            ordinaryToBorelAlgHom Y htrivial
              (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)) := mul_assoc _ _ _
      _ = (charB Y true) ^ i * (ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) *
            (charB Y false) ^ j) := by rw [cF.symm.eq]
      _ = ((charB Y true) ^ i * ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)) *
            (charB Y false) ^ j := (mul_assoc _ _ _).symm
      _ = (ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) *
            (charB Y true) ^ i) * (charB Y false) ^ j := by rw [(cT _).symm.eq]
      _ = ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) *
            ((charB Y true) ^ i * (charB Y false) ^ j) := mul_assoc _ _ _
      _ = ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) *
            ((charB Y false) ^ j * (charB Y true) ^ i) := by rw [(cT _).symm.eq]
      _ = (ordinaryToBorelAlgHom Y htrivial
            (DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α) *
            (charB Y false) ^ j) * (charB Y true) ^ i := (mul_assoc _ _ _).symm
  have hval := congrArg (fun z : torusBorelCohomology Bool Y => z.val n) hborel
  simp only [Subalgebra.coe_mul, Pi.mul_apply] at hval
  rw [hval, ordinaryToBorel_val_of, characterClass_pow_val_eq, characterClass_pow_val_eq]

theorem tensorMapC_component {n k : ℕ} (p : stageIndex n k)
    (α : ratCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) :
    ((trivialTorusBorelTensorMapC Y htrivial
        (monomialB p.1.1 p.1.2 ⊗ₜ[ℚ]
          DirectSum.of (fun t => ratCoh (TopCat.of Y) t) (k - 2 * p.1.1 - 2 * p.1.2)
            α)).val n) k =
      stageKunnethEquiv Y htrivial n k
        (DirectSum.of (fun q : stageIndex n k =>
          stageCoh (TopCat.of Y) (k - 2 * q.1.1 - 2 * q.1.2)) p
          (rationalToComplexCohomology (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2) α)) := by
  rw [tensorMapC_val_eq, stageKunnethEquiv_of]

/-- A degree component of a product of two homogeneous classes. -/
theorem of_mul_component {W : TopCat} {a b k : ℕ} (x : stageCoh W a) (y : stageCoh W b) :
    ((DirectSum.of (fun t => stageCoh W t) a x *
      DirectSum.of (fun t => stageCoh W t) b y) k) =
    if h : a + b = k then
      cast (congrArg (stageCoh W) h)
        (W.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a b
          (a + b) rfl x y)
    else 0 := by
  have hmul : DirectSum.of (fun t => stageCoh W t) a x *
        DirectSum.of (fun t => stageCoh W t) b y =
      DirectSum.of (fun t => stageCoh W t) (a + b)
        (W.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom a b
          (a + b) rfl x y) :=
    TopCat.of_mul_of_singularCohomology (k := ℂ) W x y
  by_cases h : a + b = k
  · rw [dif_pos h, hmul]
    subst h
    rw [DirectSum.of_eq_same]
    rfl
  · rw [dif_neg h, hmul, DirectSum.of_eq_of_ne _ _ _ (by omega : k ≠ a + b)]

theorem tensorMapC_component_tot (i j d n k : ℕ) (α : ratCoh (TopCat.of Y) d) :
    ((trivialTorusBorelTensorMapC Y htrivial
        (monomialB i j ⊗ₜ[ℚ] DirectSum.of (fun t => ratCoh (TopCat.of Y) t) d α)).val n) k =
      if h : 2 * i + 2 * j + d = k ∧ i ≤ n ∧ j ≤ n then
        stageKunnethEquiv Y htrivial n k
          (DirectSum.of (fun q : stageIndex n k =>
            stageCoh (TopCat.of Y) (k - 2 * q.1.1 - 2 * q.1.2))
            ⟨(i, j), h.2.1, h.2.2, by omega⟩
            (cast (congrArg (stageCoh (TopCat.of Y)) (by omega : d = k - 2 * i - 2 * j))
              (rationalToComplexCohomology (TopCat.of Y) d α)))
      else 0 := by
  by_cases hsum : 2 * i + 2 * j + d = k
  · by_cases hi : i ≤ n
    · by_cases hj : j ≤ n
      · have hcond : 2 * i + 2 * j + d = k ∧ i ≤ n ∧ j ≤ n := ⟨hsum, hi, hj⟩
        have hd : d = k - 2 * i - 2 * j := by omega
        rw [dif_pos hcond, tensorMapC_val_eq,
          of_mul_three_component (show d + 2 * j + 2 * i = k by omega),
          stageKunnethEquiv_of,
          of_mul_three_component (show (k - 2 * i - 2 * j) + 2 * j + 2 * i = k by omega),
          cast_singularCohomologyMap (stageProjY Y htrivial n) hd,
          singularCup_target_cast (show d + 2 * j + 2 * i = k by omega),
          singularCup_target_cast (show (k - 2 * i - 2 * j) + 2 * j + 2 * i = k by omega),
          cast_singularCup_left hd _ _
            (show (k - 2 * i - 2 * j) + 2 * j = (k - 2 * i - 2 * j) + 2 * j from rfl)
            (show d + 2 * j = (k - 2 * i - 2 * j) + 2 * j by omega)
            (show d + 2 * j = d + 2 * j from rfl),
          cast_singularCup_left (show d + 2 * j = (k - 2 * i - 2 * j) + 2 * j by omega) _ _
            (show (k - 2 * i - 2 * j) + 2 * j + 2 * i =
              (k - 2 * i - 2 * j) + 2 * j + 2 * i from rfl)
            (show d + 2 * j + 2 * i = (k - 2 * i - 2 * j) + 2 * j + 2 * i by omega)
            (show d + 2 * j + 2 * i = d + 2 * j + 2 * i from rfl),
          cast_cast_stageCoh
            (show d + 2 * j + 2 * i = (k - 2 * i - 2 * j) + 2 * j + 2 * i by omega)
            (show (k - 2 * i - 2 * j) + 2 * j + 2 * i = k by omega)]
      · rw [dif_neg (fun h => hj h.2.2), tensorMapC_val_eq,
          weightOneChernClass_cupPower_eq_zero (show n < j by omega)]
        simp
    · rw [dif_neg (fun h => hi h.2.1), tensorMapC_val_eq,
        weightOneChernClass_cupPower_eq_zero (show n < i by omega)]
      simp
  · rw [dif_neg (fun h => hsum h.1), tensorMapC_val_eq]
    have hmul : DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) d
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) d).hom
            (rationalToComplexCohomology (TopCat.of Y) d α)) *
        DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) (2 * j)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y false n)) (2 * j)).hom
            ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
              (K := ℂ) (weightOneChernClass n)).1 j)) =
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) (d + 2 * j)
        ((torusBorelApproximation Bool Y n).singularCup ℂ
          (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom d (2 * j)
          (d + 2 * j) rfl
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) d).hom
            (rationalToComplexCohomology (TopCat.of Y) d α))
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y false n)) (2 * j)).hom
            ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
              (K := ℂ) (weightOneChernClass n)).1 j))) :=
      TopCat.of_mul_of_singularCohomology (k := ℂ) _ _ _
    rw [hmul, of_mul_component, dif_neg (fun h => hsum (by omega : 2 * i + 2 * j + d = k))]

/--cast of a scalar multiple is the scalar multiple of the cast. -/
theorem cast_smul_stageCoh {d₁ d₂ : ℕ} (h : d₁ = d₂) (c : ℂ)
    (x : stageCoh (TopCat.of Y) d₁) :
    cast (congrArg (stageCoh (TopCat.of Y)) h) (c • x) =
      c • cast (congrArg (stageCoh (TopCat.of Y)) h) x := by
  subst h
  rfl

/--cast of a sum is the sum of the casts. -/
theorem cast_add_stageCoh {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (x y : stageCoh (TopCat.of Y) d₁) :
    cast (congrArg (stageCoh (TopCat.of Y)) h) (x + y) =
      cast (congrArg (stageCoh (TopCat.of Y)) h) x +
        cast (congrArg (stageCoh (TopCat.of Y)) h) y := by
  subst h
  rfl

/-- The bilinear map sending `(c, α)` to `(c • monomial) ⊗ (homogeneous α)`. -/
def groupTermBilin (i j f : ℕ) :
    ℂ →ₗ[ℚ] ratCoh (TopCat.of Y) f →ₗ[ℚ]
      (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
  ((TensorProduct.mk ℚ _ _).compl₂ (DFinsupp.lsingle f)).comp
    (((LinearMap.lsmul ℂ (MvPolynomial Bool ℂ)).flip (monomialB i j)).restrictScalars ℚ)

/-- The grouped tensor term determined by a coefficient tensor `γ`. -/
def groupTerm (i j f : ℕ) (γ : ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f) :
    MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ :=
  TensorProduct.lift (groupTermBilin Y i j f) γ

theorem groupTerm_tmul (i j f : ℕ) (c : ℂ) (α : ratCoh (TopCat.of Y) f) :
    groupTerm Y i j f (c ⊗ₜ[ℚ] α) =
      (c • monomialB i j) ⊗ₜ[ℚ]
        DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f α := by
  rw [groupTerm, TensorProduct.lift.tmul]
  simp only [groupTermBilin, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearMap.restrictScalars_apply, LinearMap.flip_apply, LinearMap.lsmul_apply,
    TensorProduct.mk_apply, DFinsupp.lsingle_apply] <;> rfl

/-- The component of the tensor map on a grouped term is the corresponding
stage Künneth generator applied to the rational-to-complex image of the
coefficient tensor. -/
theorem groupTerm_component_tot (i j f n k : ℕ)
    (E : ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f ≃ₗ[ℂ] stageCoh (TopCat.of Y) f)
    (hE : ∀ α : ratCoh (TopCat.of Y) f,
      E ((1 : ℂ) ⊗ₜ[ℚ] α) = rationalToComplexCohomology (TopCat.of Y) f α)
    (γ : ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f) :
    ((trivialTorusBorelTensorMapC Y htrivial (groupTerm Y i j f γ)).val n) k =
      if h : 2 * i + 2 * j + f = k ∧ i ≤ n ∧ j ≤ n then
        stageKunnethEquiv Y htrivial n k
          (DirectSum.of (fun q : stageIndex n k =>
            stageCoh (TopCat.of Y) (k - 2 * q.1.1 - 2 * q.1.2))
            ⟨(i, j), h.2.1, h.2.2, by omega⟩
            (cast (congrArg (stageCoh (TopCat.of Y)) (by omega : f = k - 2 * i - 2 * j))
              (E γ)))
      else 0 := by
  induction γ using TensorProduct.induction_on with
  | zero =>
    by_cases hcond : 2 * i + 2 * j + f = k ∧ i ≤ n ∧ j ≤ n
    · rw [dif_pos hcond]
      simp only [groupTerm, map_zero, Subalgebra.coe_zero, Pi.zero_apply, DFinsupp.zero_apply]
      rw [cast_zero_stageCoh (Y := Y) (by omega : f = k - 2 * i - 2 * j),
        map_zero, map_zero]
    · rw [dif_neg hcond]
      simp [groupTerm]
  | tmul c α =>
    rw [groupTerm_tmul,
      show (c • monomialB i j) ⊗ₜ[ℚ]
          DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f α =
        c • (monomialB i j ⊗ₜ[ℚ]
          DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f α) from
        (TensorProduct.smul_tmul' c _ _).symm,
      AlgHom.map_smul_of_tower]
    have hcomp_smul : ∀ z : torusBorelCohomology Bool Y,
        ((c • z).val n) k = c • ((z.val n) k) := by
      intro z
      simp only [Subalgebra.coe_smul, Pi.smul_apply]
      rfl
    rw [hcomp_smul, tensorMapC_component_tot]
    by_cases hcond : 2 * i + 2 * j + f = k ∧ i ≤ n ∧ j ≤ n
    · rw [dif_pos hcond, dif_pos hcond]
      have hEsmul : E (c ⊗ₜ[ℚ] α) =
          c • rationalToComplexCohomology (TopCat.of Y) f α := by
        have h1 : c ⊗ₜ[ℚ] α = c • ((1 : ℂ) ⊗ₜ[ℚ] α) := by
          rw [TensorProduct.smul_tmul']
          simp
        rw [h1, map_smul, hE]
      rw [hEsmul, cast_smul_stageCoh (Y := Y) (by omega : f = k - 2 * i - 2 * j),
        DirectSum.of_smul, map_smul]
    · rw [dif_neg hcond, dif_neg hcond, smul_zero]
  | add γ₁ γ₂ ih₁ ih₂ =>
    have hgroup : groupTerm Y i j f (γ₁ + γ₂) =
        groupTerm Y i j f γ₁ + groupTerm Y i j f γ₂ := by
      simp [groupTerm]
    rw [hgroup]
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply]
    change ((trivialTorusBorelTensorMapC Y htrivial (groupTerm Y i j f γ₁)).val n) k +
        ((trivialTorusBorelTensorMapC Y htrivial (groupTerm Y i j f γ₂)).val n) k = _
    rw [ih₁, ih₂]
    by_cases hcond : 2 * i + 2 * j + f = k ∧ i ≤ n ∧ j ≤ n
    · rw [dif_pos hcond, dif_pos hcond, dif_pos hcond,
        cast_add_stageCoh (Y := Y) (by omega : f = k - 2 * i - 2 * j), map_add, map_add]
    · rw [dif_neg hcond, dif_neg hcond, dif_neg hcond, add_zero]

/-- The grouped term of the zero coefficient tensor is zero. -/
theorem groupTerm_zero (i j f : ℕ) : groupTerm Y i j f 0 = 0 :=
  map_zero (TensorProduct.lift (groupTermBilin Y i j f))

/-- The grouped term map preserves finite sums. -/
theorem groupTerm_sum {α : Type} (s : Finset α) (i j f : ℕ)
    (γs : α → ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f) :
    groupTerm Y i j f (∑ q ∈ s, γs q) = ∑ q ∈ s, groupTerm Y i j f (γs q) :=
  map_sum (TensorProduct.lift (groupTermBilin Y i j f)) γs s

end HodgeAtoms
