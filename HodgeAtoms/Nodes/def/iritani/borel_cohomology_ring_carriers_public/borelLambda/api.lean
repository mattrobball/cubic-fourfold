module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.RingTheory.Flat.CategoryTheory
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import TauCeti.Topology.ComplexProjectiveSpace.Inclusion

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup



end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



end BorelRing

section BorelRingApplications

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



/-- The degree-2 equivariant parameter `λ` is central in `BorelCohomologyRing Y R`. -/
theorem borelLambda_comm (R : Type) [CommRing R] (x : BorelCohomologyRing Y R) :
    borelLambda Y R * x = x * borelLambda Y R := by
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of R R) Y k : Type)
  have hcast : ∀ {p q n : ℕ} (h : p + q = n) (a : A p) (b : A q),
      GradedMonoid.mk (A := A) n
        ((borelApproximation Y n).singularCup R (λ_ _).inv (λ_ _).hom p q n h
          ((borelStabilityEquiv (ModuleCat.of R R) Y p n (by omega)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y q n (by omega)).symm b)) =
      GradedMonoid.mk (A := A) (p + q) (borelCup R Y p q a b) := by
    intro p q n h a b; subst h; rw [borelCup_apply R Y p q a b]
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | of q b =>
    obtain ⟨lam, hlam⟩ : ∃ lam : A 2, borelLambda Y R = DirectSum.of A 2 lam := ⟨_, rfl⟩
    rw [hlam, DirectSum.of_mul_of, DirectSum.of_mul_of]
    have hcomm :
        (borelApproximation Y (2 + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
            (λ_ (ModuleCat.of R R)).hom 2 q (2 + q) rfl
            ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b) =
          (borelApproximation Y (2 + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
            (λ_ (ModuleCat.of R R)).hom q 2 (2 + q) (Nat.add_comm q 2)
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b)
            ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam) := by
      have h := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} R)
        (borelApproximation Y (2 + q)) R
        (μ := (λ_ (𝟙_ (ModuleCat.{0} R))).hom)
        (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
          Category.comp_id])
        (p := 2) (q := q) (n := 2 + q) rfl
        ((borelStabilityEquiv (ModuleCat.of R R) Y 2 (2 + q) (Nat.le_add_right 2 q)).symm lam)
        ((borelStabilityEquiv (ModuleCat.of R R) Y q (2 + q) (Nat.le_add_left q 2)).symm b)
      have hsign : (-1 : ℤ) ^ (2 * q) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hsign, one_zsmul] at h
      exact h.symm
    have hmk : GradedMonoid.mk (A := A) (2 + q) (borelCup R Y 2 q lam b) =
        GradedMonoid.mk (A := A) (q + 2) (borelCup R Y q 2 b lam) := by
      rw [borelCup_apply R Y 2 q lam b]
      exact (congrArg (GradedMonoid.mk (A := A) (2 + q)) hcomm).trans
        (hcast (Nat.add_comm q 2) b lam)
    have hof : ∀ (x y : GradedMonoid A), x = y → DirectSum.of A x.1 x.2 = DirectSum.of A y.1 y.2 := by
      rintro x _ rfl; rfl
    exact hof ⟨2 + q, borelCup R Y 2 q lam b⟩ ⟨q + 2, borelCup R Y q 2 b lam⟩ hmk

/-- For a trivial `ℂˣ`-space `Y`, multiplying the ordinary-to-Borel pullback of a degree-`q`
class `b` by `(borelLambda Y ℂ)^m` equals the degree-`k` class on the `k`-th finite Borel
approximation obtained by cupping the `m`-th cup power of the pullback of `weightOneChernClass k`
with the pullback of `b` along the finite-model projection, where `k = 2 * m + q`. -/
theorem borelLambda_pow_mul_ordinary
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (q m k : ℕ) (hk : 2 * m + q = k)
    (b : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    let B := borelApproximation Y k
    let lambda : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Y k)) 2).hom (weightOneChernClass k)
    let phi : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelProjection Y htriv k) q).hom b
    let lambdaPower := (singularCohomologyCupPower B lambda).val m
    let expected := B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * m) q k hk lambdaPower phi
    ordinaryToBorelCohomology Y htriv
        (DirectSum.of (fun d => ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) d : Type)) q b) *
      (borelLambda Y ℂ) ^ m =
    DirectSum.of (fun d => (borelCohomology (ModuleCat.of ℂ ℂ) Y d : Type)) k expected := by
  subst hk
  dsimp only
  let A : ℕ → Type := fun d => (borelCohomology (ModuleCat.of ℂ ℂ) Y d : Type)
  let lamOf : ∀ n : ℕ, (borelApproximation Y n).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2 := fun n =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection Y n)) 2).hom (weightOneChernClass n)
  let phiOf : ∀ n : ℕ, (borelApproximation Y n).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) q := fun n =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelProjection Y htriv n) q).hom b
  -- Step 1: Identify `borelLambda Y ℂ` with `DirectSum.of A 2 (lamOf 2)`.
  have hlam2 : borelLambda Y ℂ = DirectSum.of A 2 (lamOf 2) := by
    let P2 : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    let := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2)
    let := weightOneLineBundle_holomorphic 2
    let c1Z := (cochainModelComparison ℤ P2 2).hom
      (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2) (weightOneLineBundle 2).Fiber)
    have hw2 : weightOneChernClass 2 =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P2).1 2).hom.hom
          (((singularCoefficientChange (Int.castRingHom ℂ) P2).1.2 2).hom
            ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ P2).1 2).inv.hom c1Z)) := by
      have h1 := (complexCoefficientCupMultiplicative P2).1 2 c1Z
      rw [weightOneChernClass_def 2]
      unfold complexIntegralClass
      have hrat : (rationalToComplexBettiCoefficients P2).val.2.1 2 =
          (singularCoefficientChange (algebraMap ℚ ℂ) P2).1.2 2 :=
        (rationalToComplexBettiCoefficients P2).property.2.1 2
      change (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P2).1 2).hom.hom
        (((rationalToComplexBettiCoefficients P2).val.2.1 2).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ P2).1 2).inv.hom
            ((integralCoefficientMap P2 2).hom c1Z))) = _
      rw [hrat]
      exact h1
    change DirectSum.of A 2 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom _) =
      DirectSum.of A 2 (lamOf 2)
    dsimp only [lamOf]
    rw [hw2]
  -- Step 2: Compatibility of finite model inclusions with projections.
  have hinc_id : ∀ n : ℕ, finiteModelInclusion Y n n le_rfl = 𝟙 _ := by
    intro n
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelInclusion Y n n le_rfl (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ e y
    rw [finiteModelInclusion_mk]
    congr 1
    apply Subtype.ext
    ext i
    change Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE le_rfl) e.val i = e.val i
    rw [Function.ExtendByZero.continuousLinearMap_apply]
    have hi : i = Fin.castLE (le_rfl : n + 1 ≤ n + 1) i := rfl
    conv_lhs => rw [hi]
    exact Function.Injective.extend_apply (Fin.castLE_injective _) e.val 0 i
  have hinc_comp : ∀ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c),
      finiteModelInclusion Y a b hab ≫ finiteModelInclusion Y b c hbc =
        finiteModelInclusion Y a c (hab.trans hbc) := by
    intro a b c hab hbc
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelInclusion Y b c hbc
        (finiteModelInclusion Y a b hab (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y a c (hab.trans hbc) (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk, finiteModelInclusion_mk, finiteModelInclusion_mk]
    congr 1
    apply Subtype.ext
    ext i
    change Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (Nat.add_le_add_right hbc 1))
        (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (Nat.add_le_add_right hab 1)) e.val) i =
      Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (Nat.add_le_add_right (hab.trans hbc) 1)) e.val i
    by_cases hi : i.val < a + 1
    · let i0 : Fin (a + 1) := ⟨i.val, hi⟩
      have h1 : i = Fin.castLE (Nat.add_le_add_right hbc 1)
          (Fin.castLE (Nat.add_le_add_right hab 1) i0) := Fin.ext rfl
      have h2 : i = Fin.castLE (Nat.add_le_add_right (hab.trans hbc) 1) i0 := Fin.ext rfl
      conv_lhs => rw [h1]
      rw [Function.ExtendByZero.continuousLinearMap_apply, Function.ExtendByZero.continuousLinearMap_apply,
        Function.Injective.extend_apply (Fin.castLE_injective _),
        Function.Injective.extend_apply (Fin.castLE_injective _)]
      conv_rhs => rw [h2]
      rw [Function.ExtendByZero.continuousLinearMap_apply,
        Function.Injective.extend_apply (Fin.castLE_injective _)]
    · have hnot2 : ¬ ∃ j : Fin (a + 1), Fin.castLE (Nat.add_le_add_right (hab.trans hbc) 1) j = i := by
        rintro ⟨j, rfl⟩; exact hi j.isLt
      conv_rhs => rw [Function.ExtendByZero.continuousLinearMap_apply, Function.extend_apply' _ _ _ hnot2]
      by_cases hi2 : i.val < b + 1
      · let i1 : Fin (b + 1) := ⟨i.val, hi2⟩
        have h1 : i = Fin.castLE (Nat.add_le_add_right hbc 1) i1 := Fin.ext rfl
        rw [h1, Function.ExtendByZero.continuousLinearMap_apply,
          Function.Injective.extend_apply (Fin.castLE_injective _),
          Function.ExtendByZero.continuousLinearMap_apply]
        have hnot1 : ¬ ∃ j : Fin (a + 1), Fin.castLE (Nat.add_le_add_right hab 1) j = i1 := by
          rintro ⟨j, hj⟩
          have : j.val = i.val := congrArg Fin.val hj
          omega
        exact Function.extend_apply' _ _ _ hnot1
      · have hnot1 : ¬ ∃ j : Fin (b + 1), Fin.castLE (Nat.add_le_add_right hbc 1) j = i := by
          rintro ⟨j, rfl⟩; exact hi2 j.isLt
        rw [Function.ExtendByZero.continuousLinearMap_apply]
        exact Function.extend_apply' _ _ _ hnot1
  have hinc_proj_succ : ∀ n : ℕ,
      finiteModelInclusion Y n (n + 1) (Nat.le_succ n) ≫
          TopCat.ofHom (finiteModelProjectiveProjection Y (n + 1)) =
        TopCat.ofHom (finiteModelProjectiveProjection Y n) ≫
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion n) := by
    intro n
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjectiveProjection Y (n + 1)
        (finiteModelInclusion Y n (n + 1) (Nat.le_succ n) (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      TauCeti.ComplexProjectiveSpace.inclusion n
        (finiteModelProjectiveProjection Y n (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk]
    dsimp only [finiteModelProjectiveProjection, ContinuousMap.coe_mk]
    change TauCeti.ComplexProjectiveSpace.mk (n + 1) _ =
      TauCeti.ComplexProjectiveSpace.inclusion n (TauCeti.ComplexProjectiveSpace.mk n _)
    rw [TauCeti.ComplexProjectiveSpace.inclusion_mk]
    congr 1
    apply Subtype.ext
    rw [TauCeti.ComplexProjectiveSpace.coe_sphereInclusion,
      TauCeti.coe_normalizeToSphere_apply, TauCeti.coe_normalizeToSphere_apply,
      NormedSpace.normalize, NormedSpace.normalize]
    let v1 : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 e.val
    let L := LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb (Nat.le_succ (n + 1)))
    have hv2 : WithLp.toLp 2 (Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) e.val) = L v1 := by
      ext j
      by_cases hj : j.val < n + 1
      · let j0 : Fin (n + 1) := ⟨j.val, hj⟩
        have hj' : j = Fin.castLE (Nat.le_succ (n + 1)) j0 := Fin.ext rfl
        rw [hj']
        change Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE _) e.val (Fin.castLE _ j0) =
          (L v1).ofLp (Fin.castLE _ j0)
        rw [Function.ExtendByZero.continuousLinearMap_apply,
          Function.Injective.extend_apply (Fin.castLE_injective _),
          EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE]
      · have hnot : ¬ ∃ i : Fin (n + 1), Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1) i = j := by
          rintro ⟨i, rfl⟩; exact hj i.isLt
        change Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE _) e.val j = (L v1).ofLp j
        rw [Function.ExtendByZero.continuousLinearMap_apply, Function.extend_apply' _ _ _ hnot,
          EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le (Nat.le_succ (n + 1)) v1 (by omega)]
        rfl
    change ‖WithLp.toLp 2 (Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) e.val)‖⁻¹ •
        WithLp.toLp 2 (Function.ExtendByZero.continuousLinearMap ℂ ℂ
          (Fin.castLE (Nat.add_le_add_right (Nat.le_succ n) 1)) e.val) =
      L (‖v1‖⁻¹ • v1)
    rw [hv2, L.norm_map]
    exact (LinearMap.map_smul_of_tower L.toLinearMap (‖v1‖⁻¹ : ℝ) v1).symm
  have hlam_pull : ∀ (a b : ℕ) (hab : a ≤ b),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y a b hab) 2).hom (lamOf b) = lamOf a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      rw [hinc_id a, TopCat.singularCohomologyMap_id]
      rfl
    | succ c hac ih =>
      rw [← hinc_comp a c (c + 1) hac (Nat.le_succ c), TopCat.singularCohomologyMap_comp]
      change (TopCat.singularCohomologyMap (finiteModelInclusion Y a c hac) 2).hom
        ((TopCat.singularCohomologyMap (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2).hom
          (lamOf (c + 1))) = lamOf a
      have hstep : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2).hom
          (lamOf (c + 1)) = lamOf c := by
        dsimp only [lamOf]
        change ((TopCat.singularCohomologyMap (TopCat.ofHom (finiteModelProjectiveProjection Y (c + 1))) 2 ≫
          TopCat.singularCohomologyMap (finiteModelInclusion Y c (c + 1) (Nat.le_succ c)) 2)).hom
          (weightOneChernClass (c + 1)) = _
        rw [← TopCat.singularCohomologyMap_comp]
        have hps := hinc_proj_succ c
        change (TopCat.singularCohomologyMap
          (finiteModelInclusion Y c (c + 1) (Nat.le_succ c) ≫
            TopCat.ofHom (finiteModelProjectiveProjection Y (c + 1))) 2).hom
          (weightOneChernClass (c + 1)) = _
        rw [hps, TopCat.singularCohomologyMap_comp]
        change (TopCat.singularCohomologyMap (TopCat.ofHom (finiteModelProjectiveProjection Y c)) 2).hom
          ((TopCat.singularCohomologyMap (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion c)) 2).hom
            (weightOneChernClass (c + 1))) = _
        rw [weightOneChernClass_pullback_succ c]
      rw [hstep]
      exact ih
  have hcupPow_pull : ∀ (a b j : ℕ) (hab : a ≤ b),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y a b hab) (2 * j)).hom
        ((singularCohomologyCupPower (borelApproximation Y b) (lamOf b)).val j) =
      (singularCohomologyCupPower (borelApproximation Y a) (lamOf a)).val j := by
    intro a b j hab
    induction j with
    | zero =>
      rw [(singularCohomologyCupPower (borelApproximation Y b) (lamOf b)).property.1,
        (singularCohomologyCupPower (borelApproximation Y a) (lamOf a)).property.1]
      have h0 := TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ)
        (finiteModelInclusion Y a b hab)
      rw [TopCat.singularCohomologyZeroOne_def, TopCat.singularCohomologyZeroOne_def] at h0
      exact h0
    | succ j ih =>
      rw [(singularCohomologyCupPower (borelApproximation Y b) (lamOf b)).property.2.1 j,
        (singularCohomologyCupPower (borelApproximation Y a) (lamOf a)).property.2.1 j,
        ← TopCat.singularCup_naturality]
      exact congrArg₂
        (fun x y => (borelApproximation Y a).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * j) 2 (2 * (j + 1)) (by ring) x y)
        ih (hlam_pull a b hab)
  have hphi_pull : ∀ (n₁ n₂ : ℕ) (hle : n₁ ≤ n₂),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y n₁ n₂ hle) q).hom (phiOf n₂) = phiOf n₁ := by
    intro n₁ n₂ hle
    have hcomp : finiteModelInclusion Y n₁ n₂ hle ≫ finiteModelProjection Y htriv n₂ =
        finiteModelProjection Y htriv n₁ := by
      ext x
      refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
      change (finiteModelProjection Y htriv n₂)
          (finiteModelInclusion Y n₁ n₂ hle (TauCeti.BalancedProduct.mk ℂˣ e y)) =
        (finiteModelProjection Y htriv n₁) (TauCeti.BalancedProduct.mk ℂˣ e y)
      rw [finiteModelInclusion_mk]
      change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _ (Quotient.mk _ _) =
        TauCeti.MulAction.orbitRelQuotientLift Prod.snd _ (Quotient.mk _ _)
      rw [TauCeti.MulAction.orbitRelQuotientLift_mk, TauCeti.MulAction.orbitRelQuotientLift_mk]
    dsimp only [phiOf]
    change ((TopCat.singularCohomologyMap (finiteModelProjection Y htriv n₂) q ≫
      TopCat.singularCohomologyMap (finiteModelInclusion Y n₁ n₂ hle) q)).hom b = _
    rw [← TopCat.singularCohomologyMap_comp, hcomp]
  -- Step 3: Identify `(borelLambda Y ℂ)^j` with the `j`-th cup power on stage `2 * j`.
  have hpow : ∀ j : ℕ, (borelLambda Y ℂ) ^ j =
      DirectSum.of A (2 * j) ((singularCohomologyCupPower (borelApproximation Y (2 * j))
        (lamOf (2 * j))).val j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      change DirectSum.of A 0 (GradedMonoid.GOne.one (A := A)) = _
      rw [borelCohomologyGRing_one ℂ Y, TopCat.singularCohomologyZeroOne_def,
        (singularCohomologyCupPower (borelApproximation Y 0) (lamOf 0)).property.1]
      rfl
    | succ j ih =>
      rw [pow_succ, ih, hlam2]
      refine (DirectSum.of_mul_of (A := A) _ _).trans ?_
      refine (congrArg (DirectSum.of A (2 * j + 2))
        (borelCup_apply ℂ Y (2 * j) 2 _ _)).trans ?_
      have hsymm1 : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * j) (2 * j + 2)
          (Nat.le_add_right _ _)).symm
          ((singularCohomologyCupPower (borelApproximation Y (2 * j)) (lamOf (2 * j))).val j) =
          (singularCohomologyCupPower (borelApproximation Y (2 * j + 2)) (lamOf (2 * j + 2))).val j := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * j) (2 * j + 2) (Nat.le_add_right _ _)).injective
        refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * j) (2 * j + 2)
          (Nat.le_add_right _ _)).apply_symm_apply _).trans ?_
        exact (hcupPow_pull (2 * j) (2 * j + 2) j (Nat.le_add_right _ _)).symm.trans
          (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y (2 * j) (2 * j + 2) _ _).symm
      have hsymm2 : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 * j + 2)
          (Nat.le_add_left _ _)).symm (lamOf 2) = lamOf (2 * j + 2) := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 * j + 2) (Nat.le_add_left _ _)).injective
        refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 (2 * j + 2)
          (Nat.le_add_left _ _)).apply_symm_apply _).trans ?_
        exact (hlam_pull 2 (2 * j + 2) (Nat.le_add_left _ _)).symm.trans
          (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y 2 (2 * j + 2) _ _).symm
      rw [hsymm1, hsymm2]
      exact congrArg (DirectSum.of A (2 * (j + 1)))
        ((singularCohomologyCupPower (borelApproximation Y (2 * (j + 1)))
          (lamOf (2 * (j + 1)))).property.2.1 j).symm
  -- Step 4: Commute `(borelLambda Y ℂ)^m` to the left and compute the Borel cup product.
  have hcomm : ∀ j : ℕ,
      ordinaryToBorelCohomology Y htriv
          (DirectSum.of (fun d => ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) d : Type)) q b) *
        (borelLambda Y ℂ) ^ j =
      (borelLambda Y ℂ) ^ j *
        ordinaryToBorelCohomology Y htriv
          (DirectSum.of (fun d => ((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) d : Type)) q b) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', ← mul_assoc, ← borelLambda_comm Y ℂ, mul_assoc, ih, ← mul_assoc]
  rw [hcomm m, hpow m, ordinaryToBorelCohomology_apply_of]
  refine (DirectSum.of_mul_of (A := A) _ _).trans ?_
  refine (congrArg (DirectSum.of A (2 * m + q))
    (borelCup_apply ℂ Y (2 * m) q _ _)).trans ?_
  have hsymm1 : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * m) (2 * m + q)
      (Nat.le_add_right _ _)).symm
      ((singularCohomologyCupPower (borelApproximation Y (2 * m)) (lamOf (2 * m))).val m) =
      (singularCohomologyCupPower (borelApproximation Y (2 * m + q)) (lamOf (2 * m + q))).val m := by
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * m) (2 * m + q) (Nat.le_add_right _ _)).injective
    refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y (2 * m) (2 * m + q)
      (Nat.le_add_right _ _)).apply_symm_apply _).trans ?_
    exact (hcupPow_pull (2 * m) (2 * m + q) m (Nat.le_add_right _ _)).symm.trans
      (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y (2 * m) (2 * m + q) _ _).symm
  have hsymm2 : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y q (2 * m + q)
      (Nat.le_add_left _ _)).symm (phiOf q) = phiOf (2 * m + q) := by
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y q (2 * m + q) (Nat.le_add_left _ _)).injective
    refine ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y q (2 * m + q)
      (Nat.le_add_left _ _)).apply_symm_apply _).trans ?_
    exact (hphi_pull q (2 * m + q) (Nat.le_add_left _ _)).symm.trans
      (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) Y q (2 * m + q) _ _).symm
  rw [hsymm1, hsymm2]








/-- Defining equation for the degree-two component of `borelLambda Y ℂ`: it is the
pullback of `weightOneChernClass 2` along the finite-model projective projection. -/
theorem borelLambda_component_two_eq :
    DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        (borelLambda Y ℂ) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        (weightOneChernClass 2) := by
  let P2 : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
  let := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2)
  let := weightOneLineBundle_holomorphic 2
  let c1Z := (cochainModelComparison ℤ P2 2).hom
    (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2) (weightOneLineBundle 2).Fiber)
  have hw2 : weightOneChernClass 2 =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P2).1 2).hom.hom
        (((singularCoefficientChange (Int.castRingHom ℂ) P2).1.2 2).hom
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ P2).1 2).inv.hom c1Z)) := by
    have h1 := (complexCoefficientCupMultiplicative P2).1 2 c1Z
    rw [weightOneChernClass_def 2]
    unfold complexIntegralClass
    have hrat : (rationalToComplexBettiCoefficients P2).val.2.1 2 =
        (singularCoefficientChange (algebraMap ℚ ℂ) P2).1.2 2 :=
      (rationalToComplexBettiCoefficients P2).property.2.1 2
    change (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P2).1 2).hom.hom
      (((rationalToComplexBettiCoefficients P2).val.2.1 2).hom
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ P2).1 2).inv.hom
          ((integralCoefficientMap P2 2).hom c1Z))) = _
    rw [hrat]
    exact h1
  have hlam2 : borelLambda Y ℂ =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        (weightOneChernClass 2)) := by
    change DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom _) =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2).hom
        (weightOneChernClass 2))
    rw [hw2]
  rw [hlam2]
  exact DirectSum.component.lof_self ℂ 2 _


end BorelRingApplications

end HodgeAtoms
