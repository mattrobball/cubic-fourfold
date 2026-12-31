module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_surjective
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_injective

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Hq(" Y ")" => OrdinaryCohomologyRing Y ℚ

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
    [ContinuousSMul (Bool → ℂˣ) Y]
    (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)
    [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (TopCat.of Y) j : Type)]

/-- The finite Borel product formula and scalar extension from rational
singular cohomology identify the parameter and ordinary pullbacks in the
homogeneous localization. -/
theorem trivialTorusBorelRationalCoordinates_existsUnique :
    ∃! e : torusBorelCohomology Bool Y →ₐ[ℂ] (A ⊗[ℚ] Hq(Y)),
      (∀ p : MvPolynomial Bool ℂ,
        e (torusBorelParameterHom Bool Y p).val =
          (algebraMap (MvPolynomial Bool ℂ) A p) ⊗ₜ[ℚ] (1 : Hq(Y))) ∧
      ∀ a : Hq(Y), ∃! ha : torusBorelCohomology Bool Y,
        (∀ n, ha.val n =
          ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
            (DirectSum.map (rationalToComplexCohomology (TopCat.of Y)) a)) ∧
        e ha = (1 : A) ⊗ₜ[ℚ] a := by
  classical
  have hm_bij : Function.Bijective (trivialTorusBorelTensorMapC Y htrivial) :=
    ⟨tensorMapC_injective Y htrivial, tensorMapC_surjective Y htrivial⟩
  set fA : MvPolynomial Bool ℂ →ₐ[ℚ] (HomogeneousParameterLocalization ℂ) :=
    IsScalarTower.toAlgHom ℚ (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) with hfA
  set φQ : (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) →ₐ[ℚ]
      (HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft).comp fA)
      Algebra.TensorProduct.includeRight
      (fun p a => by
        show ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ⊗ₜ[ℚ]
            (1 : OrdinaryCohomologyRing Y ℚ)) *
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℚ] a) =
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℚ] a) *
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ⊗ₜ[ℚ]
              (1 : OrdinaryCohomologyRing Y ℚ))
        simp [Algebra.TensorProduct.tmul_mul_tmul]) with hφQ
  have φQ_tmul : ∀ (p : MvPolynomial Bool ℂ) (a : OrdinaryCohomologyRing Y ℚ),
      φQ (p ⊗ₜ[ℚ] a) =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ⊗ₜ[ℚ] a := by
    intro p a
    rw [hφQ, Algebra.TensorProduct.lift_tmul]
    simp [hfA, Algebra.TensorProduct.tmul_mul_tmul]
  set φC : (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) →ₐ[ℂ]
      (HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
    { toFun := φQ
      map_zero' := φQ.map_zero
      map_one' := φQ.map_one
      map_add' := φQ.map_add
      map_mul' := φQ.map_mul
      commutes' := by
        intro c
        show φQ (algebraMap ℂ _ c) = algebraMap ℂ _ c
        rw [Algebra.TensorProduct.algebraMap_apply, φQ_tmul,
          Algebra.TensorProduct.algebraMap_apply]
        congr 1 } with hφC
  have φC_tmul : ∀ (p : MvPolynomial Bool ℂ) (a : OrdinaryCohomologyRing Y ℚ),
      φC (p ⊗ₜ[ℚ] a) =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ⊗ₜ[ℚ] a := by
    intro p a
    show φQ (p ⊗ₜ[ℚ] a) = _
    exact φQ_tmul p a
  set e : torusBorelCohomology Bool Y →ₐ[ℂ]
      (HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :=
    φC.comp (AlgEquiv.ofBijective (trivialTorusBorelTensorMapC Y htrivial) hm_bij).symm.toAlgHom
    with he_def
  have he : ∀ t : MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ,
      e (trivialTorusBorelTensorMapC Y htrivial t) = φC t := by
    intro t
    show φC ((AlgEquiv.ofBijective (trivialTorusBorelTensorMapC Y htrivial) hm_bij).symm
      (trivialTorusBorelTensorMapC Y htrivial t)) = φC t
    congr 1
    exact AlgEquiv.symm_apply_apply _ t
  have hcomp_ord : ∀ (a : OrdinaryCohomologyRing Y ℚ) (n : ℕ),
      (ordinaryToBorelAlgHom Y htrivial a).val n =
        ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
          (DirectSum.map (rationalToComplexCohomology (TopCat.of Y)) a) :=
    fun a n => ordinaryToBorelAlgHom_val Y htrivial a n
  have hord_eq : ∀ (ha : torusBorelCohomology Bool Y) (a : OrdinaryCohomologyRing Y ℚ),
      (∀ n, ha.val n =
        ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
          (DirectSum.map (rationalToComplexCohomology (TopCat.of Y)) a)) →
      ha = ordinaryToBorelAlgHom Y htrivial a := by
    intro ha a hcomp
    apply Subtype.ext
    funext n
    rw [hcomp n, hcomp_ord a n]
  have hparam_e : ∀ p : MvPolynomial Bool ℂ,
      e (torusBorelParameterHom Bool Y p).val =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) ⊗ₜ[ℚ] 1 := by
    intro p
    have h1 : (torusBorelParameterHom Bool Y p).val =
        trivialTorusBorelTensorMapC Y htrivial (p ⊗ₜ[ℚ] 1) := by
      rw [trivialTorusBorelTensorMapC_tmul, map_one, mul_one]
    rw [h1, he, φC_tmul]
  have he_ord : ∀ a : OrdinaryCohomologyRing Y ℚ,
      e (ordinaryToBorelAlgHom Y htrivial a) = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℚ] a := by
    intro a
    have h1 : ordinaryToBorelAlgHom Y htrivial a =
        trivialTorusBorelTensorMapC Y htrivial (1 ⊗ₜ[ℚ] a) := by
      rw [trivialTorusBorelTensorMapC_tmul, map_one, Subalgebra.coe_one, one_mul]
    rw [h1, he, φC_tmul, map_one]
  refine ⟨e, ⟨hparam_e, fun a => ⟨ordinaryToBorelAlgHom Y htrivial a,
    ⟨hcomp_ord a, he_ord a⟩, fun ha hha => hord_eq ha a hha.1⟩⟩, ?_⟩
  intro e' he'
  obtain ⟨hp', ho'⟩ := he'
  ext x
  obtain ⟨t, rfl⟩ := hm_bij.2 x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p a =>
    obtain ⟨ha', ⟨hcomp', he'⟩, _⟩ := ho' a
    have hord' : e' (ordinaryToBorelAlgHom Y htrivial a) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℚ] a := by
      have h1 : ha' = ordinaryToBorelAlgHom Y htrivial a := hord_eq ha' a hcomp'
      rw [← h1]
      exact he'
    rw [trivialTorusBorelTensorMapC_tmul, map_mul, map_mul, hp' p, hparam_e p,
      hord', he_ord a]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Put the actual rank-two Borel classes of the trivial action in localized
rational Künneth coordinates, extending the coefficient field to ℂ. -/
@[blueprint "trivial_torus_borel_rational_coordinates"]
def trivialTorusBorelRationalCoordinates :
    torusBorelCohomology Bool Y →ₐ[ℂ] (A ⊗[ℚ] Hq(Y)) :=
  (trivialTorusBorelRationalCoordinates_existsUnique Y htrivial).exists.choose

/-- The coordinate map sends the actual Borel parameter classes to their scalar
polynomials and sends pullback of a rational ordinary class to its pure tensor. -/
theorem trivialTorusBorelRationalCoordinates_spec :
    (∀ p : MvPolynomial Bool ℂ,
      trivialTorusBorelRationalCoordinates Y htrivial (torusBorelParameterHom Bool Y p).val =
        (algebraMap (MvPolynomial Bool ℂ) A p) ⊗ₜ[ℚ] (1 : Hq(Y))) ∧
    ∀ a : Hq(Y), ∃! ha : torusBorelCohomology Bool Y,
      (∀ n, ha.val n =
        ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
          (DirectSum.map (rationalToComplexCohomology (TopCat.of Y)) a)) ∧
      trivialTorusBorelRationalCoordinates Y htrivial ha = (1 : A) ⊗ₜ[ℚ] a :=
  (trivialTorusBorelRationalCoordinates_existsUnique Y htrivial).exists.choose_spec

end HodgeAtoms
