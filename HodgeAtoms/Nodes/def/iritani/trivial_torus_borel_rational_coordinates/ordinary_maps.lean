module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

instance (Z : Type) [TopologicalSpace Z] :
    Algebra ℚ (OrdinaryCohomologyRing Z ℂ) :=
  Algebra.compHom _ (algebraMap ℚ ℂ)

instance (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] :
    Algebra ℚ (torusBorelCohomology Bool Y) :=
  Algebra.compHom _ (algebraMap ℚ ℂ)

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  [ContinuousSMul (Bool → ℂˣ) Y]
  (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)

/-- Extension of scalars on total ordinary cohomology from rational to complex
coefficients. -/
def ordinaryRingComplexification :
    OrdinaryCohomologyRing Y ℚ →ₐ[ℚ] OrdinaryCohomologyRing Y ℂ where
  toFun := DirectSum.lmap (fun d => rationalToComplexLinear (TopCat.of Y) d)
  map_zero' := map_zero _
  map_one' := by
    have h1ℚ : (1 : OrdinaryCohomologyRing Y ℚ) =
        DirectSum.of _ 0 ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) :=
      (singularCohomologyCupAlgebra (TopCat.of Y) ℚ).2.1
    have h1ℂ : (1 : OrdinaryCohomologyRing Y ℂ) =
        DirectSum.of _ 0 ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) :=
      (singularCohomologyCupAlgebra (TopCat.of Y) ℂ).2.1
    rw [h1ℚ, h1ℂ, DirectSum.lmap_of, rationalToComplexLinear_one]
  map_mul' := by
    have hmulℚ : ∀ (p q : ℕ) (a : ratCoh (TopCat.of Y) p) (b : ratCoh (TopCat.of Y) q),
        (DirectSum.of _ p a * DirectSum.of _ q b : OrdinaryCohomologyRing Y ℚ) =
          DirectSum.of _ (p + q)
            ((TopCat.of Y).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
              (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl a b) :=
      fun p q a b => (singularCohomologyCupAlgebra (TopCat.of Y) ℚ).1 p q a b
    intro x y
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p a =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | of q b =>
        rw [hmulℚ, DirectSum.lmap_of, DirectSum.lmap_of, DirectSum.lmap_of,
          ordinaryCohomologyRing_of_mul_of Y rfl
            (rationalToComplexLinear (TopCat.of Y) p a)
            (rationalToComplexLinear (TopCat.of Y) q b),
          rationalToComplexLinear_cup]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, add_mul, hx₁, hx₂]
  map_add' := map_add _
  commutes' := by
    have halgℚ : ∀ q : ℚ, algebraMap ℚ (OrdinaryCohomologyRing Y ℚ) q =
        DirectSum.of _ 0 (q • ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ))))) :=
      fun q => (singularCohomologyCupAlgebra (TopCat.of Y) ℚ).2.2 q
    have halgℂ : ∀ q : ℚ, algebraMap ℚ (OrdinaryCohomologyRing Y ℂ) q =
        DirectSum.of _ 0 (q • ((TopCat.of Y).singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) |>.homologyπ 0
          ((TopCat.of Y).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))))) :=
      fun q => (singularCohomologyCupAlgebra (TopCat.of Y) ℂ).2.2 q
    intro q
    rw [halgℚ q, halgℂ q, DirectSum.lmap_of, map_smul, rationalToComplexLinear_one]

/-- The family of pullbacks of complexified rational ordinary classes along the
finite Borel projections. -/
def ordinaryBorelFamily (a : OrdinaryCohomologyRing Y ℚ) :
    ∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation Bool Y n) ℂ :=
  fun n => ordinaryCohomologyPullback ℂ
    (stageProjY Y htrivial n).hom (ordinaryRingComplexification Y a)

theorem ordinaryBorelFamily_mem (a : OrdinaryCohomologyRing Y ℚ) :
    ordinaryBorelFamily Y htrivial a ∈ torusBorelCohomology Bool Y := by
  rw [mem_torusBorelCohomology_iff]
  refine ⟨fun n m hnm => ?_, ?_⟩
  · show ordinaryCohomologyPullback ℂ (torusBorelInclusion Bool Y hnm).hom
        (ordinaryCohomologyPullback ℂ (stageProjY Y htrivial m).hom
          (ordinaryRingComplexification Y a)) =
      ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
        (ordinaryRingComplexification Y a)
    have hcomp : ∀ x : OrdinaryCohomologyRing (TopCat.of Y) ℂ,
        ordinaryCohomologyPullback ℂ
            (torusBorelInclusion Bool Y hnm ≫
              stageProjY Y htrivial m).hom x =
          ordinaryCohomologyPullback ℂ (torusBorelInclusion Bool Y hnm).hom
            (ordinaryCohomologyPullback ℂ
              (stageProjY Y htrivial m).hom x) := by
      intro x
      ext r
      rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply,
        Stack.ordinaryCohomologyPullback_apply, TopCat.singularCohomologyMap_comp]
      rfl
    rw [← hcomp, stageProjY_comp_inclusion Y htrivial hnm]
  · have hbound : ∀ a : OrdinaryCohomologyRing Y ℚ, ∃ N : ℕ, ∀ n k : ℕ, N < k →
        (ordinaryBorelFamily Y htrivial a n) k = 0 := by
      intro a
      induction a using DirectSum.induction_on with
      | zero =>
        refine ⟨0, fun n k _ => ?_⟩
        simp [ordinaryBorelFamily]
      | of d x =>
        refine ⟨d, fun n k hk => ?_⟩
        show (ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
          (ordinaryRingComplexification Y (DirectSum.of _ d x))) k = 0
        rw [Stack.ordinaryCohomologyPullback_apply]
        have h1 : (ordinaryRingComplexification Y (DirectSum.of _ d x)) k =
            DirectSum.of _ d (rationalToComplexLinear (TopCat.of Y) d x) k := by
          rw [show ordinaryRingComplexification Y (DirectSum.of _ d x) =
            DirectSum.of _ d (rationalToComplexLinear (TopCat.of Y) d x) from
            DirectSum.lmap_of _ _ _]
        rw [h1, DirectSum.of_eq_of_ne _ _ _ (by omega : k ≠ d), map_zero]
      | add x y hx hy =>
        obtain ⟨Nx, hNx⟩ := hx
        obtain ⟨Ny, hNy⟩ := hy
        refine ⟨max Nx Ny, fun n k hk => ?_⟩
        have hfamadd : ordinaryBorelFamily Y htrivial (x + y) n =
            ordinaryBorelFamily Y htrivial x n + ordinaryBorelFamily Y htrivial y n := by
          simp [ordinaryBorelFamily, map_add]
        rw [hfamadd, DirectSum.add_apply, hNx n k (by omega), hNy n k (by omega),
          add_zero]
    exact hbound a

/-- Let Y be a topological space with a trivial action of the rank-two torus
(C^x)^Bool. The Q-algebra homomorphism from the total rational ordinary
cohomology ring of Y to the product over all n of the total complex ordinary
cohomology rings of the finite Borel approximations, sending a rational class
to the family of pullbacks of its complexification along the finite-stage
projections. -/
def ordinaryBorelFamAlgHom :
    OrdinaryCohomologyRing Y ℚ →ₐ[ℚ]
      (∀ n : ℕ, OrdinaryCohomologyRing (torusBorelApproximation Bool Y n) ℂ) where
  toFun := ordinaryBorelFamily Y htrivial
  map_zero' := by
    funext n
    simp [ordinaryBorelFamily]
  map_one' := by
    funext n
    simp [ordinaryBorelFamily]
  map_mul' := by
    intro x y
    funext n
    simp [ordinaryBorelFamily, map_mul]
  map_add' := by
    intro x y
    funext n
    simp [ordinaryBorelFamily, map_add]
  commutes' := by
    intro q
    funext n
    simp only [ordinaryBorelFamily, Pi.algebraMap_apply, AlgHom.commutes]
    exact ((ordinaryCohomologyPullback ℂ
      (stageProjY Y htrivial n).hom).commutes (algebraMap ℚ ℂ q)).trans
      (IsScalarTower.algebraMap_apply ℚ ℂ
        (OrdinaryCohomologyRing (torusBorelApproximation Bool Y n) ℂ) q).symm

/-- Pullback of rational ordinary classes to torus-equivariant Borel cohomology
of a trivial action. -/
def ordinaryToBorelAlgHom :
    OrdinaryCohomologyRing Y ℚ →ₐ[ℚ] torusBorelCohomology Bool Y :=
  AlgHom.codRestrict (ordinaryBorelFamAlgHom Y htrivial)
    ((torusBorelCohomology Bool Y).restrictScalars ℚ)
    (fun a => ordinaryBorelFamily_mem Y htrivial a)

theorem ordinaryToBorelAlgHom_val (a : OrdinaryCohomologyRing Y ℚ) (n : ℕ) :
    (ordinaryToBorelAlgHom Y htrivial a).val n =
      ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
        (DirectSum.map (rationalToComplexCohomology (TopCat.of Y))
          a) := by
  show ordinaryCohomologyPullback ℂ (stageProjY Y htrivial n).hom
      (ordinaryRingComplexification Y a) = _
  congr 1
  calc ordinaryRingComplexification Y a =
        DirectSum.lmap (fun d => rationalToComplexLinear (TopCat.of Y) d) a := rfl
    _ = DirectSum.map (fun d => (rationalToComplexLinear (TopCat.of Y) d).toAddMonoidHom)
        a := DirectSum.lmap_eq_map _ _
    _ = DirectSum.map (rationalToComplexCohomology (TopCat.of Y)) a := by
        have hfam : (fun d => (rationalToComplexLinear (TopCat.of Y) d).toAddMonoidHom) =
            rationalToComplexCohomology (TopCat.of Y) := by
          funext d
          ext x
          exact rationalToComplexLinear_apply (TopCat.of Y) d x
        rw [hfam]

/-- Let Y be a topological space with a continuous action of the rank-two torus
(C^x)^Bool. The C-algebra homomorphism from the polynomial ring
`MvPolynomial Bool ℂ` to the torus-equivariant Borel cohomology of Y, sending
a polynomial p to the underlying element of `torusBorelParameterHom Bool Y p`;
it is the center inclusion composed with `torusBorelParameterHom`. -/
def torusBorelParameterAlgHom :
    MvPolynomial Bool ℂ →ₐ[ℂ] torusBorelCohomology Bool Y :=
  (Subalgebra.center ℂ (torusBorelCohomology Bool Y)).val.comp
    (torusBorelParameterHom Bool Y)

theorem torusBorelParameterAlgHom_apply (p : MvPolynomial Bool ℂ) :
    torusBorelParameterAlgHom Y p = (torusBorelParameterHom Bool Y p).val :=
  Subalgebra.val_apply _ _

/-- Let Y be a topological space with a continuous, trivial action of the
rank-two torus (C^x)^Bool. The `ℚ`-algebra homomorphism from the tensor
product over `ℚ` of `MvPolynomial Bool ℂ` with the total rational ordinary
cohomology ring of Y to the torus-equivariant Borel cohomology of Y, sending
p ⊗ a to the product of the equivariant parameter class of p with the
pullback of a. -/
def trivialTorusBorelTensorMap :
    (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) →ₐ[ℚ]
      torusBorelCohomology Bool Y :=
  Algebra.TensorProduct.lift (AlgHom.restrictScalars ℚ (torusBorelParameterAlgHom Y))
    (ordinaryToBorelAlgHom Y htrivial)
    (fun p a => by
      have hcent : (torusBorelParameterHom Bool Y p).val ∈
          Subalgebra.center ℂ (torusBorelCohomology Bool Y) :=
        (torusBorelParameterHom Bool Y p).property
      rw [Subalgebra.mem_center_iff] at hcent
      rw [AlgHom.restrictScalars_apply, torusBorelParameterAlgHom_apply]
      exact (hcent (ordinaryToBorelAlgHom Y htrivial a)).symm)

/-- Multiplication of polynomial parameters with pulled-back rational classes,
as a `ℂ`-algebra homomorphism from the tensor product. -/
def trivialTorusBorelTensorMapC :
    (MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) →ₐ[ℂ]
      torusBorelCohomology Bool Y where
  toFun := trivialTorusBorelTensorMap Y htrivial
  map_zero' := (trivialTorusBorelTensorMap Y htrivial).toRingHom.map_zero
  map_one' := (trivialTorusBorelTensorMap Y htrivial).toRingHom.map_one
  map_mul' := fun x y => (trivialTorusBorelTensorMap Y htrivial).toRingHom.map_mul x y
  map_add' := fun x y => (trivialTorusBorelTensorMap Y htrivial).toRingHom.map_add x y
  commutes' := by
    intro c
    show trivialTorusBorelTensorMap Y htrivial (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.TensorProduct.algebraMap_apply, trivialTorusBorelTensorMap,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.restrictScalars_apply]
    exact (torusBorelParameterAlgHom Y).commutes c

theorem trivialTorusBorelTensorMapC_tmul (p : MvPolynomial Bool ℂ)
    (a : OrdinaryCohomologyRing Y ℚ) :
    trivialTorusBorelTensorMapC Y htrivial (p ⊗ₜ[ℚ] a) =
      (torusBorelParameterHom Bool Y p).val * ordinaryToBorelAlgHom Y htrivial a := by
  show trivialTorusBorelTensorMap Y htrivial (p ⊗ₜ[ℚ] a) = _
  rw [trivialTorusBorelTensorMap, Algebra.TensorProduct.lift_tmul,
    AlgHom.restrictScalars_apply, torusBorelParameterAlgHom_apply]

end HodgeAtoms
