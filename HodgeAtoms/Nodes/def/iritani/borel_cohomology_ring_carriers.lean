module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelCohomology_stability_bijective
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section BorelCup

/-- The stability linear equivalence `H^k(E_n ×_T Y; M) ≃ₗ[R] H^k(E_k ×_T Y; M)` for `k ≤ n`,
a commutative ring `R`, and an `R`-module `M`. -/
def borelStabilityEquiv {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (k n : ℕ) (hkn : k ≤ n) :
    (borelApproximation Y n).singularCohomology (ModuleCat.of R R) R M k ≃ₗ[R]
      borelCohomology M Y k :=
  LinearEquiv.ofBijective
    (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (finiteModelInclusion Y k n hkn) k).hom
    (borelCohomology_stability_bijective M Y k n hkn)

/-- The cup product `H^p_T(Y; R) →ₗ[R] H^q_T(Y; R) →ₗ[R] H^{p+q}_T(Y; R)` over a commutative
ring `R`, computed on `E_{p+q} ×_T Y` via the stability equivalences. -/
def borelCup (R : Type u) [CommRing R]
    (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (p q : ℕ) :
    borelCohomology (ModuleCat.of R R) Y p →ₗ[R]
      borelCohomology (ModuleCat.of R R) Y q →ₗ[R]
      borelCohomology (ModuleCat.of R R) Y (p + q) :=
  LinearMap.compl₂
    (((borelApproximation Y (p + q)).singularCup R (λ_ _).inv (λ_ _).hom p q (p + q) rfl).comp
      (borelStabilityEquiv (ModuleCat.of R R) Y p (p + q) (Nat.le_add_right p q)).symm.toLinearMap)
    (borelStabilityEquiv (ModuleCat.of R R) Y q (p + q) (Nat.le_add_left q p)).symm.toLinearMap

end BorelCup

section BorelRing

variable {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Graded ring structure on Borel `T`-equivariant singular cohomology `H^*_T(Y; R)`. -/
instance borelCohomologyGRing :
    DirectSum.GRing (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) :=
  let unit : borelCohomology (ModuleCat.of R R) Y 0 :=
    (borelApproximation Y 0).singularCohomologyZeroOne (k := R)
  letI : GradedMonoid.GOne (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) :=
    ⟨unit⟩
  letI : GradedMonoid.GMul (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) :=
    ⟨fun a b => borelCup R Y _ _ a b⟩
  have hincComp : ∀ {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n),
      finiteModelInclusion Y k m hkm ≫ finiteModelInclusion Y m n hmn =
        finiteModelInclusion Y k n (hkm.trans hmn) := by
    intro k m n hkm hmn
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change finiteModelInclusion Y m n hmn
        (finiteModelInclusion Y k m hkm (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y k n (hkm.trans hmn) (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk Y k m hkm e y, finiteModelInclusion_mk Y m n hmn _ y,
      finiteModelInclusion_mk Y k n (hkm.trans hmn) e y]
    congr 1
    apply Subtype.ext
    have hc : Fin.castLE (Nat.add_le_add_right hmn 1) ∘ Fin.castLE (Nat.add_le_add_right hkm 1) =
        Fin.castLE (Nat.add_le_add_right (hkm.trans hmn) 1) := by
      funext i
      rfl
    simp only [Function.ExtendByZero.continuousLinearMap_apply]
    rw [← hc]
    exact (Function.Injective.extend_comp_extend
      (Fin.castLE_injective (Nat.add_le_add_right hmn 1)) e.val 0).symm
  have hsymmComp : ∀ (k m n : ℕ) (hkm : k ≤ m) (hmn : m ≤ n)
      (a : borelCohomology (ModuleCat.of R R) Y k),
      (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
        (M := ModuleCat.of R R) (finiteModelInclusion Y m n hmn) k))
        ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a) =
        (borelStabilityEquiv (ModuleCat.of R R) Y k m hkm).symm a := by
    intro k m n hkm hmn a
    apply (borelStabilityEquiv (ModuleCat.of R R) Y k m hkm).injective
    rw [LinearEquiv.apply_symm_apply]
    have hcomp := congrArg (fun φ => φ.hom ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a))
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) k).map_comp
        (finiteModelInclusion Y m n hmn).op (finiteModelInclusion Y k m hkm).op)
    change (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (finiteModelInclusion Y k m hkm ≫ finiteModelInclusion Y m n hmn) k).hom
        ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (finiteModelInclusion Y k m hkm) k).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (finiteModelInclusion Y m n hmn) k).hom
          ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a)) at hcomp
    rw [hincComp hkm hmn] at hcomp
    calc
      (borelStabilityEquiv (ModuleCat.of R R) Y k m hkm)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
            (finiteModelInclusion Y m n hmn) k).hom
            ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a))
          = (borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn))
              ((borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).symm a) := hcomp.symm
      _ = a := (borelStabilityEquiv (ModuleCat.of R R) Y k n (hkm.trans hmn)).apply_symm_apply a
  have hsymmSelf : ∀ (k : ℕ) (a : borelCohomology (ModuleCat.of R R) Y k),
      (borelStabilityEquiv (ModuleCat.of R R) Y k k le_rfl).symm a = a := by
    intro k a
    apply (borelStabilityEquiv (ModuleCat.of R R) Y k k le_rfl).injective
    rw [LinearEquiv.apply_symm_apply]
    have hid : finiteModelInclusion Y k k le_rfl = 𝟙 (borelApproximation Y k) := by
      ext x
      refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
      change finiteModelInclusion Y k k le_rfl (TauCeti.BalancedProduct.mk ℂˣ e y) =
        TauCeti.BalancedProduct.mk ℂˣ e y
      rw [finiteModelInclusion_mk Y k k le_rfl e y]
      congr 1
      apply Subtype.ext
      have hc : Fin.castLE (Nat.add_le_add_right (le_refl k) 1) = id := by
        funext i
        rfl
      simp only [Function.ExtendByZero.continuousLinearMap_apply]
      rw [hc]
      exact Function.extend_id e.val 0
    symm
    change (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
      (finiteModelInclusion Y k k le_rfl) k).hom a = a
    rw [hid]
    exact congrArg (fun φ => φ.hom a)
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) k).map_id _)
  have hsymmOne : ∀ (n : ℕ),
      (borelStabilityEquiv (ModuleCat.of R R) Y 0 n (Nat.zero_le n)).symm unit =
        (borelApproximation Y n).singularCohomologyZeroOne (k := R) := by
    intro n
    apply (borelStabilityEquiv (ModuleCat.of R R) Y 0 n (Nat.zero_le n)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := R)
      (finiteModelInclusion Y 0 n (Nat.zero_le n))).symm
  have hcast : ∀ {p q n : ℕ} (h : p + q = n)
      (a : borelCohomology (ModuleCat.of R R) Y p)
      (b : borelCohomology (ModuleCat.of R R) Y q),
      GradedMonoid.mk (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) n
        ((borelApproximation Y n).singularCup R (λ_ _).inv (λ_ _).hom p q n h
          ((borelStabilityEquiv (ModuleCat.of R R) Y p n (by omega)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y q n (by omega)).symm b)) =
      GradedMonoid.mk (p + q) (borelCup R Y p q a b) := by
    intro p q n h a b
    subst h
    rfl
  { one_mul := fun ⟨q, a⟩ => by
      refine (hcast (Nat.zero_add q) unit a).symm.trans ?_
      apply congrArg (GradedMonoid.mk q)
      rw [hsymmOne, hsymmSelf]
      exact TopCat.singularCup_singularCohomologyZeroOne_left (k := R)
        (borelApproximation Y q) (Nat.zero_add q) a
    mul_one := fun ⟨p, a⟩ => by
      refine (hcast (Nat.add_zero p) a unit).symm.trans ?_
      apply congrArg (GradedMonoid.mk p)
      rw [hsymmOne, hsymmSelf]
      exact TopCat.singularCup_singularCohomologyZeroOne_right (k := R)
        (borelApproximation Y p) (Nat.add_zero p) a
    mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ => by
      refine (hcast (Nat.add_assoc p q r) (borelCup R Y p q a b) c).symm.trans ?_
      apply congrArg (GradedMonoid.mk (p + (q + r)))
      change (borelApproximation Y (p + (q + r))).singularCup R (λ_ _).inv (λ_ _).hom
          (p + q) r (p + (q + r)) (Nat.add_assoc p q r)
          ((borelStabilityEquiv (ModuleCat.of R R) Y (p + q) (p + (q + r)) (by omega)).symm (borelCup R Y p q a b))
          ((borelStabilityEquiv (ModuleCat.of R R) Y r (p + (q + r)) (by omega)).symm c) =
        (borelApproximation Y (p + (q + r))).singularCup R (λ_ _).inv (λ_ _).hom
          p (q + r) (p + (q + r)) rfl
          ((borelStabilityEquiv (ModuleCat.of R R) Y p (p + (q + r)) (by omega)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y (q + r) (p + (q + r)) (by omega)).symm (borelCup R Y q r b c))
      have hab : (borelStabilityEquiv (ModuleCat.of R R) Y (p + q) (p + (q + r)) (by omega)).symm (borelCup R Y p q a b) =
          (borelApproximation Y (p + (q + r))).singularCup R (λ_ _).inv (λ_ _).hom p q (p + q) rfl
            ((borelStabilityEquiv (ModuleCat.of R R) Y p (p + (q + r)) (by omega)).symm a)
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (p + (q + r)) (by omega)).symm b) := by
        apply (borelStabilityEquiv (ModuleCat.of R R) Y (p + q) (p + (q + r)) (by omega)).injective
        rw [LinearEquiv.apply_symm_apply]
        symm
        change (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
          (finiteModelInclusion Y (p + q) (p + (q + r)) (by omega)) (p + q)).hom _ = _
        rw [← TopCat.singularCup_naturality]
        rw [hsymmComp p (p + q) (p + (q + r)) (Nat.le_add_right p q) (by omega),
          hsymmComp q (p + q) (p + (q + r)) (Nat.le_add_left q p) (by omega)]
        rfl
      have hbc : (borelStabilityEquiv (ModuleCat.of R R) Y (q + r) (p + (q + r)) (by omega)).symm (borelCup R Y q r b c) =
          (borelApproximation Y (p + (q + r))).singularCup R (λ_ _).inv (λ_ _).hom q r (q + r) rfl
            ((borelStabilityEquiv (ModuleCat.of R R) Y q (p + (q + r)) (by omega)).symm b)
            ((borelStabilityEquiv (ModuleCat.of R R) Y r (p + (q + r)) (by omega)).symm c) := by
        apply (borelStabilityEquiv (ModuleCat.of R R) Y (q + r) (p + (q + r)) (by omega)).injective
        rw [LinearEquiv.apply_symm_apply]
        symm
        change (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of R R)
          (k := R) (M := ModuleCat.of R R)
          (finiteModelInclusion Y (q + r) (p + (q + r)) (by omega)) (q + r))) _ = _
        rw [← TopCat.singularCup_naturality]
        rw [hsymmComp q (q + r) (p + (q + r)) (Nat.le_add_right q r) (by omega),
          hsymmComp r (q + r) (p + (q + r)) (Nat.le_add_left r q) (by omega)]
        rfl
      rw [hab, hbc]
      exact TopCat.singularCup_assoc (borelApproximation Y (p + (q + r))) R (by monoidal)
        (by monoidal) rfl (Nat.add_assoc p q r) rfl rfl _ _ _
    mul_zero := fun _ => map_zero _
    zero_mul := fun _ => LinearMap.map_zero₂ _ _
    mul_add := fun _ _ _ => map_add _ _ _
    add_mul := fun _ _ _ => LinearMap.map_add₂ _ _ _ _
    natCast := fun n => n • unit
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ n
    intCast := fun n => n • unit
    intCast_ofNat := fun n => natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n }

/-- Graded `R`-algebra structure on Borel `T`-equivariant singular cohomology `H^*_T(Y; R)`. -/
instance borelCohomologyGAlgebra :
    DirectSum.GAlgebra R (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) :=
  let unit : borelCohomology (ModuleCat.of R R) Y 0 :=
    GradedMonoid.GOne.one (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type))
  have hsmul_one : ∀ (r : R) (q : ℕ) (a : borelCohomology (ModuleCat.of R R) Y q),
      GradedMonoid.mk (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) (0 + q)
        (borelCup R Y 0 q (r • unit) a) = GradedMonoid.mk q (r • a) := by
    intro r q a
    rw [LinearMap.map_smul₂]
    exact congrArg (fun x : GradedMonoid (fun k : ℕ =>
        (borelCohomology (ModuleCat.of R R) Y k : Type)) => r • x)
      ((borelCohomologyGRing Y).one_mul ⟨q, a⟩)
  have hmul_smul_one : ∀ (r : R) (p : ℕ) (a : borelCohomology (ModuleCat.of R R) Y p),
      GradedMonoid.mk (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) (p + 0)
        (borelCup R Y p 0 a (r • unit)) = GradedMonoid.mk p (r • a) := by
    intro r p a
    rw [map_smul]
    exact congrArg (fun x : GradedMonoid (fun k : ℕ =>
        (borelCohomology (ModuleCat.of R R) Y k : Type)) => r • x)
      ((borelCohomologyGRing Y).mul_one ⟨p, a⟩)
  { toFun :=
      { toFun := fun r => r • unit
        map_zero' := zero_smul R _
        map_add' := fun r s => add_smul r s _ }
    map_one := one_smul R _
    map_mul := fun r s => by
      change GradedMonoid.mk (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) 0
          ((r * s) • unit) =
        GradedMonoid.mk (0 + 0) (borelCup R Y 0 0 (r • unit) (s • unit))
      rw [mul_smul]
      exact (hsmul_one r 0 _).symm
    commutes := fun r ⟨k, a⟩ => (hsmul_one r k a).trans (hmul_smul_one r k a).symm
    smul_def := fun r ⟨k, a⟩ => (hsmul_one r k a).symm }

end BorelRing

section BorelRingApplications












end BorelRingApplications

end HodgeAtoms
