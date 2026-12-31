module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change

/-!
# Extension of coefficients from `ℚ` to `ℂ` in Betti cohomology

The singular cochain complexes and singular cohomology are those of Tau Ceti
(`TopCat.singularCochainComplex`, `TauCeti.singularCohomologyFunctor`) with coefficients `ℚ` and
`ℂ`.  The cochain map from rational to complex cochains and the induced `ℚ`-linear map
`j : H^k(-;ℚ) → H^k(-;ℂ)` are the change of coefficient ring `singularCoefficientChange` along
`ℚ → ℂ`: a cochain is sent to the cochain with the same values on singular simplices, read in
`ℂ`.  The space `H^k(T,ℚ) ⊗[ℚ] ℂ` is a `ℂ`-module through its right factor, and `β` is the
`ℂ`-linear map with `β (x ⊗ₜ z) = z • j x`.

The explicit cocycle-quotient model of the same maps, `rationalToComplexCoefficients`, is
retired for this construction; consumers use these Tau Ceti carrier maps directly.
-/

@[expose] public section

open Simplicial CategoryTheory
open scoped BigOperators Simplicial TensorProduct

universe u

namespace HodgeAtoms


end HodgeAtoms

namespace HodgeAtoms

open CategoryTheory.Limits

/-- Extension of coefficients from `ℚ` to `ℂ` in singular cohomology: the cochain map
`p.1` and the `ℚ`-linear maps `j k : Hᵏ(T,ℚ) → Hᵏ(T,ℂ)` are the change of coefficients
`singularCoefficientChange` along `ℚ → ℂ` on the Tau Ceti singular cochain complexes and
singular cohomology (it applies `ℚ → ℂ` to the value of a cochain on every singular simplex),
and `β k : Hᵏ(T,ℚ) ⊗[ℚ] ℂ → Hᵏ(T,ℂ)` is the `ℂ`-linear extension of `j k`,
`β k (x ⊗ₜ z) = z • j k x`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map"]
noncomputable def rationalToComplexBettiCoefficients (T : TopCat.{u}) :
    let R := ModuleCat.restrictScalars.{u} (algebraMap ℚ ℂ)
    let BQ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let BC := ModuleCat.of ℂ (ULift.{u} ℂ)
    let DQ := T.singularCochainComplex BQ ℚ BQ
    let DC := T.singularCochainComplex BC ℂ BC
    let HQ : ℕ → ModuleCat.{u} ℚ := fun k => (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj (Opposite.op T)
    let HC : ℕ → ModuleCat.{u} ℂ := fun k => (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ)) k).obj (Opposite.op T)
    let act : ∀ k, Module ℂ (HQ k ⊗[ℚ] ℂ) := fun k =>
      Module.compHom (HQ k ⊗[ℚ] ℂ)
        ((Module.End.lTensorAlgHom ℚ ℂ (HQ k)).comp (Algebra.lsmul ℚ ℚ ℂ)).toRingHom
    let G := singularCoefficientChange (algebraMap ℚ ℂ) T
    { p : (DQ ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DC) ×
        (∀ k, HQ k ⟶ R.obj (HC k)) ×
        (∀ k, letI := act k; (HQ k ⊗[ℚ] ℂ) →ₗ[ℂ] HC k) //
      p.1 = G.1.1 ∧
      (∀ k, p.2.1 k = G.1.2 k) ∧
      (∀ k (x : HQ k) (z : ℂ), letI := act k;
        p.2.2 k (x ⊗ₜ[ℚ] z) = z • ((p.2.1 k).hom x : HC k)) } := by
  intro R BQ BC DQ DC HQ HC act G
  let j : ∀ k, HQ k ⟶ R.obj (HC k) := G.1.2
  let b : ∀ k, letI : Module ℚ (HC k) := Module.compHom _ (algebraMap ℚ ℂ);
      HQ k →ₗ[ℚ] ℂ →ₗ[ℚ] HC k := fun k =>
    letI : Module ℚ (HC k) := Module.compHom _ (algebraMap ℚ ℂ)
    LinearMap.mk₂ ℚ
    (fun x z => (z • ((j k).hom x : HC k) : HC k))
    (fun x x' z => by rw [map_add]; exact smul_add z _ _)
    (fun q x z => by
      rw [map_smul]
      exact smul_comm z (algebraMap ℚ ℂ q) ((j k).hom x : HC k))
    (fun x z z' => add_smul z z' _)
    (fun q x z => by
      change (q • z) • ((j k).hom x : HC k) = (algebraMap ℚ ℂ q) • (z • ((j k).hom x : HC k))
      rw [Algebra.smul_def, mul_smul])
  let beta : ∀ k, letI := act k; (HQ k ⊗[ℚ] ℂ) →ₗ[ℂ] HC k := fun k =>
    letI := act k
    letI : Module ℚ (HC k) := Module.compHom _ (algebraMap ℚ ℂ)
    { toFun := TensorProduct.lift (b k)
      map_add' := map_add _
      map_smul' := by
        intro w t
        induction t using TensorProduct.inductionOn with
        | tmul x z =>
          change TensorProduct.lift (b k) (x ⊗ₜ[ℚ] (w * z)) =
            w • TensorProduct.lift (b k) (x ⊗ₜ z)
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          exact mul_smul w z _
        | add t t' ht ht' =>
          rw [smul_add, map_add, ht, ht', map_add, smul_add] }
  exact ⟨(G.1.1, j, beta), rfl, fun k => rfl,
    fun k x z => by
      let _ : Module ℚ (HC k) := Module.compHom _ (algebraMap ℚ ℂ)
      exact TensorProduct.lift.tmul x z⟩

end HodgeAtoms
