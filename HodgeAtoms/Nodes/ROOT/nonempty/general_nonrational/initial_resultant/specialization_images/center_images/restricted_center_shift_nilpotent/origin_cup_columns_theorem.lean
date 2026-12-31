module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_main
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_correlator_zero_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.tangent_chern_class_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.euler_class_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.MvPolynomial.Eval

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option cleanup.letToHave false in
/-- The evaluated zero-curve restricted Euler matrix agrees with the classical cup-product
matrix on the chosen basis. -/
theorem originCupFinal
    (Y : SmoothProjectiveComplexVariety)
    (ample : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hample : IsAmple Y.scheme ample)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (degrees : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ t, φ i = DirectSum.of _ (degrees i) t)
    (hunitFull : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (sH m : ℕ) (hms : m ≤ sH)
    (φH : Module.Basis (Fin (sH + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (sH + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (sH + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (kH : {i : Fin (sH + 1) // m < i.val} → ℕ)
    (hkH : ∀ i, 2 ≤ kH i ∧ deg i.1 = 2 * kH i)
    (idx : Fin (sH + 1) ↪ Fin (L + 1)) (hidx0 : idx 0 = 0)
    (hbasis : ∀ i, complexPointULiftToBetti Y.over (φH i).val =
      (quantumPoincareBasis Y φ).1 (idx i))
    (hdegrees : ∀ i, deg i = degrees (idx i))
    {K : Type} [Field K] [Algebra ℂ K] (u : Fin (L + 1) → K) :
    let n := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension n Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let b := (quantumPoincareBasis Y φ).1
    let κ := restrictedQuantumEulerOperator Y ample hample sH m hms φH deg hφH hunit hdeg2
      (fun i hi => ⟨kH ⟨i, hi⟩, hkH ⟨i, hi⟩⟩) L b
    let T := TopCat.of (ComplexPoint Y.over)
    let HC := fun n : ℕ => ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T))
    let toY := complexPointULiftToBetti Y.over
    let V := Option {i : Fin (sH + 1) // m < i.val}
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap ample)
    let H := fun n : ℕ => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cmp := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let ec := b.map cmp.symm
    let c1X := DirectSum.of (fun r : ℕ => Singular.Cohomology ℂ T r) 2
      (complexifiedTangentChernClass Y)
    let v : Fin (L + 1) → K := fun i =>
      algebraMap ℂ K (b.repr c1X i) +
        (if i = 0 then u (idx 0) else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            (((1 : ℂ) - (deg l.1 : ℂ) / 2) • u (idx l.1))
          else 0
    let cup : Matrix (Fin (L + 1)) (Fin (L + 1)) K := fun k l =>
      ∑ i, v i * algebraMap ℂ K (ec.repr (ec i * ec l) k)
    let x : V → K := Option.elim' (u (idx 0)) (fun t => u (idx t.1))
    let X := ⨁ r : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r
    let coeff0 : Cbar →ₗ[ℂ] MvPowerSeries V ℂ :=
      { toFun := fun a => a.coeff 0
        map_add' := fun a b => TauCeti.NovikovSeries.coeff_add a b 0
        map_smul' := fun c a => TauCeti.NovikovSeries.coeff_smul c a 0 }
    let coeffToSeries : MvPolynomial V ℂ →ₗ[ℂ] MvPowerSeries V ℂ :=
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := V) (R := ℂ) (A := ℂ)).toLinearMap
    let toHC := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    let xij : X → X → X := fun z w =>
      toHC.symm (toHC z * toHC w)
    let tPoly : Fin (L + 1) → MvPolynomial V ℂ := fun i =>
      MvPolynomial.C (b.repr c1X i) +
        (if i = 0 then MvPolynomial.X (none : V) else 0) +
        ∑ l : {i : Fin (sH + 1) // m < i.val},
          if idx l.1 = i then
            MvPolynomial.C ((1 : ℂ) - (deg l.1 : ℂ) / 2) * MvPolynomial.X (some l)
          else 0
    (hgeneral : ∀ z : X,
      TensorProduct.map LinearMap.id coeff0 (κ (z ⊗ₜ[ℂ] (1 : Cbar))) =
        TensorProduct.map LinearMap.id coeffToSeries
          (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] tPoly i)) →
    (heval_tPoly : ∀ i : Fin (L + 1),
      MvPolynomial.eval₂ (algebraMap ℂ K) x (tPoly i) = v i) →
    ∀ (W : Submodule ℂ (⨁ n : ℕ, HC n)),
      (W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2) →
      ∀ (J : Type) [Fintype J] (w : Module.Basis J ℂ W)
        (A : Matrix J J Cbar) (P : Matrix J J (MvPolynomial V ℂ)),
        IsScalarExtensionMatrix (k := ℂ) κ (fun t => toY (w t).val) A →
        (∀ l t, MvPolynomial.coeToMvPowerSeries.ringHom (P l t) = (A l t).coeff 0) →
        ∀ t, Matrix.toLin (Algebra.TensorProduct.basis K b)
            (Algebra.TensorProduct.basis K b) cup ((1 : K) ⊗ₜ[ℂ] toY (w t).val) =
          ∑ l, MvPolynomial.eval₂ (algebraMap ℂ K) x (P l t) ⊗ₜ[ℂ] toY (w l).val := by
  classical
  intro n b κ T HC toY V Cbar H cmp ec c1X v cup x X coeff0 coeffToSeries toHC xij tPoly hgeneral heval_tPoly W hW J _ w A P hAmat hPmat t
  let evalX : MvPolynomial V ℂ →ₗ[ℂ] K :=
    { toFun := MvPolynomial.eval₂ (algebraMap ℂ K) x
      map_add' := fun a b => MvPolynomial.eval₂_add
        (p := a) (q := b) (f := algebraMap ℂ K) (g := x)
      map_smul' := fun r a => by
        change MvPolynomial.eval₂Hom (algebraMap ℂ K) x (r • a) =
          r • MvPolynomial.eval₂Hom (algebraMap ℂ K) x a
        rw [MvPolynomial.eval₂Hom_smul]
        simp only [smul_eq_mul, Algebra.smul_def] }
  have hcoeffToSeries_inj : Function.Injective coeffToSeries := by
    intro p q hpq
    ext ex
    have h' := congrArg (fun r : MvPowerSeries V ℂ => MvPowerSeries.coeff ex r) hpq
    simpa [coeffToSeries, MvPolynomial.coeff_coe] using h'
  have hmap_inj : Function.Injective
      (TensorProduct.map (LinearMap.id : X →ₗ[ℂ] X) coeffToSeries) := by
    letI : Module.Free ℂ X := Module.Free.of_basis b
    letI : Module.Flat ℂ X := Module.Flat.of_free
    letI : Module.Free ℂ (MvPolynomial V ℂ) := by infer_instance
    letI : Module.Flat ℂ (MvPolynomial V ℂ) := Module.Flat.of_free
    exact TensorProduct.map_injective_of_flat_flat _ _ Function.injective_id
      hcoeffToSeries_inj
  have hcol (t0 : J) :
      Matrix.toLin (Algebra.TensorProduct.basis K b) (Algebra.TensorProduct.basis K b) cup
        ((1 : K) ⊗ₜ[ℂ] toY (w t0).val) =
      ∑ l, (MvPolynomial.eval₂ (algebraMap ℂ K) x (P l t0)) ⊗ₜ[ℂ]
        toY (w l).val := by
    let z := toY (w t0).val
    have hPcoeff (l : J) : coeffToSeries (P l t0) = (A l t0).coeff 0 := by
      exact hPmat l t0
    have hpoly_eq :
        (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] tPoly i) =
        ∑ l : J, toY (w l).val ⊗ₜ[ℂ] P l t0 := by
      apply hmap_inj
      have hright : TensorProduct.map LinearMap.id coeffToSeries
          (∑ l : J, toY (w l).val ⊗ₜ[ℂ] P l t0) =
          TensorProduct.map LinearMap.id coeff0 (κ (z ⊗ₜ[ℂ] (1 : Cbar))) := by
        rw [map_sum]
        conv_rhs => rw [hAmat t0, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        congr 1
        exact hPcoeff l
      calc
        TensorProduct.map LinearMap.id coeffToSeries
            (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] tPoly i)
            = TensorProduct.map LinearMap.id coeff0 (κ (z ⊗ₜ[ℂ] (1 : Cbar))) :=
              (hgeneral z).symm
        _ = TensorProduct.map LinearMap.id coeffToSeries
            (∑ l : J, toY (w l).val ⊗ₜ[ℂ] P l t0) := hright.symm
    have heval_poly := congrArg (TensorProduct.map LinearMap.id evalX) hpoly_eq
    have hLHS_eval :
        TensorProduct.map LinearMap.id evalX
          (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] tPoly i) =
        ∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] v i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      exact heval_tPoly i
    have hRHS_eval :
        TensorProduct.map LinearMap.id evalX
          (∑ l : J, toY (w l).val ⊗ₜ[ℂ] P l t0) =
        ∑ l : J, toY (w l).val ⊗ₜ[ℂ]
          (MvPolynomial.eval₂ (algebraMap ℂ K) x (P l t0)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    have hmain_XK :
        (∑ i : Fin (L + 1), xij (b i) z ⊗ₜ[ℂ] v i) =
        ∑ l : J, toY (w l).val ⊗ₜ[ℂ]
          (MvPolynomial.eval₂ (algebraMap ℂ K) x (P l t0)) := by
      rw [← hLHS_eval, heval_poly, hRHS_eval]
    have hxij_coord (i j : Fin (L + 1)) :
        xij (b i) (b j) =
          ∑ k : Fin (L + 1), (ec.repr (ec i * ec j) k) • b k := by
      rw [← b.sum_repr (xij (b i) (b j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
    let f1 : X →ₗ[ℂ] K ⊗[ℂ] X :=
      { toFun := fun z =>
          Matrix.toLin (Algebra.TensorProduct.basis K b)
            (Algebra.TensorProduct.basis K b) cup ((1 : K) ⊗ₜ[ℂ] z)
        map_add' := fun x y => by
          rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun r0 x => by
          rw [TensorProduct.tmul_smul]
          let L : (K ⊗[ℂ] X) →ₗ[ℂ] (K ⊗[ℂ] X) :=
            (Matrix.toLin (Algebra.TensorProduct.basis K b)
              (Algebra.TensorProduct.basis K b) cup).restrictScalars ℂ
          change L (r0 • ((1 : K) ⊗ₜ[ℂ] x)) =
            r0 • L ((1 : K) ⊗ₜ[ℂ] x)
          rw [LinearMap.map_smul] }
    let f2 : X →ₗ[ℂ] K ⊗[ℂ] X :=
      { toFun := fun z => ∑ i : Fin (L + 1), v i ⊗ₜ[ℂ] xij (b i) z
        map_add' := fun x y => by
          simp only [xij, map_add, mul_add, map_sum, TensorProduct.tmul_add,
            Finset.sum_add_distrib]
        map_smul' := fun r0 x => by
          have hxij_smul : ∀ i : Fin (L + 1),
              xij (b i) (r0 • x) = r0 • xij (b i) x := by
            intro i
            dsimp only [xij]
            rw [map_smul, ← (toHC.symm).map_smul r0 (toHC (b i) * toHC x)]
            congr 1
            simp only [Algebra.smul_def]
            rw [← mul_assoc, ← Algebra.commutes r0 (toHC (b i)), mul_assoc]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hxij_smul i, TensorProduct.tmul_smul]
          rfl }
    have hf : f1 = f2 := by
      apply b.ext
      intro j
      dsimp only [f1, f2]
      change Matrix.toLin (Algebra.TensorProduct.basis K b)
          (Algebra.TensorProduct.basis K b) cup ((1 : K) ⊗ₜ[ℂ] b j) =
        ∑ i : Fin (L + 1), v i ⊗ₜ[ℂ] xij (b i) (b j)
      rw [show (1 : K) ⊗ₜ[ℂ] b j = (Algebra.TensorProduct.basis K b) j from
        (Algebra.TensorProduct.basis_apply b j).symm]
      rw [Matrix.toLin_self]
      simp_rw [Algebra.TensorProduct.basis_apply]
      simp_rw [hxij_coord]
      simp only [TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      congr 1
      funext i
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm (v i)]
    have hcup_action :
        Matrix.toLin (Algebra.TensorProduct.basis K b)
            (Algebra.TensorProduct.basis K b) cup ((1 : K) ⊗ₜ[ℂ] z) =
          ∑ i : Fin (L + 1), v i ⊗ₜ[ℂ] xij (b i) z := by
      have hfun : (f1 : X →ₗ[ℂ] K ⊗[ℂ] X) z = f2 z := by
        rw [hf]
      simpa [f1, f2] using hfun
    have hcomm := congrArg (TensorProduct.comm ℂ X K) hmain_XK
    simp only [map_sum, TensorProduct.comm_tmul] at hcomm
    rw [hcup_action, hcomm]
  exact hcol t

end HodgeAtoms
