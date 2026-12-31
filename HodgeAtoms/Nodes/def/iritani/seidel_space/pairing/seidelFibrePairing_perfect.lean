module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibreParamModule
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibreParamModule.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.zero_pullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_smul_left
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_smul_right
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_bijective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.«bf02a1598ebfa9f7b92ec05b».lattice_inclusion_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fibre_pairing_transport
import TauCeti.LinearAlgebra.PerfectPairing.Basis

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A" => Polynomial ℂ
local notation "S" => MvPolynomial Bool ℂ

/-- The Seidel fibre Poincaré pairing in every cohomological degree is a perfect pairing over
the polynomial ring in the two equivariant parameters of the rank-two torus. -/
theorem seidelFibrePairing_perfect (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y) :
    letI := seidelFibreParamModule k (ComplexPoint Y.over)
    Function.Bijective
      (LinearMap.mk₂ S
        (fun x y => seidelFibrePairing k Y action x y)
        (fun x₁ x₂ y => by simp)
        (fun f x y => by
          have h := seidelFibrePairing_smul_left k Y action f x y
          simpa [seidelFibreParamModule_smul] using h)
        (fun x y₁ y₂ => by simp)
        (fun f x y => by
          have h := seidelFibrePairing_smul_right k Y action f x y
          simpa [seidelFibreParamModule_smul] using h)) := by
  classical
  letI : Module A (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  letI : Algebra A S := (Polynomial.aeval (MvPolynomial.X true)).toRingHom.toAlgebra
  letI : Module S (SeidelFibreCohomology k (ComplexPoint Y.over)) :=
    seidelFibreParamModule k (ComplexPoint Y.over)
  -- A Polynomial ℂ-basis of rank-one Borel cohomology from the geometric realization.
  rcases (geometricBorelFundamentalSolutionRealization Y action).1 with
    ⟨N, basis, degree, hunit, hdegree⟩
  have hNpos : 0 < N := by
    rcases hunit with ⟨j, -⟩
    by_contra h
    have h0 : N = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at j
    exact Fin.elim0 j
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := by
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hNpos).elim
    | succ L => exact ⟨L, rfl⟩
  haveI : Module.Free A (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Free.of_basis basis
  haveI : Module.Finite A (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Finite.of_basis basis
  haveI : Module.IsReflexive A (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.IsReflexive.of_finite_of_free A (BorelCohomologyRing (ComplexPoint Y.over) ℂ)
  let pairing : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[A]
      Module.Dual A (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    (geometricBorelFundamentalSolutionRealization Y action).2.choose
  let pairingBil : BorelCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[A]
      (BorelCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[A] A) := pairing.toLinearMap
  have hpair_perf : pairingBil.IsPerfPair := by
    dsimp [pairingBil]
    infer_instance
  -- A MvPolynomial Bool ℂ-basis of the Borel loop ring, using the two-variable presentation.
  have hELinjective : Function.Injective (HodgeAtoms.ELinOf (ComplexPoint Y.over) basis) :=
    HodgeAtoms.ELinOf_injective (ComplexPoint Y.over) basis
  have hELsurjective : Function.Surjective (HodgeAtoms.ELinOf (ComplexPoint Y.over) basis) :=
    HodgeAtoms.ELinOf_surjective (ComplexPoint Y.over) basis
  let EL : (Fin (L + 1) → S) ≃ₗ[S] BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ :=
    LinearEquiv.ofBijective (HodgeAtoms.ELinOf (ComplexPoint Y.over) basis)
      ⟨hELinjective, hELsurjective⟩
  let bB : Module.Basis (Fin (L + 1)) S
      (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.Basis.ofEquivFun EL.symm
  have hbB_apply (i : Fin (L + 1)) :
      bB i = (Polynomial.C (basis i) : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) := by
    have hsingle : EL.symm (bB i) =
        (Pi.single i (1 : S) : Fin (L + 1) → S) := by
      funext j
      change (bB.repr (bB i)) j =
        ((Pi.single i (1 : S) : Fin (L + 1) → S) j)
      rw [Module.Basis.repr_self]
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    calc bB i = EL (EL.symm (bB i)) := (EL.apply_symm_apply (bB i)).symm
      _ = EL ((Pi.single i (1 : S) : Fin (L + 1) → S)) := by rw [hsingle]
      _ = (Polynomial.C (basis i) : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) := by
        dsimp [EL]
        exact HodgeAtoms.ELinOf_single (ComplexPoint Y.over) basis i
  letI : Module S (SeidelFibreCohomology 0 (ComplexPoint Y.over)) :=
    seidelFibreParamModule 0 (ComplexPoint Y.over)
  -- The k = 0 identification with Seidel fibre cohomology is S-linear.
  have hphi_smul (f : S) (p : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) :
      seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over) (f • p) =
        f • seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over) p := by
    have hsmulB : f • p = (algebraMap S
        (BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ) f) * p :=
      Algebra.smul_def f p
    have hsmulM : f • seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over) p =
        (@torusBorelParameterHom Bool (ComplexPoint Y.over) _ _
          (seidelFibreAction 0 (ComplexPoint Y.over))
          (seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)) f).val *
          seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over) p := by
      simpa using seidelFibreParamModule_smul 0 (ComplexPoint Y.over) f
        (seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over) p)
    rw [hsmulB, hsmulM, seidelFibreFromLoopZeroEquiv_apply, map_mul,
      seidelFibreFromLoop_zero_parameterHom (ComplexPoint Y.over) f,
      seidelFibreFromLoopZeroEquiv_apply]
  let phi0lin : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[S]
      SeidelFibreCohomology 0 (ComplexPoint Y.over) :=
    { toFun := seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over)
      map_add' := fun x y => map_add (seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over)) x y
      map_smul' := hphi_smul }
  let phi0S : BorelLoopCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[S]
      SeidelFibreCohomology 0 (ComplexPoint Y.over) :=
    LinearEquiv.ofBijective phi0lin
      (seidelFibreFromLoopZeroEquiv (ComplexPoint Y.over)).bijective
  let bM : Module.Basis (Fin (L + 1)) S
      (SeidelFibreCohomology 0 (ComplexPoint Y.over)) := bB.map phi0S
  have hbM_apply (i : Fin (L + 1)) :
      bM i = seidelFibrePullback 0 (ComplexPoint Y.over) (basis i) := by
    rw [Module.Basis.map_apply, hbB_apply]
    dsimp [phi0S, phi0lin]
    rw [seidelFibreFromLoopZeroEquiv_apply, seidelFibreFromLoop_apply]
    simp
  -- The Gram matrix of the degree-zero pairing is the base change of the Borel Gram matrix.
  let L0 : SeidelFibreCohomology 0 (ComplexPoint Y.over) →ₗ[S]
      (SeidelFibreCohomology 0 (ComplexPoint Y.over) →ₗ[S] S) :=
    LinearMap.mk₂ S
      (fun x y => seidelFibrePairing 0 Y action x y)
      (fun x₁ x₂ y => by simp)
      (fun f x y => by
        have h := seidelFibrePairing_smul_left 0 Y action f x y
        simpa [seidelFibreParamModule_smul] using h)
      (fun x y₁ y₂ => by simp)
      (fun f x y => by
        have h := seidelFibrePairing_smul_right 0 Y action f x y
        simpa [seidelFibreParamModule_smul] using h)
  let G : Matrix (Fin (L + 1)) (Fin (L + 1)) S :=
    LinearMap.toMatrix₂ bM bM L0
  let GA : Matrix (Fin (L + 1)) (Fin (L + 1)) A :=
    LinearMap.toMatrix₂ basis basis pairingBil
  have hG_eq : G = GA.map (algebraMap A S) := by
    apply Matrix.ext
    intro i j
    simp only [G, GA, Matrix.map_apply, LinearMap.toMatrix₂_apply]
    rw [hbM_apply i, hbM_apply j]
    dsimp [L0, pairingBil, pairing]
    rw [seidelFibrePairing_zero_pullback Y action (basis i) (basis j)]
    rfl
  have hGAunit : IsUnit GA.det :=
    Module.Basis.isUnit_det_of_isPerfPair basis basis pairingBil hpair_perf
  have hGunit : IsUnit G.det := by
    rw [hG_eq]
    change IsUnit (Matrix.det
      ((algebraMap A S).mapMatrix GA))
    rw [← RingHom.map_det]
    exact hGAunit.map (algebraMap A S)
  have h0_perf : L0.IsPerfPair :=
    Module.Basis.isPerfPair_of_isUnit_det bM bM L0 hGunit
  have h0_bij : Function.Bijective L0 := h0_perf.bijective_left
  -- The automorphism of the parameter ring λ ↦ λ - k z and its inverse.
  have hshift_comp (m : ℤ) (q : S) :
      seidelParameterShift (-m) (seidelParameterShift m q) = q := by
    have hcomp : (seidelParameterShift (-m)).comp (seidelParameterShift m) =
        AlgHom.id ℂ S := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i
      · rw [AlgHom.comp_apply, seidelParameterShift_X_false, seidelParameterShift_X_false]
        rfl
      · rw [AlgHom.comp_apply, seidelParameterShift_X_true, map_sub, map_mul,
          seidelParameterShift_X_true, seidelParameterShift_X_false, seidelParameterShift_C]
        change (MvPolynomial.X true - MvPolynomial.C ((-m : ℤ) : ℂ) * MvPolynomial.X false) -
            MvPolynomial.C ((m : ℤ) : ℂ) * MvPolynomial.X false = MvPolynomial.X true
        have hcast : ((-m : ℤ) : ℂ) = - ((m : ℤ) : ℂ) := by norm_num
        have hCneg : (MvPolynomial.C (-((m : ℤ) : ℂ)) : MvPolynomial Bool ℂ) =
            - (MvPolynomial.C ((m : ℤ) : ℂ) : MvPolynomial Bool ℂ) := by simp
        rw [hcast, hCneg]
        ring
    exact congrArg (fun f : S →ₐ[ℂ] S => f q) hcomp
  have hshift_left : ∀ q : S, seidelParameterShift (-k) (seidelParameterShift k q) = q :=
    hshift_comp k
  have hshift_right : ∀ q : S, seidelParameterShift k (seidelParameterShift (-k) q) = q := by
    intro q
    simpa using hshift_comp (-k) q
  have hshift_inj : Function.Injective (seidelParameterShift k) := by
    intro a b h
    have h' := congrArg (seidelParameterShift (-k)) h
    simpa [hshift_left] using h'
  -- Semilinearity of the transport of the Seidel fibre action.
  have htransport_smul : ∀ (f : S)
      (x : SeidelFibreCohomology 0 (ComplexPoint Y.over)),
      seidelTransport k (ComplexPoint Y.over) (f • x) =
        seidelParameterShift k f • seidelTransport k (ComplexPoint Y.over) x := by
    intro f x
    have h0 : f • x =
        (@torusBorelParameterHom Bool (ComplexPoint Y.over) _ _
          (seidelFibreAction 0 (ComplexPoint Y.over))
          (seidelFibreAction_continuousSMul 0 (ComplexPoint Y.over)) f).val * x := by
      simpa using seidelFibreParamModule_smul 0 (ComplexPoint Y.over) f x
    have hk : seidelParameterShift k f • seidelTransport k (ComplexPoint Y.over) x =
        (@torusBorelParameterHom Bool (ComplexPoint Y.over) _ _
          (seidelFibreAction k (ComplexPoint Y.over))
          (seidelFibreAction_continuousSMul k (ComplexPoint Y.over))
          (seidelParameterShift k f)).val *
          seidelTransport k (ComplexPoint Y.over) x := by
      simpa using seidelFibreParamModule_smul k (ComplexPoint Y.over)
        (seidelParameterShift k f) (seidelTransport k (ComplexPoint Y.over) x)
    rw [h0, hk]
    exact seidelTransport_semilinear k (ComplexPoint Y.over) f x
  let Lk : SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[S]
      (SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[S] S) :=
    LinearMap.mk₂ S
      (fun x y => seidelFibrePairing k Y action x y)
      (fun x₁ x₂ y => by simp)
      (fun f x y => by
        have h := seidelFibrePairing_smul_left k Y action f x y
        simpa [seidelFibreParamModule_smul] using h)
      (fun x y₁ y₂ => by simp)
      (fun f x y => by
        have h := seidelFibrePairing_smul_right k Y action f x y
        simpa [seidelFibreParamModule_smul] using h)
  have hLk_transport (x y : SeidelFibreCohomology 0 (ComplexPoint Y.over)) :
      Lk (seidelTransport k (ComplexPoint Y.over) x)
          (seidelTransport k (ComplexPoint Y.over) y) =
        seidelParameterShift k (L0 x y) := by
    change seidelFibrePairing k Y action
        (seidelTransport k (ComplexPoint Y.over) x)
        (seidelTransport k (ComplexPoint Y.over) y) =
      seidelParameterShift k (seidelFibrePairing 0 Y action x y)
    exact seidelFibrePairing_transport k Y action x y
  have hLk_inj : Function.Injective Lk := by
    intro u v huv
    obtain ⟨u0, rfl⟩ := (seidelTransport k (ComplexPoint Y.over)).surjective u
    obtain ⟨v0, rfl⟩ := (seidelTransport k (ComplexPoint Y.over)).surjective v
    have hpair : ∀ y : SeidelFibreCohomology 0 (ComplexPoint Y.over),
        L0 u0 y = L0 v0 y := by
      intro y
      have h := congrArg
        (fun ℓ : SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[S] S =>
          ℓ (seidelTransport k (ComplexPoint Y.over) y)) huv
      change Lk (seidelTransport k (ComplexPoint Y.over) u0)
          (seidelTransport k (ComplexPoint Y.over) y) =
        Lk (seidelTransport k (ComplexPoint Y.over) v0)
          (seidelTransport k (ComplexPoint Y.over) y) at h
      rw [hLk_transport u0 y, hLk_transport v0 y] at h
      exact hshift_inj h
    have huv0 : u0 = v0 := h0_bij.1 (LinearMap.ext hpair)
    rw [huv0]
  have hLk_surj : Function.Surjective Lk := by
    intro ℓ
    let ell0 : SeidelFibreCohomology 0 (ComplexPoint Y.over) →ₗ[S] S :=
      { toFun := fun y => seidelParameterShift (-k) (ℓ (seidelTransport k (ComplexPoint Y.over) y))
        map_add' := by
          intro y₁ y₂
          have hτadd : seidelTransport k (ComplexPoint Y.over) (y₁ + y₂) =
              seidelTransport k (ComplexPoint Y.over) y₁ +
                seidelTransport k (ComplexPoint Y.over) y₂ :=
            (seidelTransport k (ComplexPoint Y.over)).map_add' y₁ y₂
          rw [hτadd, ℓ.map_add]
          exact (seidelParameterShift (-k)).map_add _ _
        map_smul' := by
          intro f y
          show seidelParameterShift (-k)
              (ℓ (seidelTransport k (ComplexPoint Y.over) (f • y))) =
            f • seidelParameterShift (-k)
              (ℓ (seidelTransport k (ComplexPoint Y.over) y))
          rw [htransport_smul f y, ℓ.map_smul]
          rw [smul_eq_mul (seidelParameterShift k f), smul_eq_mul f]
          rw [map_mul, hshift_left f] }
    obtain ⟨u0, hu0⟩ := h0_bij.2 ell0
    refine ⟨seidelTransport k (ComplexPoint Y.over) u0, ?_⟩
    apply LinearMap.ext
    intro u
    obtain ⟨y, rfl⟩ := (seidelTransport k (ComplexPoint Y.over)).surjective u
    change Lk (seidelTransport k (ComplexPoint Y.over) u0)
        (seidelTransport k (ComplexPoint Y.over) y) =
      ℓ (seidelTransport k (ComplexPoint Y.over) y)
    rw [hLk_transport u0 y]
    have hy : L0 u0 y = ell0 y := by
      exact congrArg (fun f : SeidelFibreCohomology 0 (ComplexPoint Y.over) →ₗ[S] S => f y) hu0
    rw [hy]
    change seidelParameterShift k
        (seidelParameterShift (-k) (ℓ (seidelTransport k (ComplexPoint Y.over) y))) = _
    exact hshift_right (ℓ (seidelTransport k (ComplexPoint Y.over) y))
  have hLk_bij : Function.Bijective Lk := ⟨hLk_inj, hLk_surj⟩
  exact hLk_bij

end HodgeAtoms
