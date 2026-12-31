module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.supported_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adjoint_zero

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
theorem bigJFixed_output_insertion :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (_hp : IsBigJFixedPartition Y b value)
      (_hC : ∀ idx : Fin 3 → Fin N, ∃ p : Λ,
        IsGeometricBorelDescendantValue Y 3 0 (fun l => b (idx l)) (fun _ => 0) p ∧
        Polynomial.toLaurent p = value false 3 0 idx 0 + value true 3 0 idx 0)
      (v : CohomologyRing F),
      ∃ L : Module.Dual Λ B,
        (∀ x n, (L x).coeff n = cohomologyForm F (v * (res x).coeff n)) ∧
        (∀ x, IsGeometricBorelDescendantValue Y 3 0 ![∑ j, L (bd j) • b j, x, 1]
          (fun _ => 0) (L x)) ∧
        (∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
          (_ta : ∀ (t : ℂˣ) (v : A), t • v = v)
          (g : C(A,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
          (_hz : ∀ v, g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
          (∀ v q, Point.map i q ≠ g v) →
          borelCohomologyRingPullback (R := ℂ) g hg (∑ j, L (bd j) • b j) = 0) ∧
        (res (∑ j, L (bd j) • b j)).toLaurent = LaurentPolynomial.C v * gradedBundleEquivariantEulerClass F Wt V := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  letI act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd value hp hC v
  have ha : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x := by
    unfold act
    rw [liftedTorusModObj_def]
    exact liftedTorusAction_coordinates actY
  obtain ⟨P, cor, hP⟩ := (geometricBorelFundamentalSolutionRealization Y ha).2
  obtain ⟨L,hL,hPL,hE⟩ := bigJFixed_supported_pairing Y F i hf hw V hV heq φ b bd hbd
    P hP.1 value hp hC v
  refine ⟨L,hL,?_,?_,hE⟩
  · intro x
    have h := hP.1 (∑ j, L (bd j) • b j) x
    rw [hPL] at h
    exact h
  intro A _ _ _ ta g hg hz hd
  obtain ⟨c,hc⟩ := ((isTorusFixedComponent_iff Y F i).mp hf).2.2
  have hfix : ∀ q, Point.continuousMap i q ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over) :=
    fun q t => (heq t q).symm
  refine bigJFixed_adjoint_zero Y.over actY P (bigJFixed_frobenius Y P hP.1) c
    (ComplexPoint F.over) (fun _ _ => rfl) (Point.continuousMap i) heq hfix
    (fun q => (hc _).mpr ⟨q,rfl⟩) ((cohomologyForm F).comp (LinearMap.mulLeft ℂ v))
    _ ?_ A ta g hg hz ?_
  · rw [hPL]
    exact hL
  · intro u hu
    obtain ⟨q,hq⟩ := (hc _).mp hu
    exact hd u q hq

end HodgeAtoms
