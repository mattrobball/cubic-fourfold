module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.disjoint_moment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coord_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api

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
open scoped TensorProduct

open AlgebraicTopology.Singular

/-- Contract an actual moving-end test. Only evaluations landing on the
selected fixed component survive, with the ordinary Euler-weighted dual. -/
theorem bigJFixed_moving_contraction :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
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
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
    ∀ (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (tr : ∀ (t : ℂˣ) (v : A), t • v = v)
      (g : C(A,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
      (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type)))
      (w : Polynomial (OrdinaryCohomologyRing A ℂ)) (t : I),
    let H := fun j => bigJFixed_componentScalar A z
      (w * (borelTrivialActionPolynomialEquiv A tr).symm
        (borelCohomologyRingPullback (R := ℂ) g hg (b j)))
    let out := ∑ j, (-1 : Laur)^δ j * H j * coord (bd j) t
    ((∀ v q, Point.map i q ≠ g v) → out = 0) ∧
    (∀ r : C(A,ComplexPoint F.over), g = (Point.continuousMap i).comp r →
      out = ∑ l, (-1 : Laur)^deg l *
        TensorProduct.rid ℂ Laur ((φ.coord t).lTensor Laur
          (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l))) *
        bigJFixed_componentScalar A z (w * Polynomial.C (ordinaryCohomologyPullback ℂ r (φ l)))) := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord
  have ha : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x := by
    unfold act
    rw [liftedTorusModObj_def]
    exact liftedTorusAction_coordinates actY
  intro A _ _ tr g hg z w t H out
  obtain ⟨metric,supp⟩ := bigJFixed_fixed_metric Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
  constructor
  · intro hd
    refine bigJFixed_disjoint_moment F φ δ deg (fun j => res (bd j)) H ?_ t ?_
    · intro l
      obtain ⟨c,hc,hz⟩ := supp l
      refine ⟨c,hc,?_⟩
      have hfix (v : A) : g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over) := by
        intro a
        rw [← hg, tr]
      have h := bigJFixed_last_pull A tr g hg z w b c
      dsimp only at h
      refine h.trans ?_
      rw [hz A tr g hg hfix hd, map_zero, mul_zero]
      have add := (bigJFixed_component_polynomial A z).1
      simpa using (add 0 0).symm
    · intro j h
      obtain ⟨P,_,hP⟩ := (geometricBorelFundamentalSolutionRealization Y ha).2
      refine bigJFixed_coord_parity F (fun _ _ => rfl) _ heq φ deg hφ (bd j) (δ j) ?_ t h
      intro k hk
      have eq := bigJFixed_dual_degree Y b bd hbd P hP.1 δ hb j k hk
      omega
  · intro r he
    have hr : ∀ (a : ℂˣ) (v : A), r (a • v) = a • r v := by
      intro a v
      rw [tr]
      rfl
    exact bigJFixed_occupied_moment δ (fun j => coord (b j)) (fun j => coord (bd j)) deg
      (fun l t => TensorProduct.rid ℂ Laur ((φ.coord t).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l)))) metric H
      (fun l => bigJFixed_componentScalar A z (w * Polynomial.C (ordinaryCohomologyPullback ℂ r (φ l))))
      (fun j => bigJFixed_movingEnd A tr g hg z (fun _ _ => rfl) _ heq r hr he w φ (b j)) t

end HodgeAtoms
