module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_partition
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

/-- Restrict the signed ambient metric to the chosen fixed component,
retaining supported insertions to test the other components. -/
theorem bigJFixed_fixed_metric :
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
    (∀ r t, ∑ j, (-1 : Laur)^δ j * coord (b j) r * coord (bd j) t =
      (-1 : Laur)^deg r * TensorProduct.rid ℂ Laur ((φ.coord t).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ r)))) ∧
    (∀ r, ∃ c : Fin N → Λ,
      (∀ j l, (c j).coeff l = cohomologyForm F (φ r * (res (bd j)).coeff l)) ∧
        (∀ (A : Type) [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
          (_ta : ∀ (t : ℂˣ) (v : A), t • v = v)
          (g : C(A,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : A), g (t • v) = t • g v)
          (_hz : ∀ v, g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
          (∀ v q, Point.map i q ≠ g v) →
          borelCohomologyRingPullback (R := ℂ) g hg (∑ j, c j • b j) = 0)) := by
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
  have ex (m : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom)
      (idx : Fin m → Fin N) (k : Fin m → ℕ) :
      ∃ p : Λ, IsGeometricBorelDescendantValue Y m d (fun l => b (idx l)) k p := by
    obtain ⟨st, mk, c⟩ := exists_compatible_geometricBorelStages Y ha m d (fun l => b (idx l)) k
    obtain ⟨p,hp⟩ := borelPoint_aeval_surjective
      (geometricBorelDescendantIntegral Y m d (fun l => b (idx l)) k st mk c)
    exact ⟨p, ⟨st, mk, c, hp⟩, fun st' mk' c' =>
      hp.trans (geometricBorelDescendantIntegral_independent Y m d _ k st st' mk mk' c c')⟩
  choose cor hc using ex
  obtain ⟨C,hC,hs⟩ := bigJFixed_scalar_partition Y b δ hb cor (fun m d _ => hc m d)
  have ins := fun r => bigJFixed_output_insertion Y F i hf hw V hV heq φ b bd hbd C hC
    (fun idx => ⟨_, hc 3 0 idx 0, hs 2 0 (Or.inr le_rfl) idx 0⟩) (φ r)
  constructor
  · intro r t
    let R : B →+ Polynomial (CohomologyRing F) :=
      ((borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm.toAddMonoidHom).comp
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq).toAddMonoidHom
    refine bigJFixed_branch_contraction F hw V φ b bd R
      (bigJFixed_pull_scalars _ (fun _ _ => rfl) _ heq) ?_ δ deg r t ?_
    · intro l
      obtain ⟨L,hL,_,_,hE⟩ := ins l
      exact ⟨fun j => L (bd j), fun j => hL (bd j), hE⟩
    · intro j h
      exact bigJFixed_coord_parity F (fun _ _ => rfl) _ heq φ deg hφ (b j) (δ j)
        (fun k hk => congrArg (fun x : ℕ => x % 2) (Classical.byContradiction fun hn => hk (hb j k hn))) r h
  · intro r
    obtain ⟨L,hL,_,hz,_⟩ := ins r
    exact ⟨fun j => L (bd j), fun j => hL (bd j), hz⟩

/-- A moving moment at a node contracts against the signed dual metric.
The smoothing sign stays outside this sum. -/
theorem bigJFixed_occupied_moment {I : Type} [Fintype I] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → I → Laur) (deg : I → ℕ)
    (E : I → I → Laur)
    (metric : ∀ r t, ∑ j, (-1 : Laur)^δ j * src j r * dual j t = (-1 : Laur)^deg r * E r t)
    (H : Fin N → Laur) (M : I → Laur) (h : ∀ j, H j = ∑ r, src j r * M r) (t : I) :
    ∑ j, (-1 : Laur)^δ j * H j * dual j t =
      ∑ r, (-1 : Laur)^deg r * E r t * M r := by
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← metric, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

end HodgeAtoms
