module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- A last insertion supported on F selects just the nilpotent components whose last evaluation meets F in the ordered fixed partition. -/
theorem bigJFixed_select_output (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {N : ℕ}
    (basis : Fin N → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (value : Bool → ∀ n : ℕ, effectiveNumericalCurveClasses Y.over.hom →
      (Fin n → Fin N) → (Fin n → ℕ) → Laur)
    (hp : IsBigJFixedPartition Y basis value)
    (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) (c : Fin N → Polynomial ℂ) :
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  let supported := fun x : H =>
    ∀ (D : Type) [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
      (_ta : ∀ (t : ℂˣ) (v : D), t • v = v)
      (g : C(D,ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (v : D), g (t • v) = t • g v)
      (_hz : ∀ v, g v ∈ MulAction.fixedPoints ℂˣ (ComplexPoint Y.over)),
      (∀ v q, Point.map i q ≠ g v) → borelCohomologyRingPullback (R := ℂ) g hg x = 0
  supported (∑ l, c l • basis l) →
  IsBigJFixedSelected Y basis F i (∑ l, c l • basis l)
    (fun m d idx k => ∑ l, value true (m+1) d
      (Fin.snoc (α := fun _ => Fin N) idx l) k * (c l).toLaurent) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  refine fun hsupp => ?_
  have hscalar0 : ∀ (M : TopCat.{0})
      (w : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type))),
      bigJFixed_componentScalar M w 0 = 0 := by
    intro M w
    have h := (bigJFixed_component_polynomial M w).1 0 0
    have h2 : bigJFixed_componentScalar M w 0 + bigJFixed_componentScalar M w 0 =
        bigJFixed_componentScalar M w 0 + 0 := by simpa using h.symm
    exact add_left_cancel h2
  apply bigJFixed_selected_of_forall
  refine fun m₀ d hs => ?_
  obtain ⟨h', hh', hj⟩ := bigJFixed_partition_insert Y basis value hp m₀ d hs
  refine ⟨fun j idx k => h' j true idx k c, ?_, ?_⟩
  · intro idx k
    exact hh' true idx k c
  · intro j
    obtain ⟨b, R, hR, actS, ha, o, E, r₁, r₀, hE, hr, hv, fin, I, x, L, coeff, χ, hx, hL,
      hb, hχ, summand, hsu, htc⟩ := hj j
    refine ⟨b, R, hR, actS, ha, o, E, r₁, r₀, hE, hr, hv, fin, I, x, L, coeff, χ, hx, hL,
      hb, hχ, fun cc idx k => summand cc idx k c, ?_, ?_⟩
    · intro idx k
      exact (hsu true idx k c).trans (by simp only [decide_eq_true_eq])
    · intro c'
      obtain ⟨proper, U, π, hπ, he, hh⟩ := htc c'
      refine ⟨proper, U, π, hπ, he, ?_⟩
      let A := complexAlgebraicSpaceRealization.obj U
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      intro pull idx k
      split_ifs with hex
      · exact hh idx k c
      · have hpull0 := hsupp A (fun _ _ => rfl) _ (he (Fin.last m₀))
          (fun v => MulAction.mem_fixedPoints.mpr fun t => (he (Fin.last m₀) t v).symm)
          (fun v q h => hex ⟨v, q, h⟩)
        exact (hh idx k c).trans (by
          try simp only [hpull0, map_zero, mul_zero]
          try rw [hpull0, map_zero, mul_zero]
          exact hscalar0 _ _)

end HodgeAtoms
