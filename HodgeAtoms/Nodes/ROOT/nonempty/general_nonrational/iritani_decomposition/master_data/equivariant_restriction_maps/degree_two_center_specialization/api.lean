module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_degree_two
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Two linear maps out of a direct sum with the same components are equal. -/
private theorem toModule_congr {ι : Type} [DecidableEq ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {N : Type} [AddCommGroup N] [Module ℂ N]
    (φ ψ : ∀ i, M i →ₗ[ℂ] N) (h : ∀ i a, φ i a = ψ i a) :
    DirectSum.toModule ℂ ι N φ = DirectSum.toModule ℂ ι N ψ :=
  congrArg _ (funext fun i => LinearMap.ext (h i))

/-- Evaluation of the degree-two Künneth components at `λ = D`: the component of `λ⁰` is kept and
the component of `λ¹` is multiplied by `D`. -/
private theorem kunnethEvaluation_two (Z : Type) [TopologicalSpace Z]
    (D : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    (∀ a : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      (TopCat.of Z).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 0 2 rfl a ((singularCohomologyCupPower (TopCat.of Z) D).val 0) = a) ∧
    (singularCohomologyCupPower (TopCat.of Z) D).val 1 = D := by
  let H : ℕ → Type := fun n =>
    (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  have hpow := (singularCohomologyCupPower (TopCat.of Z) D).property.2.2.1
  refine ⟨fun a => ?_, ?_⟩
  · have h1 := (singularCohomologyCupAlgebra (TopCat.of Z) ℂ).1 2 0 a
      ((singularCohomologyCupPower (TopCat.of Z) D).val 0)
    have h0 : DirectSum.of H 0 ((singularCohomologyCupPower (TopCat.of Z) D).val 0) = 1 :=
      (hpow 0).trans (pow_zero _)
    refine DirectSum.of_injective (β := H) 2 ?_
    refine h1.symm.trans ?_
    exact (congrArg (DirectSum.of H 2 a * ·) h0).trans (mul_one _)
  · refine DirectSum.of_injective (β := H) 2 ?_
    exact (hpow 1).trans (pow_one _)

/-- On a space with trivial action, the specialization `λ = ρ / (r - 1)` sends `x + c λ` to
`x + c ρ / (r - 1)`. -/
private theorem specializeLambdaZ_degree_two (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z]
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of Z)))
    (r : ℕ) (hr : r ≥ 2) (htriv : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) Z 2)
    (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of Z))) (c : ℂ)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) 2
          y =
        ordinaryToBorelCohomology Z htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda Z ℂ) :
    (specializeLambdaZ Z ρ r hr htriv).hom y = x + c • (((r : ℂ) - 1)⁻¹ • ρ) := by
  classical
  let D : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    ((r : ℂ) - 1)⁻¹ • ρ
  refine Eq.trans ?_ (kunneth_evaluation_degree_two Z htriv D x c y h)
  refine DFunLike.congr_fun (congrArg (fun q => LinearMap.comp q
    ((kunnethMapBijective Z htriv ℂ (RingEquiv.refl ℂ)).choose 2 2).symm.toLinearMap) ?_) _
  obtain ⟨h0, h1⟩ := kunnethEvaluation_two Z D
  refine toModule_congr _ _ fun j a => ?_
  obtain ⟨j, hj⟩ := j
  match j, hj with
  | 0, hj => exact (h0 a).symm
  | 1, hj => exact congrArg (fun c => (TopCat.of Z).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom 0 2 2 rfl a c) h1.symm
  | j + 2, hj => exact absurd hj.2 (by omega)

/-- The center Kirwan map `κ_Z` is Borel restriction to the center followed by the
specialization `specializeLambdaZ`; in particular it kills every degree-two class whose
Borel restriction to the center is zero. -/
theorem kappaZ_hom_eq_zero_of_borelRestriction_eq_zero
    (Z W : Over (Spec (CommRingCat.of ℂ))) [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] (iZ : Z ⟶ W)
    (hfix : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map iZ z = Point.map iZ z)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z))))
    (r : ℕ) (hr : r ≥ 2) :
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z) := ⟨continuous_snd⟩
    ∀ w : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ)
        (fun t z => (hfix t z).symm) 2).hom w = 0 →
      ConcreteCategory.hom (kappaZ Z W iZ hfix ρ r hr) w = 0 := by
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z) := ⟨continuous_snd⟩
  intro w hw
  have hfac : kappaZ Z W iZ hfix ρ r hr =
      borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ)
        (fun t z => (hfix t z).symm) 2 ≫
      specializeLambdaZ (ComplexPoint Z) ρ r hr (fun _ _ => rfl) := rfl
  have h0 : ConcreteCategory.hom (specializeLambdaZ (ComplexPoint Z) ρ r hr (fun _ _ => rfl))
      ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap iZ)
        (fun t z => (hfix t z).symm) 2).hom w) = 0 := by
    rw [hw, map_zero]
  rw [hfac]
  exact h0

/-- The center Kirwan map sends a degree-two class whose restriction to the center is `x + c λ` to
`x + c ρ / (r - 1)`. -/
@[blueprint "center_kirwan_map_degree_two"]
theorem kappaZ_of_restriction
    (Z W : Over (Spec (CommRingCat.of ℂ))) [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] (iZ : Z ⟶ W)
    (hfix : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map iZ z = Point.map iZ z)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z))))
    (r : ℕ) (hr : r ≥ 2) :
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ (hf : ∀ (t : ℂˣ) (z : ComplexPoint Z),
        Point.continuousMap iZ (t • z) = t • Point.continuousMap iZ z)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2)
      (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint Z)))) (c : ℂ),
      DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap iZ) hf 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Z)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda (ComplexPoint Z) ℂ →
      ConcreteCategory.hom (kappaZ Z W iZ hfix ρ r hr) ξ = x + c • (((r : ℂ) - 1)⁻¹ • ρ) := by
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  exact fun hf ξ x c h =>
    specializeLambdaZ_degree_two (ComplexPoint Z) ρ r hr (fun _ _ => rfl) _ x c h

/-- The center Kirwan map sends the equivariant parameter `λ` to `ρ / (r - 1)`. -/
@[blueprint "center_kirwan_map_lambda"]
theorem kappaZ_borelLambda
    (Z W : Over (Spec (CommRingCat.of ℂ))) [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] (iZ : Z ⟶ W)
    (hfix : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map iZ z = Point.map iZ z)
    (ρ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z))))
    (r : ℕ) (hr : r ≥ 2) :
    ConcreteCategory.hom (kappaZ Z W iZ hfix ρ r hr) (borelLambda (ComplexPoint W) ℂ 2) =
      ((r : ℂ) - 1)⁻¹ • ρ := by
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  have hf : ∀ (t : ℂˣ) (z : ComplexPoint Z),
      Point.continuousMap iZ (t • z) = t • Point.continuousMap iZ z := fun t z => (hfix t z).symm
  refine (kappaZ_of_restriction Z W iZ hfix ρ r hr hf _ 0 1 ?_).trans ?_
  · refine (congrArg _ (borelRestriction_borelLambda_two _ hf)).trans
      ((of_borelLambda_two (ComplexPoint Z) ℂ).trans ?_)
    exact ((congrArg (· + (1 : ℂ) • borelLambda (ComplexPoint Z) ℂ)
      ((congrArg (ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl)) (map_zero _)).trans
        (map_zero _))).trans ((zero_add _).trans (one_smul ℂ _))).symm
  · rw [zero_add, one_smul]

end HodgeAtoms
