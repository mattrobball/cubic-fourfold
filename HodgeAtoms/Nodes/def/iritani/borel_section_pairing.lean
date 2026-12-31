module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.trivial_weight_one_equivariant_chern_lambda

public section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "⟪" ξ ", " σ "⟫[" Y "]" =>
  (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    (borelApproximation Y 2) ℂ 2 ξ).hom (integralToComplexHomology (borelApproximation Y 2) 2 σ)

/-- If a degree-two class `ξ` restricts to `c λ` at a fixed point, then its pairing with a section
class through that point is `c` times the pairing of `λ` with the base class. -/
theorem borelSection_pairing_of_point_restriction {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}]
    (p : Y) (hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
      ContinuousMap.const PUnit.{1} p (t • q) = t • ContinuousMap.const PUnit.{1} p q)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2) (c : ℂ)
    (hc : (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} p) hp 2).hom ξ =
      c • borelLambda PUnit.{1} ℂ 2)
    (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)) :
    ⟪ξ, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2)).hom σ⟫[Y] =
      c * ⟪borelLambda PUnit.{1} ℂ 2, σ⟫[PUnit.{1}] := by
  rw [← singularKronecker_integralToComplexHomology_naturality
    (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2) ξ σ]
  have h0 : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
      (borelApproximationMap (ContinuousMap.const PUnit.{1} p) hp 2).op).hom ξ =
        c • borelLambda PUnit.{1} ℂ 2 := hc
  rw [h0]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (map_smul ((borelApproximation PUnit.{1} 2).singularKronecker ℂ 2) c
      (borelLambda PUnit.{1} ℂ 2))) _

/-- A degree-two class that pulls back to zero along `m` pairs to zero with every integral class
pushed forward along a map that factors through `m`. -/
theorem singularKronecker_pushforward_eq_zero {V P B : TopCat.{0}} (f : V ⟶ P) (m : P ⟶ B)
    (ξ : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hξ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      m 2).hom ξ = 0) (x : ↑(Singular.Homology ℤ V 2)) :
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) B ℂ 2 ξ).hom
      (integralToComplexHomology B 2
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (f ≫ m)).hom x)) = 0 := by
  rw [← singularKronecker_integralToComplexHomology_naturality (f ≫ m) ξ x]
  have h0 : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
      (f ≫ m).op).hom ξ = 0 := by
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (f ≫ m) 2).hom ξ = 0
    rw [TopCat.singularCohomologyMap_comp]
    exact (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) f 2).hom hξ).trans (map_zero _)
  rw [h0]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (map_zero (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) V ℂ 2))) _

/-- Some integral class of the Borel point pairs to one with `λ` and with the weight-one line. -/
theorem exists_borelPoint_lambda_pairing_one :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ∃ σ₁ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      ⟪borelLambda PUnit.{1} ℂ 2, σ₁⟫[PUnit.{1}] = 1 ∧
      ∀ (ho : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hm : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hc : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) ho hm hc σ₁ = 1 := by
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  have : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  obtain ⟨σ₁, h⟩ := borelPoint_weightOne_pairing_generator
  refine ⟨σ₁, ?_, h⟩
  obtain ⟨ho, hm, hc, he⟩ := trivialWeightOneEquivariantChernLambda (Y := PUnit.{1}) fun _ _ => rfl
  have h1 := h ho hm hc
  rw [equivariantDivisorPairing_apply, he, ← borelLambda_component_two_eq,
    ← DirectSum.apply_eq_component] at h1
  exact h1

end HodgeAtoms
