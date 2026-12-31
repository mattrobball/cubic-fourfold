module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import Mathlib.Topology.VectorBundle.Constructions
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.trivial_weight_one_equivariant_chern_lambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- Some integral class of the Borel construction of a point pairs to one with `λ`, and it pairs to
one with the weight-one trivial line bundle. -/
@[blueprint "borel_point_lambda_generator"]
theorem exists_borelPoint_lambda_generator :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation PUnit.{1} 2) ℂ 2 (borelLambda PUnit.{1} ℂ 2)).hom
          (integralToComplexHomology (borelApproximation PUnit.{1} 2) 2 σ) = 1 ∧
      ∀ (hρ_one₀ : ∀ (y : PUnit.{1}) (v : ℂ),
          (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
        (hρ_mul₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
          (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
            ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
              ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
        (hρ_cont₀ : Continuous (fun q : ℂˣ × TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
          (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
            TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
        equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
          (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) hρ_one₀ hρ_mul₀ hρ_cont₀ σ = 1 := by
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  obtain ⟨σ, hσ⟩ := borelPoint_weightOne_pairing_generator
  refine ⟨σ, ?_, hσ⟩
  obtain ⟨h1, h2, h3, h⟩ :=
    trivialWeightOneEquivariantChernLambda (Y := PUnit.{1}) (fun _ _ => rfl)
  have hl : equivariantFirstChernClass PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1 h2 h3 = borelLambda PUnit.{1} ℂ 2 :=
    h.trans (borelLambda_component_two_eq PUnit.{1}).symm
  have h4 := hσ h1 h2 h3
  rw [equivariantDivisorPairing_apply, hl] at h4
  exact h4

/-- The pairing of a degree-two equivariant class with the constant section at a point of a fixed
locus is its coefficient of `λ` on that locus, times the pairing of `λ` on a point. -/
@[blueprint "borel_section_degree_two_pairing"]
theorem borelSection_pairing_of_restriction {F Y : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (i : C(F, Y)) (hi : ∀ (t : ℂˣ) (a : F), i (t • a) = t • i a) (a : F)
    (hsec : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} (i a) (t • p) = t • ContinuousMap.const PUnit.{1} (i a) p)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (hξ : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) i hi 2).hom ξ) =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ)
    (σ : ↑(Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2)) :
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation Y 2) ℂ 2 ξ).hom
      (integralToComplexHomology (borelApproximation Y 2) 2
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const PUnit.{1} (i a)) hsec 2)).hom σ)) =
    c * (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation PUnit.{1} 2) ℂ 2 (borelLambda PUnit.{1} ℂ 2)).hom
      (integralToComplexHomology (borelApproximation PUnit.{1} 2) 2 σ) := by
  have ha : ∀ (t : ℂˣ) (p : PUnit.{1}),
      ContinuousMap.const PUnit.{1} a (t • p) = t • ContinuousMap.const PUnit.{1} a p :=
    fun t _ => (htriv t a).symm
  have h1 : (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} (i a)) hsec 2).hom ξ
      = c • borelLambda PUnit.{1} ℂ 2 :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (borelRestriction_comp (ModuleCat.of ℂ ℂ) i hi
      (ContinuousMap.const PUnit.{1} a) ha 2)) ξ).trans
      (borelRestriction_point_degree_two F htriv a ha _ x c hξ)
  refine (singularKronecker_integralToComplexHomology_naturality
    (borelApproximationMap (ContinuousMap.const PUnit.{1} (i a)) hsec 2) ξ σ).symm.trans ?_
  refine (congrArg (fun q => (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelApproximation PUnit.{1} 2) ℂ 2 q).hom
      (integralToComplexHomology (borelApproximation PUnit.{1} 2) 2 σ)) h1).trans ?_
  exact congrArg (fun q => q.hom (integralToComplexHomology (borelApproximation PUnit.{1} 2) 2 σ))
    (map_smul (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelApproximation PUnit.{1} 2) ℂ 2) c (borelLambda PUnit.{1} ℂ 2))

end HodgeAtoms
