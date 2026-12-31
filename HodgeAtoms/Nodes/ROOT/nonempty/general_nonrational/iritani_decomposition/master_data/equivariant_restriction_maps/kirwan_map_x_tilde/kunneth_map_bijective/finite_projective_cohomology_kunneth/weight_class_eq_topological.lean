module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle

import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_public.weightOneLineBundle_holomorphic

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- The weight-one class `λ_n`, built from the exponential-sequence first Chern class, is minus
the complex coefficient image of the topological (Euler-class) first Chern class of the same
weight-one line bundle on `ℂℙⁿ`. -/
theorem weightOneChernClass_eq_neg_topological (n : ℕ) :
    weightOneChernClass n =
      -complexIntegralClass (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2
        ((cochainModelComparison ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2).inv
          (integralLineFirstChernClass
            (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
            (Module.finrank_self ℂ))) := by
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
  let := ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ)
    (TauCeti.ComplexProjectiveSpace n)
  let := weightOneLineBundle_holomorphic n
  let : VectorBundle ℝ ℂ (weightOneLineBundle n).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (weightOneLineBundle n).Fiber
  have hc1 := complexLineBundleC1_eq_geometricEuler n (TauCeti.ComplexProjectiveSpace n)
    (weightOneLineBundle n).Fiber
  have hneg : ∀ a, complexIntegralClass P 2 (-a) = -complexIntegralClass P 2 a := by
    intro a
    simp only [complexIntegralClass, map_neg]
    erw [map_neg]
    exact (congrArg (ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P).1 2).hom)
        (map_neg (ConcreteCategory.hom ((rationalToComplexBettiCoefficients P).val.2.1 2)) _)).trans
      (map_neg (ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ P).1 2).hom) _)
  have hlam : weightOneChernClass n = complexIntegralClass P 2
      (integralFirstChernClass n (TauCeti.ComplexProjectiveSpace n)
        (weightOneLineBundle n).Fiber) := weightOneChernClass_def n
  dsimp only at hc1
  set c1 := integralFirstChernClass n (TauCeti.ComplexProjectiveSpace n)
    (weightOneLineBundle n).Fiber with hc1def
  set E := integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace n) ℂ
    (weightOneLineBundle n).Fiber (Module.finrank_self ℂ)
  rw [geometricLineEulerClass_def] at hc1
  have hinvE : (cochainModelComparison ℤ P 2).inv (-E) = c1 := by
    rw [← hc1]
    exact ConcreteCategory.congr_hom (cochainModelComparison ℤ P 2).hom_inv_id c1
  have hinvE' : (cochainModelComparison ℤ P 2).inv E = -c1 := by
    have h := (map_neg (ConcreteCategory.hom (cochainModelComparison ℤ P 2).inv) E).symm.trans hinvE
    exact neg_eq_iff_eq_neg.mp h
  change _ = -complexIntegralClass P 2 ((cochainModelComparison ℤ P 2).inv
    (integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace n) ℂ
      (weightOneLineBundle n).Fiber (Module.finrank_self ℂ)))
  rw [hinvE', hneg, neg_neg, hlam]

/-- The weight-one class `λ_n`, built from the exponential-sequence first Chern class, equals up to
sign the complex coefficient image of the topological (Euler-class) first Chern class of the same
weight-one line bundle on `ℂℙⁿ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_class_eq_topological"]
theorem weightOneChernClass_eq_or_neg_topological (n : ℕ) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let t : P.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      complexIntegralClass P 2
        ((cochainModelComparison ℤ P 2).inv
          (integralLineFirstChernClass
            (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
            (Module.finrank_self ℂ)))
    weightOneChernClass n = t ∨ weightOneChernClass n = -t := by
  intro P t
  exact Or.inr (weightOneChernClass_eq_neg_topological n)

end HodgeAtoms
