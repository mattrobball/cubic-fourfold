module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.complex_integral_class_ulift_coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Chern classes and the change from integral to complex coefficients
-/

public section

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex image of the first Chern class of a holomorphic line bundle is the negative of the
complex image of its topological first Chern class. -/
theorem complexIntegralClass_integralFirstChernClass_eq
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    complexIntegralClass (TopCat.of M) 2 (integralFirstChernClass d M L) =
      -singularCohomologyULiftEquiv ℂ (TopCat.of M) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of M)).1.2 2
          (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ))) := by
  have : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L
  have h1 := complexLineBundleC1_eq_geometricEuler d M L
  dsimp only at h1
  rw [geometricLineEulerClass_def, integralLineFirstChernClass_eq] at h1
  have h2 : integralFirstChernClass d M L = -(cochainModelComparison ℤ (TopCat.of M) 2).inv.hom
      (singularCohomologyULiftEquiv ℤ (TopCat.of M) 2
        (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ))) := by
    refine (ConcreteCategory.congr_hom
      (cochainModelComparison ℤ (TopCat.of M) 2).hom_inv_id _).symm.trans ?_
    refine (congrArg (cochainModelComparison ℤ (TopCat.of M) 2).inv.hom h1).trans ?_
    exact map_neg (cochainModelComparison ℤ (TopCat.of M) 2).inv.hom _
  rw [h2, complexIntegralClass_neg,
    complexIntegralClass_inv_cochainModelComparison_uliftEquiv]
  rfl

/-- Naturality of the identification of the two forms of complex coefficients. -/
private theorem singularCohomologyMap_singularCohomologyULiftEquiv {X Y : TopCat.{0}} (g : X ⟶ Y)
    (n : ℕ) (w : Y.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g n).hom
        (singularCohomologyULiftEquiv ℂ Y n w) =
      singularCohomologyULiftEquiv ℂ X n
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
            (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n).hom w) := by
  rw [singularCohomologyULiftEquiv_apply, singularCohomologyULiftEquiv_apply]
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((singularCochainULiftIso_naturality ℂ g).2 n)) w
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h.symm

/-- Naturality of the change from integral to complex coefficients, before the identification of
the two forms of complex coefficients. -/
private theorem singularCohomologyMap_singularCoefficientChange {X Y : TopCat.{0}} (g : X ⟶ Y)
    (n : ℕ) (z : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
        (M := ModuleCat.of ℂ (ULift.{0} ℂ)) g n).hom
        ((singularCoefficientChange (Int.castRingHom ℂ) Y).1.2 n z) =
      (singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g n z) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((singularCoefficientChange_naturality (Int.castRingHom ℂ) g).2 n)) z
  exact h.symm

/-- Naturality of the change from integral to complex coefficients. -/
theorem singularCohomologyMap_uliftEquiv_coefficientChange {X Y : TopCat.{0}} (g : X ⟶ Y)
    (n : ℕ) (z : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g n).hom
        (singularCohomologyULiftEquiv ℂ Y n
          ((singularCoefficientChange (Int.castRingHom ℂ) Y).1.2 n z)) =
      singularCohomologyULiftEquiv ℂ X n
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 n
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
            (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g n z)) :=
  (singularCohomologyMap_singularCohomologyULiftEquiv g n _).trans
    (congrArg (singularCohomologyULiftEquiv ℂ X n)
      (singularCohomologyMap_singularCoefficientChange g n z))

end HodgeAtoms
