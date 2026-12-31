module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Other.AlgebraicTopology.Singular.Cap.Naturality
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard_bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.integral_cochain_comparison
import HodgeAtoms.Nodes.def.concept.poincare_dual.cap_coefficient_comparison
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import Other.AlgebraicTopology.Singular.CochainCohomologyEquiv
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.Int

@[expose] public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits MonoidalCategory Bundle

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- The Tau Ceti singular cap product with lifted integral coefficients, transported along
the lift isomorphism on homology coefficients, equals the singular cap product with integral
coefficients applied to the transported cochain class and the transported homology class. -/
theorem capStdBridgeULift (X : TopCat.{0}) (p q : ℕ)
    (a : X.singularCohomology ZZ ℤ ZZ p)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).obj ZZ).obj X) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        TauCeti.uliftIntIso.hom).app X).hom
      ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z) =
    (X.singularCap ℤ (λ_ (ModuleCat.of ℤ ℤ)).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
        p q (p+q) rfl
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom a)).hom
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
        TauCeti.uliftIntIso.hom).app X).hom z) := by
  have hu : TauCeti.uliftIntIso.inv ≫ (ρ_ ZZ).inv =
      (λ_ (ModuleCat.of ℤ ℤ)).inv ≫
        (TauCeti.uliftIntIso.inv ⊗ₘ (𝟙 (ModuleCat.of ℤ ℤ))) := by
    rw [CategoryTheory.MonoidalCategory.rightUnitor_inv_naturality]
    have hu' : (ρ_ (ModuleCat.of ℤ ℤ)).inv = (λ_ (ModuleCat.of ℤ ℤ)).inv := by
      change (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv = (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
      exact (unitors_inv_equal (C := ModuleCat.{0} ℤ)).symm
    rw [hu']
    rfl
  have hμ : (TauCeti.uliftIntIso.hom ▷ (ModuleCat.of ℤ ℤ)) ≫ (ρ_ (ModuleCat.of ℤ ℤ)).hom =
      (ZZ ◁ (𝟙 (ModuleCat.of ℤ ℤ))) ≫ (ρ_ ZZ).hom ≫ TauCeti.uliftIntIso.hom := by
    have hnat : (TauCeti.uliftIntIso.hom ▷ (ModuleCat.of ℤ ℤ)) ≫
        (ρ_ (ModuleCat.of ℤ ℤ)).hom =
        (ρ_ ZZ).hom ≫ TauCeti.uliftIntIso.hom :=
      CategoryTheory.MonoidalCategory.rightUnitor_naturality TauCeti.uliftIntIso.hom
    rw [hnat]
    simp only [MonoidalCategory.whiskerLeft_id, CategoryTheory.Category.id_comp]
  have h := TopCat.singularCap_coefficient_naturality X ℤ
    (ρ_ ZZ).inv (show (ModuleCat.of ℤ ℤ) ⟶ (ModuleCat.of ℤ ℤ) ⊗ (ModuleCat.of ℤ ℤ) from
      (λ_ (ModuleCat.of ℤ ℤ)).inv)
    (ρ_ ZZ).hom (show (ModuleCat.of ℤ ℤ) ⊗ (ModuleCat.of ℤ ℤ) ⟶ (ModuleCat.of ℤ ℤ) from
      (ρ_ (ModuleCat.of ℤ ℤ)).hom)
    TauCeti.uliftIntIso.inv (𝟙 _) TauCeti.uliftIntIso.inv TauCeti.uliftIntIso.hom
    TauCeti.uliftIntIso.hom hu hμ p q (p+q) rfl a
  have hclass : (ConcreteCategory.hom (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ
          TauCeti.uliftIntIso.hom) p))
      ((ConcreteCategory.hom (X.singularCohomologyChainCoefficientMap ℤ ZZ
          TauCeti.uliftIntIso.inv p)) a) =
      (ConcreteCategory.hom
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ X).1 p).hom) a := by
    have h1 : (ConcreteCategory.hom (X.singularCohomologyChainCoefficientMap ℤ ZZ
          TauCeti.uliftIntIso.inv p)) a =
        (ConcreteCategory.hom (X.singularCohomologyChainCoefficientIso ℤ ZZ
          TauCeti.uliftIntIso.symm p).hom) a := by
      rw [TopCat.singularCohomologyChainCoefficientIso_hom]
      rfl
    rw [h1]
    have h2 := ConcreteCategory.congr_hom (singularCochainULiftIso_int_hom X p) a
    exact (ConcreteCategory.comp_apply _ _ a).symm.trans h2.symm
  let z1 := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
    TauCeti.uliftIntIso.hom).app X).hom z
  have hz := ConcreteCategory.congr_hom h z1
  erw [hclass] at hz
  have hz' : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
      TauCeti.uliftIntIso.inv).app X).hom z1 = z := by
    dsimp [z1]
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.NatTrans.comp_app,
      ← CategoryTheory.Functor.map_comp, TauCeti.uliftIntIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hz'' : ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p+q)).map
        TauCeti.uliftIntIso.inv).app X) ≫
        X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        TauCeti.uliftIntIso.hom).app X).hom z1 =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        TauCeti.uliftIntIso.hom).app X).hom
        ((X.singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom p q (p+q) rfl a).hom z) := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz']
  erw [hz''] at hz
  exact hz.symm

end HodgeAtoms
