module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.Cap.Naturality
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_to_rat
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.coefficient_cohomology
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api

public section

open CategoryTheory MonoidalCategory AlgebraicTopology AlgebraicTopology.Singular

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- The standard cap product commutes with the change of coefficients from `ℤ` to `ℚ`:
capping the rational images of an integral cohomology class and an integral homology
class gives the rational image of the integral cap product. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_coefficient_change"]
theorem cap_coefficient_change (X : TopCat.{0}) (p q : ℕ)
    (a : Cohomology ℤ X p) (z : Homology ℤ X (p + q)) :
    standardCapCohomologyLinear ℚ X p q (integralToRationalCohomology X p a)
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X (p + q) z) =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X q
        (standardCapCohomologyLinear ℤ X p q a z) := by
  obtain ⟨AQ, BQ, cscQ, hscQ, hAQ, hcapQ, hBQ⟩ :=
    capCoefficientComparisonStrong ℚ X p q
  obtain ⟨AZ, BZ, cscZ, hscZ, hAZ, hcapZ, hBZ⟩ :=
    capCoefficientComparisonStrong ℤ X p q
  let zU : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X :=
    (TauCeti.uliftIntHomologyIso X (p + q)).inv z
  have hzU : (TauCeti.uliftIntHomologyIso X (p + q)).hom zU = z :=
    ConcreteCategory.congr_hom (TauCeti.uliftIntHomologyIso X (p + q)).inv_hom_id z
  -- coefficient change along ℤ → ℤ is the identity on homology
  have htoZ : ∀ (k : ℕ) (y : Homology ℤ X k),
      (generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 X k y = y := by
    intro k y
    have h11 := (generalChainCoefficientChange.2.1
      (Int.castRingHom ℤ)).2.2.2.2.2.2.2.2.2.2.1 X k
    rw [h11]
    simp
    have hchainid : ((generalChainCoefficientChange.1
        (Int.castRingHom ℤ)).2.1 X).f k = 𝟙 _ := by
      refine ((TopCat.toSSet.obj X).isColimitChainComplexXCofan
        (ModuleCat.of ℤ ℤ) k).hom_ext fun ⟨σ⟩ => ?_
      change (TopCat.toSSet.obj X).ιChainComplex σ ≫
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X).f k =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ 𝟙 _
      rw [CategoryTheory.Category.comp_id]
      have hc3 := (generalChainCoefficientChange.2.1
        (Int.castRingHom ℤ)).2.2.1 X k σ
      rw [hc3]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      have hc1 := (generalChainCoefficientChange.2.1
        (Int.castRingHom ℤ)).1 a
      change ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
          ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ)).hom
          (((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).1).hom a) =
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a
      rw [hc1]
      rfl
    obtain ⟨ψ, hψ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
      (SingularChainComplex ℤ X) k y
    rw [← hψ]
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k) ψ
    have hpi_map : (((SingularChainComplex ℤ X).sc k).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ ≫
          (((SingularChainComplex ℤ X).sc k).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom =
        (((SingularChainComplex ℤ X).sc k).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
            (((SingularChainComplex ℤ X).sc k).homologyπ) := by
      let h := ((SingularChainComplex ℤ X).sc k).leftHomologyData
      exact (congrArg ((((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ ≫ ·)
          (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))))).trans <|
        (CategoryTheory.Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map h.homologyIso.inv)
          (h.map (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ_comp_homologyIso_hom).trans <|
          (CategoryTheory.Category.assoc _ _ _).trans <|
          (congrArg ((h.map (ModuleCat.restrictScalars (Int.castRingHom ℤ))).cyclesIso.hom ≫ ·)
            ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
              ((congrArg (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
                  h.π_comp_homologyIso_inv).trans
                (CategoryTheory.Functor.map_comp _ _ _)))).trans <|
          (CategoryTheory.Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
              (((SingularChainComplex ℤ X).sc k).homologyπ))
            (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h
              (ModuleCat.restrictScalars (Int.castRingHom ℤ)))).symm
    have h2 := ConcreteCategory.congr_hom hpi_map
      (HomologicalComplex.cyclesMap
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k ψ)
    change (HomologicalComplex.homologyMap
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom
          (((SingularChainComplex ℤ X).homologyπ k).hom ψ) =
        (((SingularChainComplex ℤ X).sc k).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ.hom
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ) at h1
    change (((SingularChainComplex ℤ X).sc k).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
          ((((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ.hom
            ((HomologicalComplex.cyclesMap
              ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ)) =
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
          (((SingularChainComplex ℤ X).sc k).homologyπ)).hom
          ((((SingularChainComplex ℤ X).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
            ((HomologicalComplex.cyclesMap
              ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ)) at h2
    have hψF : (((SingularChainComplex ℤ X).sc k).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ) =
        ψ := by
      apply (ModuleCat.mono_iff_injective
        ((SingularChainComplex ℤ X).sc k).iCycles).1 inferInstance
      have hi1 := ConcreteCategory.congr_hom
        (((SingularChainComplex ℤ X).sc k).mapCyclesIso_hom_iCycles
          (ModuleCat.restrictScalars (Int.castRingHom ℤ)))
        ((HomologicalComplex.cyclesMap
          ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ)
      change (((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom
          ((((SingularChainComplex ℤ X).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
            ((HomologicalComplex.cyclesMap
              ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ)) =
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
          (((SingularChainComplex ℤ X).sc k).iCycles)).hom
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ) at hi1
      have hi2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k) ψ
      change (((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ) =
        (((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X).f k).hom
          (((SingularChainComplex ℤ X).sc k).iCycles.hom ψ) at hi2
      change (((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom
          ((((SingularChainComplex ℤ X).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
            ((HomologicalComplex.cyclesMap
              ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ)) =
        (((SingularChainComplex ℤ X).sc k).iCycles).hom ψ
      rw [hi1]
      change (((SingularChainComplex ℤ X).sc k).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom ψ) =
        (((SingularChainComplex ℤ X).sc k).iCycles).hom ψ
      rw [hi2]
      exact ConcreteCategory.congr_hom hchainid
        ((((SingularChainComplex ℤ X).sc k).iCycles).hom ψ)
    change (((SingularChainComplex ℤ X).sc k).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
          ((HomologicalComplex.homologyMap
            ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.1 X) k).hom
            (((SingularChainComplex ℤ X).homologyπ k).hom ψ)) =
        ((SingularChainComplex ℤ X).homologyπ k).hom ψ
    rw [h1, h2, hψF]
    rfl
  -- cohomology naturality, step A: AQ of the rational class is the cast of the
  -- model-comparison integral class, via coefficientCohomologyAiso_apply
  have hA : AQ (integralToRationalCohomology X p a) =
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))) p).hom
        ((cochainModelComparison ℤ X p).hom a) := by
    rw [hAQ]
    exact coefficientCohomologyAiso_apply X p a cscQ hscQ
  -- step B: AZ a is the model-comparison integral class
  have hAZeq : AZ a = (cochainModelComparison ℤ X p).hom a := by
    obtain ⟨ψ, hψ⟩ := (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatHomologyClass_surjective
      ((cochainCohomologyEquiv ℤ X p).symm a)
    let ψcyc : (((SingularChainComplex ℤ X).sc p).linearDual).cycles :=
      (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatCyclesIso.inv.hom ψ
    have hψpi : (((SingularChainComplex ℤ X).sc p).linearDual).homologyπ.hom ψcyc =
        (cochainCohomologyEquiv ℤ X p).symm a := by
      have h1 := (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
      have h2 : (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatCyclesIso.inv ≫
            (((SingularChainComplex ℤ X).sc p).linearDual).homologyπ =
          (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatLeftHomologyData.π ≫
            (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatHomologyIso.inv := by
        rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, Iso.eq_comp_inv]
        exact h1
      have h3 := ConcreteCategory.congr_hom h2 ψ
      change (((SingularChainComplex ℤ X).sc p).linearDual).homologyπ.hom ψcyc =
        (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatHomologyClass ψ at h3
      exact h3.trans hψ
    have hψi : (((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc = ψ.1 :=
      ConcreteCategory.congr_hom
        (((SingularChainComplex ℤ X).sc p).linearDual).moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles ψ
    have hpi_map : ((((SingularChainComplex ℤ X).sc p).linearDual).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ ≫
          ((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom =
        ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
            ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ) := by
      let h := (((SingularChainComplex ℤ X).sc p).linearDual).leftHomologyData
      exact (congrArg (((((SingularChainComplex ℤ X).sc p).linearDual).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ ≫ ·)
          (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))))).trans <|
        (CategoryTheory.Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map h.homologyIso.inv)
          (h.map (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ_comp_homologyIso_hom).trans <|
          (CategoryTheory.Category.assoc _ _ _).trans <|
          (congrArg ((h.map (ModuleCat.restrictScalars (Int.castRingHom ℤ))).cyclesIso.hom ≫ ·)
            ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
              ((congrArg (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
                  h.π_comp_homologyIso_inv).trans
                (CategoryTheory.Functor.map_comp _ _ _)))).trans <|
          (CategoryTheory.Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ (ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
              ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ))
            (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h
              (ModuleCat.restrictScalars (Int.castRingHom ℤ)))).symm
    let ΦF : ((((SingularChainComplex ℤ X).sc p).linearDual).map
        (ModuleCat.restrictScalars (Int.castRingHom ℤ))).cycles :=
      ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv.hom ψcyc
    let AZcyc : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℤ)).cycles p) :=
      (ShortComplex.cyclesMap cscZ.hom).hom ΦF
    have hcycΦ : ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom ΦF = ψcyc :=
      ConcreteCategory.congr_hom
        ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv_hom_id ψcyc
    have hmap : ((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv.hom
          ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ.hom ψcyc) =
        ((((SingularChainComplex ℤ X).sc p).linearDual).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ.hom ΦF := by
      have h := ConcreteCategory.congr_hom hpi_map ΦF
      simp only [ConcreteCategory.comp_apply] at h
      rw [hcycΦ] at h
      have hrfl : ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
            ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ)).hom ψcyc =
          ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ).hom ψcyc := rfl
      rw [hrfl] at h
      have h2 := congrArg (fun t => ((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv.hom t) h
      have hid : ((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv.hom
          (((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom
            (((((SingularChainComplex ℤ X).sc p).linearDual).map
              (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ.hom ΦF)) =
          (((((SingularChainComplex ℤ X).sc p).linearDual).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).homologyπ.hom ΦF) :=
        ConcreteCategory.congr_hom
          ((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom_inv_id _
      rw [hid] at h2
      exact h2.symm
    have hAZcycπ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℤ)).homologyπ p).hom AZcyc = AZ a := by
      rw [hAZ, ← hψpi]
      have hAiso : (((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
              (ModuleCat.restrictScalars (Int.castRingHom ℤ))).symm ≪≫
            ShortComplex.homologyMapIso cscZ).hom.hom
          ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ.hom ψcyc) =
        (ShortComplex.homologyMapIso cscZ).hom.hom
          (((((SingularChainComplex ℤ X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).inv.hom
            ((((SingularChainComplex ℤ X).sc p).linearDual).homologyπ.hom ψcyc)) := rfl
      rw [hAiso, hmap, ShortComplex.homologyMapIso_hom]
      exact (ConcreteCategory.congr_hom
        (ShortComplex.homologyπ_naturality cscZ.hom) ΦF).symm
    have hφequiv : (cochainCohomologyEquiv ℤ X p).symm a =
        (ShortComplex.homologyMap
          (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).hom).hom a := by
      simp [AlgebraicTopology.Singular.cochainCohomologyEquiv,
        CategoryTheory.ShortComplex.homologyMapIso_hom]
    have ha : a = (ShortComplex.homologyMap
          (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).inv).hom
          ((cochainCohomologyEquiv ℤ X p).symm a) := by
      rw [hφequiv]
      have hcomp : (ShortComplex.homologyMap
            (HomologicalComplex.linearDualCochainComplexScIso
              (SingularChainComplex ℤ X) p).hom) ≫
          (ShortComplex.homologyMap
            (HomologicalComplex.linearDualCochainComplexScIso
              (SingularChainComplex ℤ X) p).inv) = 𝟙 _ := by
        rw [← ShortComplex.homologyMap_comp, Iso.hom_inv_id,
          ShortComplex.homologyMap_id]
      have h := ConcreteCategory.congr_hom hcomp a
      simp only [ConcreteCategory.comp_apply] at h
      exact h.symm
    let ψ1 : ((SingularChainComplex ℤ X).linearDualCochainComplex.cycles p) :=
      (ShortComplex.cyclesMap
        (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p).inv).hom ψcyc
    let ψ2 : ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ)).cycles p) :=
      (HomologicalComplex.cyclesMap (bettiHcCochainIso ℤ X).symm.hom p).hom ψ1
    have hmodelπ : ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ)).homologyπ p).hom ψ2 =
        (cochainModelComparison ℤ X p).hom a := by
      rw [cochainModelComparison_eq_homologyMapIso,
        HomologicalComplex.homologyMapIso_hom, ha, ← hψpi]
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (bettiHcCochainIso ℤ X).symm.hom p) ψ1
      simp only [ConcreteCategory.comp_apply] at h1
      have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality
        (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p).inv) ψcyc
      simp only [ConcreteCategory.comp_apply] at h2
      rw [h2]
      exact h1.symm
    let ΦFi : ((((SingularChainComplex ℤ X).sc p).linearDual).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).X₂ :=
        ((((SingularChainComplex ℤ X).sc p).linearDual).map
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom ΦF
    have hcycAZ : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℤ)).sc p).iCycles.hom AZcyc =
        cscZ.hom.τ₂.hom ΦFi :=
      ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i cscZ.hom) ΦF
    have hcycmodel : ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℤ)).sc p).iCycles.hom ψ2 =
        (bettiHcCochainIso ℤ X).symm.hom.f p
          ((HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).inv.τ₂.hom
            ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc)) := by
      have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
        (bettiHcCochainIso ℤ X).symm.hom p) ψ1
      simp only [ConcreteCategory.comp_apply] at h1
      have hψ1def : ψ1 = (ShortComplex.cyclesMap
          (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).inv).hom ψcyc := rfl
      rw [hψ1def] at h1
      have h2 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i
        (HomologicalComplex.linearDualCochainComplexScIso
          (SingularChainComplex ℤ X) p).inv) ψcyc
      simp only [ConcreteCategory.comp_apply] at h2
      exact h1.trans (congrArg _ h2)
    have hhomψ : ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))).hom.hom ψcyc = ψcyc := by
      apply (ModuleCat.mono_iff_injective
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
          ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles))).1 inferInstance
      have h := ConcreteCategory.congr_hom
        ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso_hom_iCycles
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))) ψcyc
      exact h
    have hΦFeq : ΦF = ψcyc :=
      ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom ℤ))).toLinearEquiv.injective
        (hcycΦ.trans hhomψ.symm)
    have hΦFi : ΦFi =
        ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc) := by
      have h := ConcreteCategory.congr_hom
        ((((SingularChainComplex ℤ X).sc p).linearDual).mapCyclesIso_hom_iCycles
          (ModuleCat.restrictScalars (Int.castRingHom ℤ))) ΦF
      simp only [ConcreteCategory.comp_apply] at h
      rw [hcycΦ, hΦFeq] at h
      have hrfl : ((ModuleCat.restrictScalars (Int.castRingHom ℤ)).map
            ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles)).hom ψcyc =
          ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc) := rfl
      rw [hrfl] at h
      show ((((SingularChainComplex ℤ X).sc p).linearDual).map
            (ModuleCat.restrictScalars (Int.castRingHom ℤ))).iCycles.hom ΦF =
          ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc)
      rw [hΦFeq]
      exact h
    have hvalAZ : ∀ σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk p)),
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          cscZ.hom.τ₂.hom ΦFi).hom 1) =
        (ModuleCat.ofHom ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc)).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1) := by
      intro σ
      have h := hscZ (cscZ.hom.τ₂.hom ΦFi) σ
      have hinv : cscZ.inv.τ₂.hom (cscZ.hom.τ₂.hom ΦFi) = ΦFi := by
        have hh := ConcreteCategory.congr_hom (congrArg (fun f => f.τ₂) cscZ.hom_inv_id) ΦFi
        change cscZ.inv.τ₂.hom (cscZ.hom.τ₂.hom ΦFi) = ΦFi at hh
        exact hh
      rw [hinv, hΦFi] at h
      rw [hΦFi]
      exact h.symm
    have hvalmodel : ∀ σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk p)),
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          (bettiHcCochainIso ℤ X).symm.hom.f p
            ((HomologicalComplex.linearDualCochainComplexScIso
              (SingularChainComplex ℤ X) p).inv.τ₂.hom
              ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc))).hom 1) =
        (ModuleCat.ofHom ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc)).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1) := by
      intro σ
      rfl
    have hcochain : cscZ.hom.τ₂.hom ΦFi =
        (bettiHcCochainIso ℤ X).symm.hom.f p
          ((HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex ℤ X) p).inv.τ₂.hom
            ((((SingularChainComplex ℤ X).sc p).linearDual).iCycles.hom ψcyc)) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      have hr : r = r • (1 : ℤ) := by simp
      rw [hr, map_smul, map_smul, hvalAZ, hvalmodel]
    have hcycEq : AZcyc = ψ2 := by
      apply (ModuleCat.mono_iff_injective
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℤ)).sc p).iCycles).1 inferInstance
      rw [hcycAZ, hcycmodel, hcochain]
    rw [← hAZcycπ, ← hmodelπ]
    exact congrArg _ hcycEq
  have hnat : AQ (integralToRationalCohomology X p a) =
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))) p).hom (AZ a) := by
    rw [hA, hAZeq]
  let z1 : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj X :=
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).map
      TauCeti.uliftIntIso.hom).app X).hom zU
  -- ULift-to-unit cap bridge, for either coefficient module
  have hbridge : ∀ (Pmod : ModuleCat.{0} ℤ)
      (α : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ Pmod p),
      (X.singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          ((Pmod ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
            (ρ_ Pmod).hom) p q (p + q) rfl α).hom zU =
        (X.singularCap ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (ρ_ Pmod).hom
          p q (p + q) rfl α).hom z1 := by
    intro Pmod α
    have hf : TauCeti.uliftIntIso.hom =
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom := by
      congr 1
      apply CategoryTheory.Iso.ext
      ext x
      rw [TauCeti.uliftIntIso_hom_apply]
      simp
    have hu : TauCeti.uliftIntIso.hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv =
        (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv ≫
          ((𝟙 (𝟙_ (ModuleCat.{0} ℤ))) ⊗ₘ TauCeti.uliftIntIso.hom) :=
      CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality TauCeti.uliftIntIso.hom
    have hμ : ((𝟙 Pmod) ▷ (ModuleCat.of ℤ (ULift.{0} ℤ))) ≫
          ((Pmod ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
            (ρ_ Pmod).hom) =
        (Pmod ◁ TauCeti.uliftIntIso.hom) ≫ (ρ_ Pmod).hom ≫ (𝟙 Pmod) := by
      rw [hf]
      simp
    have h := TopCat.singularCap_coefficient_naturality X ℤ
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
      (ρ_ Pmod).hom
      ((Pmod ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫ (ρ_ Pmod).hom)
      (𝟙 _) TauCeti.uliftIntIso.hom TauCeti.uliftIntIso.hom
      (𝟙 _) (𝟙 _) hu hμ p q (p + q) rfl α
    rw [TopCat.singularCohomologyChainCoefficientMap_id] at h
    have hz := ConcreteCategory.congr_hom h zU
    simpa using hz
  have hbridgeQ := hbridge (ModuleCat.of ℤ ℚ) (AQ (integralToRationalCohomology X p a))
  have hbridgeZ := hbridge (ModuleCat.of ℤ ℤ) (AZ a)
  apply BQ.injective
  have hL := hcapQ (integralToRationalCohomology X p a) zU
  rw [hzU] at hL
  have hR := hBQ (standardCapCohomologyLinear ℤ X p q a z)
  have hcapZ' := hcapZ a zU
  rw [hzU, htoZ] at hcapZ'
  have hBZ' := hBZ (standardCapCohomologyLinear ℤ X p q a z)
  rw [htoZ] at hBZ'
  have hTC := capToRatTC X p q (AZ a) z1
  have hfun : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))).app X).hom
        (BZ (standardCapCohomologyLinear ℤ X p q a z)) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ) ∘ₗ
          ULift.moduleEquiv.toLinearMap))).app X).hom
        ((TauCeti.uliftIntHomologyIso X q).inv
          (standardCapCohomologyLinear ℤ X p q a z)) := by
    rw [hBZ']
    have hcc : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ) ∘ₗ
            ULift.moduleEquiv.toLinearMap))) =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (1 : ℤ) ∘ₗ
            ULift.moduleEquiv.toLinearMap))) ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))) := by
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp
    rw [hcc, CategoryTheory.NatTrans.comp_app]
    rfl
  rw [hL, hbridgeQ, hnat, hTC, ← hbridgeZ, ← hcapZ', hfun, hR]

end HodgeAtoms
