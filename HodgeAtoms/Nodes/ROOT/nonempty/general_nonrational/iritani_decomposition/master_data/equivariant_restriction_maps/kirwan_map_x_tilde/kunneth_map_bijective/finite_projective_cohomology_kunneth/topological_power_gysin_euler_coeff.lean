module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- Coefficient change commutes with the Euler class construction for a general pair map
into the ambient space of a pair: forget supports, then pull back. -/
@[blueprint "topological_power_gysin_euler_coeff"]
theorem singularCohomologyMap_singularCohomologyπ_singularRelativeCoefficientChange
    {k k' : Type} [CommRing k] [CommRing k'] (φ' : k →+* k')
    {P : TopPair.{0}} {X : TopCat.{0}} (g : X ⟶ P.fst) (d : ℕ)
    (β : P.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) d) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
        (M := ModuleCat.of k' k') g d
        (P.singularCohomologyπ (ModuleCat.of k' k') k' (ModuleCat.of k' k') d
          (((singularRelativeCoefficientChange φ' P).1.2 d).hom β)) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso k' X).1 d).hom
        (((singularCoefficientChange φ' X).1.2 d).hom
          (TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
            (M := ModuleCat.of k (ULift.{0} k)) g d
            (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
              (ModuleCat.of k (ULift.{0} k)) d β))) := by
  have hm1 := singularRelativeCoefficientChange_singularCohomologyπ φ' P d
  have eπ : P.singularCohomologyπ (ModuleCat.of k' k') k' (ModuleCat.of k' k') d
        (((singularRelativeCoefficientChange φ' P).1.2 d).hom β) =
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso k' P.fst).1 d).hom
        (((singularCoefficientChange φ' P.fst).1.2 d).hom
          (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
            (ModuleCat.of k (ULift.{0} k)) d β)) := by
    have h := ConcreteCategory.congr_hom hm1 β
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    exact h.symm
  have eabs : ((singularCoefficientChange φ' X).1.2 d).hom
        (TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
          (M := ModuleCat.of k (ULift.{0} k)) g d
          (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
            (ModuleCat.of k (ULift.{0} k)) d β)) =
      TopCat.singularCohomologyMap (R := ModuleCat.of k' (ULift.{0} k')) (k := k')
        (M := ModuleCat.of k' (ULift.{0} k')) g d
        (((singularCoefficientChange φ' P.fst).1.2 d).hom
          (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
            (ModuleCat.of k (ULift.{0} k)) d β)) := by
    have hnat2 := (singularCoefficientChange_naturality φ' g).2 d
    have h := ConcreteCategory.congr_hom hnat2
      (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
        (ModuleCat.of k (ULift.{0} k)) d β)
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    exact h
  have eUL : ∀ w : P.fst.singularCohomology (ModuleCat.of k' (ULift.{0} k')) k'
        (ModuleCat.of k' (ULift.{0} k')) d,
      TopCat.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
          (M := ModuleCat.of k' k') g d
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso k' P.fst).1 d).hom w) =
        (HomologicalComplex.homologyMapIso (singularCochainULiftIso k' X).1 d).hom
          (TopCat.singularCohomologyMap (R := ModuleCat.of k' (ULift.{0} k')) (k := k')
            (M := ModuleCat.of k' (ULift.{0} k')) g d w) := by
    intro w
    have hnat3 := (singularCochainULiftIso_naturality k' g).2 d
    have h := ConcreteCategory.congr_hom hnat3 w
    simp only [ModuleCat.comp_apply] at h
    exact h.symm
  calc TopCat.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
        (M := ModuleCat.of k' k') g d
        (P.singularCohomologyπ (ModuleCat.of k' k') k' (ModuleCat.of k' k') d
          (((singularRelativeCoefficientChange φ' P).1.2 d).hom β))
      = TopCat.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
          (M := ModuleCat.of k' k') g d
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso k' P.fst).1 d).hom
            (((singularCoefficientChange φ' P.fst).1.2 d).hom
              (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
                (ModuleCat.of k (ULift.{0} k)) d β))) :=
        congrArg _ eπ
    _ = (HomologicalComplex.homologyMapIso (singularCochainULiftIso k' X).1 d).hom
          (TopCat.singularCohomologyMap (R := ModuleCat.of k' (ULift.{0} k')) (k := k')
            (M := ModuleCat.of k' (ULift.{0} k')) g d
            (((singularCoefficientChange φ' P.fst).1.2 d).hom
              (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
                (ModuleCat.of k (ULift.{0} k)) d β))) :=
        eUL _
    _ = (HomologicalComplex.homologyMapIso (singularCochainULiftIso k' X).1 d).hom
          (((singularCoefficientChange φ' X).1.2 d).hom
            (TopCat.singularCohomologyMap (R := ModuleCat.of k (ULift.{0} k)) (k := k)
              (M := ModuleCat.of k (ULift.{0} k)) g d
              (P.singularCohomologyπ (ModuleCat.of k (ULift.{0} k)) k
                (ModuleCat.of k (ULift.{0} k)) d β))) :=
        congrArg _ eabs.symm
end HodgeAtoms
