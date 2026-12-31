module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.totalPullbackMapOfEta_composition

/-! # The augmentation counit base change along a common map of inverse images

Part A of assessment #1110 for `homotopy_projection_counit_base_change`: the two
projection composites, each a derived pullback square isomorphism followed by the
augmentation counit and cotangent base change, agree when both projections map to a
common ringed-topos morphism `S` by ring-compatible maps of inverse images whose
composites with the square cells coincide. -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe w

variable {C C' Cm E Em : Type w} [SmallCategory C] [SmallCategory C'] [SmallCategory Cm]
  [SmallCategory E] [SmallCategory Em]
variable {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E} {Mm : GrothendieckTopology Em}
variable {R : Sheaf J CommRingCat.{w}} {Bm : Sheaf J' CommRingCat.{w}}
  {B : Sheaf Jm CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Bm))]

set_option backward.isDefEq.respectTransparency false in
/-- The derived square isomorphism of one projection, followed by the derived pullback
map of a ring-compatible map `η` to `S`, is the composite comparison for `S` preceded by
the map of the pasted cell. -/
theorem ringedToposDerivedPullbackSquareIso_hom_comp_mapOfEta
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    (π S : RingedToposMorphism B Bm)
    (eπ : RingedToposMorphism.Iso (ε.comp π) ((RingedToposMorphism.id R).comp εm))
    (η : π.geometric.L ⟶ S.geometric.L)
    (hη : (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv B Bm
          S.structureMap) ≫
      (conjugateEquiv S.geometric.adj π.geometric.adj η).app
        ((sheafCompose J' (forget CommRingCat.{w})).obj Bm) =
      (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv B Bm
          π.structureMap)) :
    letI : (modulePullback R B ε).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose
    letI : ((modulePullback R B ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose_spec.2
    letI : (modulePullback R Bm εm).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose
    letI : ((modulePullback R Bm εm).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose_spec.2
    letI : (modulePullback B Bm π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
    letI : ((modulePullback B Bm π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose_spec.2
    letI : (modulePullback B Bm S).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose
    letI : ((modulePullback B Bm S).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose_spec.2
    letI : (modulePullback R R (RingedToposMorphism.id R)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
    letI : ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
    letI : (modulePullback R Bm (ε.comp π)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose
    letI : ((modulePullback R Bm (ε.comp π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose_spec.2
    letI : (modulePullback R Bm (ε.comp S)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose
    letI : ((modulePullback R Bm (ε.comp S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose_spec.2
    letI : (modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose
    letI : ((modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose_spec.2
    (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R) π eπ).hom ≫
        Functor.whiskerLeft (ringedToposTotalLeftPullback R B ε)
          (ringedToposTotalLeftPullbackMapOfEta (f := π) (f' := S) η hη) =
      (totalPullbackCompositionComparison (RingedToposMorphism.id R) εm).inv ≫
        ringedToposTotalLeftPullbackMapOfEta
          (f := (RingedToposMorphism.id R).comp εm) (f' := ε.comp S)
          (eπ.toGeometricIso.alpha.inv ≫
            (Functor.whiskerLeft ε.geometric.L η :
              (ε.comp π).geometric.L ⟶ (ε.comp S).geometric.L))
          (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_inv eπ)
            (ringedEtaCompat_whiskerLeft ε (π := π) (σ := S) η hη)) ≫
        (totalPullbackCompositionComparison ε S).hom := by
  letI : (modulePullback R B ε).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose
  letI : ((modulePullback R B ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose_spec.2
  letI : (modulePullback R Bm εm).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose
  letI : ((modulePullback R Bm εm).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose_spec.2
  letI : (modulePullback B Bm π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
  letI : ((modulePullback B Bm π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose_spec.2
  letI : (modulePullback B Bm S).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose
  letI : ((modulePullback B Bm S).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose_spec.2
  letI : (modulePullback R R (RingedToposMorphism.id R)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
  letI : ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
  letI : (modulePullback R Bm (ε.comp π)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose
  letI : ((modulePullback R Bm (ε.comp π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose_spec.2
  letI : (modulePullback R Bm (ε.comp S)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose
  letI : ((modulePullback R Bm (ε.comp S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose_spec.2
  letI : (modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose
  letI : ((modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose_spec.2
  rw [ringedToposDerivedPullbackSquareIso_eq_factorization,
    ← ringedToposTotalLeftPullbackMapOfEta_comp (f := (RingedToposMorphism.id R).comp εm)
      (g := ε.comp π) (h := ε.comp S) eπ.toGeometricIso.alpha.inv
      (Functor.whiskerLeft ε.geometric.L η :
        (ε.comp π).geometric.L ⟶ (ε.comp S).geometric.L)
      (ringedEtaCompat_iso_inv eπ) (ringedEtaCompat_whiskerLeft ε (π := π) (σ := S) η hη),
    ← totalPullbackTwoMorphismComparison_inv_eq_mapOfEta eπ]
  have h := totalPullbackCompositionComparison_mapOfEta ε (π := π) (σ := S) η hη
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact congrArg (fun u => (totalPullbackCompositionComparison (RingedToposMorphism.id R) εm).inv ≫
    (totalPullbackTwoMorphismComparison eπ).inv ≫ u) h

set_option backward.isDefEq.respectTransparency false in
/-- The projection composite of derived square isomorphism, augmentation counit and cotangent
base change, rewritten through the common target `S`. -/
theorem ringedToposCotangentCounitBaseChange_projection_of_eta
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    [(moduleDirectImage ε).Additive]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π S : RingedToposMorphism B Bm) (κ S_T : RingedToposMorphism T Tm)
    (eπ : RingedToposMorphism.Iso (ε.comp π) ((RingedToposMorphism.id R).comp εm))
    (dπ : RingedToposMorphism.Iso (F.comp π) (κ.comp Fm))
    (eS : RingedToposMorphism.Iso (F.comp S) (S_T.comp Fm))
    (η : π.geometric.L ⟶ S.geometric.L)
    (hη : (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv B Bm
          S.structureMap) ≫
      (conjugateEquiv S.geometric.adj π.geometric.adj η).app
        ((sheafCompose J' (forget CommRingCat.{w})).obj Bm) =
      (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π.geometric).homEquiv B Bm
          π.structureMap))
    (hα : ∀ {V : Cm} {U : C'}
      (p : (π.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
          ((η.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm κ π dπ).1 p)
    (hβ : ∀ {V : Cm} {U : C'}
      (p : (π.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric S.structureMap
          ((η.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π.geometric π.structureMap p) :
    letI : (modulePullback R B ε).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose
    letI : ((modulePullback R B ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose_spec.2
    letI : (modulePullback R Bm εm).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose
    letI : ((modulePullback R Bm εm).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose_spec.2
    letI : (modulePullback B Bm π).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
    letI : ((modulePullback B Bm π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose_spec.2
    letI : (modulePullback B Bm S).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose
    letI : ((modulePullback B Bm S).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose_spec.2
    letI : (modulePullback R R (RingedToposMorphism.id R)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
    letI : ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
    letI : (modulePullback R Bm (ε.comp π)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose
    letI : ((modulePullback R Bm (ε.comp π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose_spec.2
    letI : (modulePullback R Bm (ε.comp S)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose
    letI : ((modulePullback R Bm (ε.comp S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose_spec.2
    letI : (modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose
    letI : ((modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose_spec.2
    (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π eπ).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm π).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ π dπ =
    ((totalPullbackCompositionComparison (RingedToposMorphism.id R) εm).inv ≫
      ringedToposTotalLeftPullbackMapOfEta
        (f := (RingedToposMorphism.id R).comp εm) (f' := ε.comp S)
        (eπ.toGeometricIso.alpha.inv ≫
          (Functor.whiskerLeft ε.geometric.L η :
            (ε.comp π).geometric.L ⟶ (ε.comp S).geometric.L))
        (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_inv eπ)
          (ringedEtaCompat_whiskerLeft ε (π := π) (σ := S) η hη)) ≫
      (totalPullbackCompositionComparison ε S).hom).app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm S).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentMap F.structureMap Fm.structureMap S
        (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
        (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).2 := by
  letI : (modulePullback R B ε).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose
  letI : ((modulePullback R B ε).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R B ε).choose_spec.2
  letI : (modulePullback R Bm εm).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose
  letI : ((modulePullback R Bm εm).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm εm).choose_spec.2
  letI : (modulePullback B Bm π).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose
  letI : ((modulePullback B Bm π).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm π).choose_spec.2
  letI : (modulePullback B Bm S).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose
  letI : ((modulePullback B Bm S).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso B Bm S).choose_spec.2
  letI : (modulePullback R R (RingedToposMorphism.id R)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
  letI : ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
  letI : (modulePullback R Bm (ε.comp π)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose
  letI : ((modulePullback R Bm (ε.comp π)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp π)).choose_spec.2
  letI : (modulePullback R Bm (ε.comp S)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose
  letI : ((modulePullback R Bm (ε.comp S)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm (ε.comp S)).choose_spec.2
  letI : (modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose
  letI : ((modulePullback R Bm ((RingedToposMorphism.id R).comp εm)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R Bm ((RingedToposMorphism.id R).comp εm)).choose_spec.2
  rw [ringedToposCotangentBaseChange_eq_mapOfEta_comp (π := π) (σ := S) η hη dπ
    (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
    (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).2 hα hβ]
  have hnat := (ringedToposTotalLeftPullbackMapOfEta (f := π) (f' := S) η hη).naturality
    ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} F))
  have hkey := NatTrans.congr_app
    (ringedToposDerivedPullbackSquareIso_hom_comp_mapOfEta ε εm π S eπ η hη)
    ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{w} F))
  erw [reassoc_of% hnat]
  rw [NatTrans.comp_app, Functor.whiskerLeft_app] at hkey
  erw [reassoc_of% hkey]

set_option backward.isDefEq.respectTransparency false in
/-- The two projection composites of derived square isomorphism, augmentation counit and
cotangent base change agree, given a common target `S` of both projections and
ring-compatible maps of inverse images to it whose pasted cells coincide. -/
theorem ringedToposCotangentCounitBaseChange_psiEq_of_eta
    (ε : RingedToposMorphism R B) (εm : RingedToposMorphism R Bm)
    [(moduleDirectImage ε).Additive]
    (F : RingedToposMorphism T B) (Fm : RingedToposMorphism Tm Bm)
    (π₁ π₂ S : RingedToposMorphism B Bm) (κ₁ κ₂ S_T : RingedToposMorphism T Tm)
    (eπ₁ : RingedToposMorphism.Iso (ε.comp π₁) ((RingedToposMorphism.id R).comp εm))
    (eπ₂ : RingedToposMorphism.Iso (ε.comp π₂) ((RingedToposMorphism.id R).comp εm))
    (dπ₁ : RingedToposMorphism.Iso (F.comp π₁) (κ₁.comp Fm))
    (dπ₂ : RingedToposMorphism.Iso (F.comp π₂) (κ₂.comp Fm))
    (eS : RingedToposMorphism.Iso (F.comp S) (S_T.comp Fm))
    (η₁ : π₁.geometric.L ⟶ S.geometric.L) (η₂ : π₂.geometric.L ⟶ S.geometric.L)
    (hη₁ : (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv B Bm
          S.structureMap) ≫
      (conjugateEquiv S.geometric.adj π₁.geometric.adj η₁).app
        ((sheafCompose J' (forget CommRingCat.{w})).obj Bm) =
      (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π₁.geometric).homEquiv B Bm
          π₁.structureMap))
    (hη₂ : (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction S.geometric).homEquiv B Bm
          S.structureMap) ≫
      (conjugateEquiv S.geometric.adj π₂.geometric.adj η₂).app
        ((sheafCompose J' (forget CommRingCat.{w})).obj Bm) =
      (sheafCompose Jm (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction π₂.geometric).homEquiv B Bm
          π₂.structureMap))
    (hα₁ : ∀ {V : Cm} {U : C'}
      (p : (π₁.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
          ((η₁.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π₁.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm κ₁ π₁ dπ₁).1 p)
    (hβ₁ : ∀ {V : Cm} {U : C'}
      (p : (π₁.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric S.structureMap
          ((η₁.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π₁.geometric π₁.structureMap p)
    (hα₂ : ∀ {V : Cm} {U : C'}
      (p : (π₂.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm S_T S eS).1
          ((η₂.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π₂.geometric
          (RingedToposMorphism.squareBaseRingMap F Fm κ₂ π₂ dπ₂).1 p)
    (hβ₂ : ∀ {V : Cm} {U : C'}
      (p : (π₂.geometric.L.obj ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).obj.obj
        (op U)),
      cotangentPulledBackRingSections S.geometric S.structureMap
          ((η₂.app ((presheafToSheaf Jm (Type w)).obj (yoneda.obj V))).hom.app
            (op U) p) =
        cotangentPulledBackRingSections π₂.geometric π₂.structureMap p)
    (hcell : eπ₁.toGeometricIso.alpha.inv ≫
        (Functor.whiskerLeft ε.geometric.L η₁ :
          (ε.comp π₁).geometric.L ⟶ (ε.comp S).geometric.L) =
      eπ₂.toGeometricIso.alpha.inv ≫
        (Functor.whiskerLeft ε.geometric.L η₂ :
          (ε.comp π₂).geometric.L ⟶ (ε.comp S).geometric.L)) :
    (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π₁ eπ₁).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm π₁).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₁ π₁ dπ₁ =
    (ringedToposDerivedPullbackSquareIso.{w} ε εm (RingedToposMorphism.id R)
        π₂ eπ₂).hom.app
        ((unboundedTotalDirectImage ε).obj
          (ringedToposCotangentComplex.{w} F)) ≫
      (ringedToposTotalLeftPullback B Bm π₂).map
        ((derivedPullbackDirectImageAdjunction R B ε).derivedAdj.counit.app
          (ringedToposCotangentComplex.{w} F)) ≫
      ringedToposCotangentBaseChange.{w} F Fm κ₂ π₂ dπ₂ := by
  have h₁ := ringedToposCotangentCounitBaseChange_projection_of_eta ε εm F Fm π₁ S κ₁ S_T
    eπ₁ dπ₁ eS η₁ hη₁ hα₁ hβ₁
  have h₂ := ringedToposCotangentCounitBaseChange_projection_of_eta ε εm F Fm π₂ S κ₂ S_T
    eπ₂ dπ₂ eS η₂ hη₂ hα₂ hβ₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hmap : ∀ (a b : ((RingedToposMorphism.id R).comp εm).geometric.L ⟶
        (ε.comp S).geometric.L) (ha hb), a = b →
      ringedToposTotalLeftPullbackMapOfEta (f := (RingedToposMorphism.id R).comp εm)
          (f' := ε.comp S) a ha =
        ringedToposTotalLeftPullbackMapOfEta (f := (RingedToposMorphism.id R).comp εm)
          (f' := ε.comp S) b hb := by
    intro a b ha hb h
    subst h
    rfl
  rw [hmap _ _ (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_inv eπ₁)
      (ringedEtaCompat_whiskerLeft ε (π := π₁) (σ := S) η₁ hη₁))
    (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_inv eπ₂)
      (ringedEtaCompat_whiskerLeft ε (π := π₂) (σ := S) η₂ hη₂)) hcell]

end HodgeAtoms.Stack
