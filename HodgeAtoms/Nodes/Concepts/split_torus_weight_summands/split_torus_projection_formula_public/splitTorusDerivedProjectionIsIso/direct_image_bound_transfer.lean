module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge

/-!
# Upper bounds of a derived direct image do not depend on the model of the derived category
-/

public section

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w p

/-- The cohomology of the class of a complex is the cohomology of the complex. -/
private theorem isZero_homology_Q_iff {A : Type (w + 1)} [Category.{w} A] [Abelian A]
    (i : HasDerivedCategory.{p} A) (X : CochainComplex A ℤ) (n : ℤ) :
    IsZero ((@DerivedCategory.homologyFunctor A _ _ i n).obj
        ((@DerivedCategory.Q A _ _ i).obj X)) ↔
      IsZero ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n).obj X) :=
  ((@DerivedCategory.homologyFunctorFactors A _ _ i n).app X).isZero_iff

/-- Let `φ` be a morphism of small ringed topoi and `P` a property of modules on the source. Suppose
that, in the standard derived categories, the derived direct image preserves upper bounds of
cohomology on complexes with cohomology in `P`. Then the same holds in all small models of the
derived categories. -/
@[blueprint "derived_direct_image_upper_bound_model_transfer"]
theorem isLE_unboundedTotalDirectImage_of_standard
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (P : ObjectProperty (SheafOfModules.{w} (ringCatSheaf S))) [P.IsClosedUnderIsomorphisms]
    (h : letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) :=
        HasDerivedCategory.standard _
      letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) :=
        HasDerivedCategory.standard _
      ∀ (n : ℤ) (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))),
        (∀ j : ℤ, P ((DerivedCategory.homologyFunctor _ j).obj E)) →
        (∀ i : ℤ, n < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj E)) →
        ∀ i : ℤ, n < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj
          ((unboundedTotalDirectImage φ).obj E)))
    [iS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [iR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (E : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) (n : ℤ)
    (hP : ∀ j : ℤ, P ((DerivedCategory.homologyFunctor _ j).obj E)) (hE : E.IsLE n) :
    ((unboundedTotalDirectImage φ).obj E).IsLE n := by
  have hess : (@DerivedCategory.Q _ _ _ iS).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨X, ⟨e⟩⟩ := hess.mem_essImage E
  have hX : ∀ j : ℤ, P ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).obj X) :=
    (homologyIn_Q_iff_complexHomology iS P X).mp ((DerivedCategory.homologyIn _).prop_of_iso e.symm
      ((@DerivedCategory.homologyIn_iff _ _ _ iS _ _).mpr hP))
  have hX0 : ∀ i : ℤ, n < i →
      IsZero ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).obj X) := fun i hi =>
    (isZero_homology_Q_iff iS X i).mp ((((DerivedCategory.homologyFunctor _ i).mapIso e).isZero_iff).mpr
      ((DerivedCategory.isLE_iff E n).mp hE i hi))
  rw [DerivedCategory.isLE_iff]
  intro i hi
  obtain ⟨c⟩ := unboundedTotalDirectImage_homology_Q_obj_iso φ iS iR
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) X i
  refine (c ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso
    ((unboundedTotalDirectImage φ).mapIso e)).isZero_iff.mp ?_
  exact h n _ ((@DerivedCategory.homologyIn_iff _ _ _ (HasDerivedCategory.standard _) P _).mp
      ((homologyIn_Q_iff_complexHomology (HasDerivedCategory.standard _) P X).mpr hX))
    (fun i hi => (isZero_homology_Q_iff (HasDerivedCategory.standard _) X i).mpr (hX0 i hi)) i hi

/-- The cohomology of the derived direct image of a module in degree zero vanishes in the standard
derived categories if it vanishes in some small models. -/
theorem isZero_directImage_single_standard
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [iS : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [iR : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (M : SheafOfModules.{w} (ringCatSheaf S)) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)))) :
    letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  obtain ⟨c⟩ := unboundedTotalDirectImage_homology_Q_obj_iso φ iS iR
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
    ((CochainComplex.singleFunctor _ 0).obj M) i
  have h1 := (((DerivedCategory.homologyFunctor _ i).mapIso ((unboundedTotalDirectImage φ).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M))).isZero_iff).mp h
  have h2 := c.isZero_iff.mpr h1
  letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  exact (((DerivedCategory.homologyFunctor _ i).mapIso ((unboundedTotalDirectImage φ).mapIso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M))).isZero_iff).mpr h2

end HodgeAtoms.Stack
