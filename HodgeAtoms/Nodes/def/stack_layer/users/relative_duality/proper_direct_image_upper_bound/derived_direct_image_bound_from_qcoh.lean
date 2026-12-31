module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh_bounded_interval
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDerivedHomDualCore
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationTower
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
public import StacksFrontier.CategoryTheory.Sites.WeaklyContractible
import StacksFrontier.Homology.DerivedCategory.InverseSystem.EventuallyConstantDifference
import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.MilnorSequence
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.AcyclicObject
import StacksFrontier.Algebra.Homology.DerivedCategory.CanonicalDeltaFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.CohomologySheafOfProducts
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphism
import StacksFrontier.RingTheory.Dualizing.UpperShriek.RelativeDualizingCohenMacaulay
import StacksFrontier.AlgebraicGeometry.Perfect.VanishingHigherDirectImagesBaseChange
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality
import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import Mathlib.CategoryTheory.Sites.LeftExact

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w

theorem unboundedTotalDirectImage_isTriangulatedAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [hDerived : ((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ))] :
    letI : (unboundedTotalDirectImage φ).CommShift ℤ := Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
    (unboundedTotalDirectImage φ).IsTriangulated := by
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  let F := unboundedTotalDirectImage φ
  letI : F.CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
  exact ⟨fun T hT => hTri.map_distinguished T hT⟩

theorem truncBoundAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ)
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M))))
    (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S)))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E))
    (hELE : E.IsLE n) :
    ∀ m : ℤ,
      ((unboundedTotalDirectImage φ).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj E)).IsLE (n + d) := by
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    unboundedTotalDirectImage_isTriangulatedAux φ
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf S))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf R))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf S))) :=
    DerivedCategory.instPretriangulated
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf R))) :=
    DerivedCategory.instPretriangulated
  intro m
  have hGE : ((DerivedCategory.TStructure.t.truncGE m).obj E).IsGE m := inferInstance
  have hLEm : ((DerivedCategory.TStructure.t.truncGE m).obj E).IsLE n := inferInstance
  have hP : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj E)) := by
    intro j
    by_cases hj : m ≤ j
    · exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (@asIso _ _ _ _
          ((DerivedCategory.homologyFunctor _ j).map
            ((DerivedCategory.TStructure.t.truncGEπ m).app E))
          (DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E hj))
        (hqc j)
    · have hz : Limits.IsZero
          ((DerivedCategory.homologyFunctor _ (n + 1)).obj E) :=
        DerivedCategory.isZero_of_isLE E n (n + 1) (by omega)
      have hZero : ∀ X : SheafOfModules (ringCatSheaf S), Limits.IsZero X →
          SheafOfModules.isQuasicoherent (ringCatSheaf S) X := by
        intro X hX
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
          (hX.isoZero.trans hz.isoZero.symm).symm (hqc (n + 1))
      exact hZero _ (DerivedCategory.isZero_of_isGE _ m j (by omega))
  rw [DerivedCategory.isLE_iff]
  intro i' hi'
  exact derivedDirectImageBoundBoundedInterval_of_singleBound
    (F := unboundedTotalDirectImage φ) (P := SheafOfModules.isQuasicoherent (ringCatSheaf S))
    d hcd m n _ hGE hLEm hP i' hi'

theorem qcTruncAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S)))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E))
    (hELE : E.IsLE n) (m : ℤ) :
    ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj E)) := by
  haveI : E.IsLE n := hELE
  intro j
  by_cases hj : m ≤ j
  · exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (@asIso _ _ _ _
        ((DerivedCategory.homologyFunctor _ j).map
          ((DerivedCategory.TStructure.t.truncGEπ m).app E))
        (DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E hj))
      (hqc j)
  · have hz : Limits.IsZero
        ((DerivedCategory.homologyFunctor _ (n + 1)).obj E) :=
      DerivedCategory.isZero_of_isLE E n (n + 1) (by omega)
    have hZero : ∀ X : SheafOfModules (ringCatSheaf S), Limits.IsZero X →
        SheafOfModules.isQuasicoherent (ringCatSheaf S) X := by
      intro X hX
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (hX.isoZero.trans hz.isoZero.symm).symm (hqc (n + 1))
    exact hZero _ (DerivedCategory.isZero_of_isGE _ m j (by omega))

theorem qcConeAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S)))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E))
    (hELE : E.IsLE n) (k : ℕ) :
    ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj
        (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧)) := by
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf S))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf S))) :=
    DerivedCategory.instPretriangulated
  haveI : E.IsLE n := hELE
  haveI : ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E).IsGE (-((k + 1 : ℕ) : ℤ)) := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E).IsLE n := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)).IsLE (-(k : ℤ) - 1) := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)).IsGE (-((k + 1 : ℕ) : ℤ)) := inferInstance
  have hshift : ∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).obj (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧) ≅
      (DerivedCategory.homologyFunctor _ (j + 1)).obj ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) := fun j =>
    Stacks.Dualizing.homologyShiftObjIso ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) j 1
  intro j
  by_cases hj1 : j + 1 < -(k : ℤ)
  · by_cases hj2 : j + 1 < -(k : ℤ) - 1
    · haveI : IsIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
          ((DerivedCategory.TStructure.t.truncLTι (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E) (by omega)
      have hzA : Limits.IsZero ((DerivedCategory.homologyFunctor _ (j + 1)).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) :=
        DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E) (-((k + 1 : ℕ) : ℤ)) (j + 1) (by omega)
      have hzE : Limits.IsZero ((DerivedCategory.homologyFunctor _ (n + 1)).obj E) :=
        DerivedCategory.isZero_of_isLE E n (n + 1) (by omega)
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (((hshift j) ≪≫ asIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
            ((DerivedCategory.TStructure.t.truncLTι (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) ≪≫
          hzA.isoZero ≪≫ hzE.isoZero.symm).symm) (hqc (n + 1))
    · haveI : IsIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
          ((DerivedCategory.TStructure.t.truncLTι (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E) hj1
      haveI : IsIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
          ((DerivedCategory.TStructure.t.truncGEπ (-((k + 1 : ℕ) : ℤ))).app E)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E (by omega)
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
        (((hshift j) ≪≫ asIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
            ((DerivedCategory.TStructure.t.truncLTι (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) ≪≫
          (asIso ((DerivedCategory.homologyFunctor _ (j + 1)).map
            ((DerivedCategory.TStructure.t.truncGEπ (-((k + 1 : ℕ) : ℤ))).app E))).symm).symm)
        (hqc (j + 1))
  · have hzL : Limits.IsZero ((DerivedCategory.homologyFunctor _ (j + 1)).obj ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) :=
      DerivedCategory.isZero_of_isLE ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) (-(k : ℤ) - 1) (j + 1) (by omega)
    have hzE : Limits.IsZero ((DerivedCategory.homologyFunctor _ (n + 1)).obj E) :=
      DerivedCategory.isZero_of_isLE E n (n + 1) (by omega)
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (((hshift j) ≪≫ hzL.isoZero ≪≫ hzE.isoZero.symm).symm) (hqc (n + 1))

theorem coneBoundAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ)
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M))))
    (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S)))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E))
    (hELE : E.IsLE n) (k : ℕ) :
    ∀ j : ℤ, d - (k : ℤ) - 2 < j → Limits.IsZero
      ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
        ((unboundedTotalDirectImage φ).obj
          (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj
            ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧))) := by
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    unboundedTotalDirectImageCommShift φ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    unboundedTotalDirectImage_isTriangulatedAux φ
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf S))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf R))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf S))) :=
    DerivedCategory.instPretriangulated
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf R))) :=
    DerivedCategory.instPretriangulated
  haveI : E.IsLE n := hELE
  intro j hj
  haveI : ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E).IsGE (-((k + 1 : ℕ) : ℤ)) := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E).IsLE n := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)).IsLE (-(k : ℤ) - 1) := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)).IsGE (-((k + 1 : ℕ) : ℤ)) := inferInstance
  have hCGE : (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧).IsGE (-(k : ℤ) - 2) :=
    DerivedCategory.TStructure.t.isGE_shift ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) (-((k + 1 : ℕ) : ℤ)) 1 (-(k : ℤ) - 2)
      (by push_cast; ring)
  have hCLE : (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧).IsLE (-(k : ℤ) - 2) :=
    DerivedCategory.TStructure.t.isLE_shift ((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)) (-(k : ℤ) - 1) 1 (-(k : ℤ) - 2) (by ring)
  have hCqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj
        (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧)) :=
    qcConeAux (C := C) (R := R) n E hqc hELE k
  exact derivedDirectImageBoundBoundedInterval_of_singleBound
    (F := unboundedTotalDirectImage φ) (P := SheafOfModules.isQuasicoherent (ringCatSheaf S))
    d hcd (-(k : ℤ) - 2) (-(k : ℤ) - 2) (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧) hCGE hCLE
    (fun j => hCqc j) j (by omega)

theorem transitionIsoAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ)
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M))))
    (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S)))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E))
    (hELE : E.IsLE n) :
    ∀ (k : ℕ) (j : ℤ), d - (k : ℤ) - 2 < j - 1 →
      IsIso ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).map
        ((unboundedTotalDirectImage φ).map
          ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
            (CategoryTheory.homOfLE (Nat.le_succ k)).op))) := by
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    unboundedTotalDirectImage_isTriangulatedAux φ
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf S))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf R))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf S))) :=
    DerivedCategory.instPretriangulated
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf R))) :=
    DerivedCategory.instPretriangulated
  haveI : E.IsLE n := hELE
  have hcone := coneBoundAux φ d hcd n E hqc hELE
  intro k j hj
  have ht : (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
        (CategoryTheory.homOfLE (Nat.le_succ k)).op = ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) :=
    Stacks.DerivedLimit.truncGETower_map_homOfLE_succ _ E k
  have hhom : ∀ i : ℤ, -(k : ℤ) ≤ i →
      IsIso ((DerivedCategory.homologyFunctor _ i).map (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ)))) := by
    intro i hi
    have hπA : IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ hi
    have hπE : IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app E)) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E hi
    have hπa : IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-((k + 1 : ℕ) : ℤ))).app E)) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E (by omega)
    have htiso : IsIso ((DerivedCategory.homologyFunctor _ i).map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E)) := by
      apply Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_left _ _ hπa
      rw [← Functor.map_comp, CategoryTheory.Triangulated.TStructure.π_natTransTruncGEOfLE_app]
      exact hπE
    apply Stacks.AlgebraicGeometry.VanishingHigherDirectImages.isIso_of_isIso_comp_left _ _ hπA
    rw [← Functor.map_comp, CategoryTheory.Triangulated.TStructure.π_descTruncGE]
    exact htiso
  have hmap : IsIso ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).map (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ)))) :=
    (Stacks.DerivedTruncation.isIso_truncGE_map_iff_forall_isIso_homologyMap (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ))) (-(k : ℤ))).mpr hhom
  haveI : IsIso ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app
      ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))) :=
    (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app (-(k : ℤ)) _).mp inferInstance
  haveI : IsIso ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app
      ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E)) :=
    (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app (-(k : ℤ)) _).mp inferInstance
  have heq : (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ))) = (DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app _ ≫
      ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).map (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ)))) ≫
      inv ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app _) := by
    rw [← Category.assoc, ← (DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).naturality (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ)))]
    simp only [Functor.id_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  haveI : IsIso (DerivedCategory.TStructure.t.descTruncGE ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ)) (by omega)).app E) (-(k : ℤ))) := by rw [heq]; infer_instance
  have hπFA : IsIso ((DerivedCategory.homologyFunctor _ j).map
      ((unboundedTotalDirectImage φ).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(k : ℤ))).app ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E)))) := by
    have hT := (unboundedTotalDirectImage φ).map_distinguished
      ((DerivedCategory.TStructure.t.triangleLTGE (-(k : ℤ))).obj ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished _ _)
    have hTrot := (CategoryTheory.Pretriangulated.rotate_distinguished_triangle _).mp hT
    have e1 : (((unboundedTotalDirectImage φ).mapTriangle.obj
          ((DerivedCategory.TStructure.t.triangleLTGE (-(k : ℤ))).obj
            ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))).rotate.obj₃) ≅
        ((unboundedTotalDirectImage φ).obj
          (((DerivedCategory.TStructure.t.truncLT (-(k : ℤ))).obj
            ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))⟦(1 : ℤ)⟧)) :=
      (((unboundedTotalDirectImage φ).commShiftIso 1).app _).symm
    have hz1 : Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj
        (((unboundedTotalDirectImage φ).mapTriangle.obj
          ((DerivedCategory.TStructure.t.triangleLTGE (-(k : ℤ))).obj
            ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))).rotate.obj₃)) :=
      (hcone k j (by omega)).of_iso ((DerivedCategory.homologyFunctor _ j).mapIso e1)
    have hz0 : Limits.IsZero ((DerivedCategory.homologyFunctor _ (j - 1)).obj
        (((unboundedTotalDirectImage φ).mapTriangle.obj
          ((DerivedCategory.TStructure.t.triangleLTGE (-(k : ℤ))).obj
            ((DerivedCategory.TStructure.t.truncGE (-((k + 1 : ℕ) : ℤ))).obj E))).rotate.obj₃)) :=
      (hcone k (j - 1) (by omega)).of_iso ((DerivedCategory.homologyFunctor _ (j - 1)).mapIso e1)
    exact Stacks.isIso_homology_mor₁ _ hTrot j hz1 hz0
  have hFt : IsIso ((DerivedCategory.homologyFunctor _ j).map
      ((unboundedTotalDirectImage φ).map
        ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ))
          (by omega)).app E))) := by
    rw [← DerivedCategory.TStructure.t.π_descTruncGE
      ((DerivedCategory.TStructure.t.natTransTruncGEOfLE (-((k + 1 : ℕ) : ℤ)) (-(k : ℤ))
        (by omega)).app E) (-(k : ℤ))]
    simp only [Functor.map_comp]
    infer_instance
  rw [ht]
  exact hFt

theorem edgeIsoAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (X : DerivedCategory (SheafOfModules (ringCatSheaf S))) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
        ((unboundedTotalDirectImage φ).obj X))) →
    ∀ (B : ObjectProperty C),
      Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B →
      (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
        Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
          (Opposite.op U)).rightDerived p).obj M)) →
      ∀ (U : C), B U → ∀ (q : ℤ), IsIso
        ((Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge
          (ringCatSheaf R) U q).app ((unboundedTotalDirectImage φ).obj X)) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro hqcX B hBcov hBacyc U hU q
  exact Stacks.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_of_acyclic_cover
    (ringCatSheaf R) U ((unboundedTotalDirectImage φ).obj X) B hBcov
    (fun V hV p hp m => hBacyc V hV _ (hqcX m) p hp) hU q

theorem limitVanishingAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    ∀ (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E)) →
      E.IsLE n →
      ∀ (i : ℤ), n + d < i →
      (∀ (m : ℤ) (i : ℤ), n + d < i → Limits.IsZero
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.TStructure.t.truncGE m).obj E)))) →
      (∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
        (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
          ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
        ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
          ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
            ((unboundedTotalDirectImage φ).obj E))) →
      ∀ (B : ObjectProperty C),
        Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B →
        (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
          SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
          Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
            (Opposite.op U)).rightDerived p).obj M)) →
        ∀ (U : C), B U → letI : HasDerivedCategory (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) := HasDerivedCategory.standard _; Limits.IsZero (Limits.limit
          (((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) ⋙
              unboundedTotalDirectImage φ) ⋙
            Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U ⋙
            DerivedCategory.homologyFunctor
              (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) i)) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro n E hqc hELE i hi hTruncBound hqcF B hBcov hBacyc U hU
  letI : HasDerivedCategory (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) :=
    HasDerivedCategory.standard _
  let F := unboundedTotalDirectImage φ
  haveI : E.IsLE n := hELE
  apply Stacks.CategoryTheory.Limits.isZero_limit_of_forall_isZero
  rintro ⟨k⟩
  show Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
    ((Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U).obj
      (F.obj ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E))))
  have hz : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (F.obj ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E))) :=
    hTruncBound (-(k : ℤ)) i hi
  have hzΓ : Limits.IsZero ((SheafOfModules.evaluation (ringCatSheaf R)
      (Opposite.op U)).obj ((DerivedCategory.homologyFunctor _ i).obj
        (F.obj ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E)))) :=
    Functor.map_isZero _ hz
  have hedge_k : IsIso ((Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge
      (ringCatSheaf R) U i).app
      (F.obj ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E))) :=
    edgeIsoAux φ _
      (fun m => hqcF _ (qcTruncAux (C := C) (R := R) n E hqc hELE (-(k : ℤ))) m)
      B hBcov hBacyc U hU i
  haveI := hedge_k
  exact hzΓ.of_iso (asIso ((Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge
      (ringCatSheaf R) U i).app
      (F.obj ((DerivedCategory.TStructure.t.truncGE (-(k : ℤ))).obj E))))

theorem isIso_map_of_edgeAux {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} {X Y : C} (α : F ⟶ G) (f : X ⟶ Y) (hαX : IsIso (α.app X))
    (hαY : IsIso (α.app Y)) (hG : IsIso (G.map f)) :
    IsIso (F.map f) := by
  haveI := hαX
  haveI := hαY
  haveI := hG
  have h2 := congrArg (· ≫ inv (α.app Y)) (α.naturality f).symm
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h2
  rw [← h2]
  infer_instance

theorem transitionDerivedSectionsIsoAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M)))) →
    ∀ (n : ℤ) (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E)) →
      E.IsLE n →
      (∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
        (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
          ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
        ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
          ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
            ((unboundedTotalDirectImage φ).obj E))) →
      ∀ (B : ObjectProperty C),
        Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B →
        (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
          SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
          Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
            (Opposite.op U)).rightDerived p).obj M)) →
        ∀ (i : ℤ) (U : C), B U → letI : HasDerivedCategory (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) := HasDerivedCategory.standard _; ∀ (k : ℕ), d - (k : ℤ) - 2 < i - 2 →
          IsIso ((DerivedCategory.homologyFunctor
              (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) (i - 1)).map
            ((Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U).map
              ((unboundedTotalDirectImage φ).map
                ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
                  (CategoryTheory.homOfLE (Nat.le_succ k)).op)))) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro hcd n E hqc hELE hqcF B hBcov hBacyc i U hU k hk
  letI : HasDerivedCategory (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) :=
    HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules (ringCatSheaf S)) :=
    SheafOfModules.instAbelian _
  letI : Abelian (SheafOfModules (ringCatSheaf R)) :=
    SheafOfModules.instAbelian _
  let F := unboundedTotalDirectImage φ
  haveI : E.IsLE n := hELE
  have hedge1 :=
    edgeIsoAux φ _
      (fun m => hqcF _ (qcTruncAux (C := C) (R := R) n E hqc hELE (-((k + 1 : ℕ) : ℤ))) m)
      B hBcov hBacyc U hU (i - 1)
  have hedge2 :=
    edgeIsoAux φ _
      (fun m => hqcF _ (qcTruncAux (C := C) (R := R) n E hqc hELE (-(k : ℤ))) m)
      B hBcov hBacyc U hU (i - 1)
  haveI : IsIso ((DerivedCategory.homologyFunctor _ (i - 1)).map
      (F.map ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
        (CategoryTheory.homOfLE (Nat.le_succ k)).op))) :=
    transitionIsoAux φ d hcd n E hqc hELE k (i - 1) (by omega)
  have hGmap : IsIso ((SheafOfModules.evaluation (ringCatSheaf R) (Opposite.op U)).map
      ((DerivedCategory.homologyFunctor _ (i - 1)).map
        (F.map ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
          (CategoryTheory.homOfLE (Nat.le_succ k)).op)))) := inferInstance
  exact isIso_map_of_edgeAux
    (Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge (ringCatSheaf R) U (i - 1)) _
    hedge1 hedge2 hGmap

theorem derivedSectionsVanishingAux4
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    letI : Abelian (SheafOfModules (ringCatSheaf S)) :=
      SheafOfModules.instAbelian _
    letI : Abelian (SheafOfModules (ringCatSheaf R)) :=
      SheafOfModules.instAbelian _
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M)))) →
    (hconv : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ [Limits.HasProduct fun k : ℕ =>
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).obj ⟨k⟩],
      @Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit _ _ _ _ _
        (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
        DerivedCategory.instPretriangulated
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) _ E) →
    (hprodF : ∀ (X : ℕ → DerivedCategory (SheafOfModules (ringCatSheaf S))),
      Limits.PreservesLimit (Discrete.functor X) (unboundedTotalDirectImage φ)) →
    (hqcF : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
          ((unboundedTotalDirectImage φ).obj E))) →
    ∀ (B : ObjectProperty C),
      Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B →
      (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
        Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
          (Opposite.op U)).rightDerived p).obj M)) →
    ∀ (n : ℤ)
      (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E)) →
      (∀ i : ℤ, n < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) i).obj E)) →
      ∀ (i : ℤ) (hi : n + d < i) (U : C), B U → Limits.IsZero
        ((SheafOfModules.evaluation (ringCatSheaf R) (Opposite.op U)).obj
          ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) i).obj
            ((unboundedTotalDirectImage φ).obj E))) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro hcd hconv hprodF hqcF B hBcov hBacyc n E hqc hLE i hi U hU
  letI : HasDerivedCategory (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) :=
    HasDerivedCategory.standard _
  letI : Abelian (SheafOfModules (ringCatSheaf S)) :=
    SheafOfModules.instAbelian _
  letI : Abelian (SheafOfModules (ringCatSheaf R)) :=
    SheafOfModules.instAbelian _
  obtain ⟨hAdd', hDerived', _hTri'⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hDerived'
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    unboundedTotalDirectImage_isTriangulatedAux φ
  let F := unboundedTotalDirectImage φ
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf S))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : ∀ k : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules (ringCatSheaf R))) k).Additive :=
    fun k => DerivedCategory.instAdditiveShiftFunctorInt k
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf S))) :=
    DerivedCategory.instPretriangulated
  letI : Pretriangulated (DerivedCategory (SheafOfModules (ringCatSheaf R))) :=
    DerivedCategory.instPretriangulated
  have hELE : E.IsLE n := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    exact hLE j hj
  haveI : E.IsLE n := hELE
  have hTruncBound := truncBoundAux φ d hcd n E hqc hELE
  haveI := hprodF (fun k : ℕ =>
      (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).obj ⟨k⟩)
  have hFK := (hconv E hqc).map F
  obtain ⟨p, δ, hT⟩ := hFK
  have hedgeFE : IsIso ((Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge
      (ringCatSheaf R) U i).app (F.obj E)) :=
    edgeIsoAux φ E (fun m => hqcF E hqc m) B hBcov hBacyc U hU i
  haveI := hedgeFE
  apply Limits.IsZero.of_iso _ (asIso ((Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge
      (ringCatSheaf R) U i).app (F.obj E))).symm
  obtain ⟨hprod', a, b, hT', hproj, ePrev, im_, qm, hzero, hePrev, hδ, hSE, hq⟩ :=
    Stacks.Cohomology.HypercohomologyEdge.exists_milnor_shortExact_derivedSections
      (ringCatSheaf R) U
      ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) ⋙ F)
      (F.obj E) p ⟨δ, hT⟩ i
  have hz3 : Limits.IsZero (Limits.limit
      (((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) ⋙ F) ⋙
        Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U ⋙
        DerivedCategory.homologyFunctor
          (ModuleCat ((ringCatSheaf R).obj.obj (Opposite.op U))) i)) :=
    limitVanishingAux φ d n E hqc hELE i hi
      (fun m i hi => by
        haveI : (F.obj ((DerivedCategory.TStructure.t.truncGE m).obj E)).IsLE (n + d) :=
          hTruncBound m
        exact DerivedCategory.isZero_of_isLE _ (n + d) i hi)
      hqcF B hBcov hBacyc U hU
  have htrans : ∀ (k : ℕ), d - (k : ℤ) - 2 < i - 2 →
      IsIso ((DerivedCategory.homologyFunctor _ (i - 1)).map
        ((Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U).map
          (F.map ((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).map
            (CategoryTheory.homOfLE (Nat.le_succ k)).op)))) :=
    transitionDerivedSectionsIsoAux φ d hcd n E hqc hELE hqcF B hBcov hBacyc i U hU
  have hz1 : Limits.IsZero (Limits.cokernel (Limits.Pi.lift
      (f := fun k : ℕ => (((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) ⋙ F) ⋙
        Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U ⋙
        DerivedCategory.homologyFunctor _ (i - 1)).obj (Opposite.op k))
      (fun k : ℕ => Limits.Pi.π _ k -
      Limits.Pi.π _ (k + 1) ≫ ((((Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) ⋙ F) ⋙
        Stacks.Cohomology.HypercohomologyEdge.derivedSections (ringCatSheaf R) U ⋙
        DerivedCategory.homologyFunctor _ (i - 1)).map
        (CategoryTheory.homOfLE (Nat.le_succ k)).op)))) :=
    Stacks.InverseSystem.isZero_cokernel_milnorDifference _ _ (d - i + 1).toNat
      (fun k hk => htrans k (by omega))
  exact Stacks.CategoryTheory.Limits.isZero_X₂_of_shortExact hSE hz1 hz3


theorem derivedDirectImageBoundAssemblyAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    ∀ [hDerived : ((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ))],
    ∀ (hTri : @Functor.IsTriangulated _ _ _ _ _ _ (unboundedTotalDirectImage φ)
        (Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ) _ _ _ _ (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
        (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
        DerivedCategory.instPretriangulated DerivedCategory.instPretriangulated),
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M)))) →
    (hconv : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ [Limits.HasProduct fun k : ℕ =>
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).obj ⟨k⟩],
      @Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit _ _ _ _ _
        (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
        DerivedCategory.instPretriangulated
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) _ E) →
    (hprodF : ∀ (X : ℕ → DerivedCategory (SheafOfModules (ringCatSheaf S))),
      Limits.PreservesLimit (Discrete.functor X) (unboundedTotalDirectImage φ)) →
    (hqcF : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
          ((unboundedTotalDirectImage φ).obj E))) →
    (hd : ∃ B : ObjectProperty C, Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B ∧
      (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
        Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
          (Opposite.op U)).rightDerived p).obj M)) ∧
      (∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M →
        (∀ (U : C), B U → Limits.IsZero
          ((SheafOfModules.evaluation (ringCatSheaf R) (Opposite.op U)).obj M)) →
        Limits.IsZero M)) →
    ∀ (n : ℤ)
      (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E)) →
      (∀ i : ℤ, n < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) i).obj E)) →
      ∀ i : ℤ, n + d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj E)) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro hDerived hTri hcd hconv hprodF hqcF hd n E hqc hLE i hi
  letI := hDerived
  have hELE : E.IsLE n := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    exact hLE j hj
  obtain ⟨B, hBcov, hBacyc, hBdet⟩ := hd
  apply hBdet ((DerivedCategory.homologyFunctor _ i).obj
    ((unboundedTotalDirectImage φ).obj E)) (hqcF E hqc i)
  intro U hU
  exact derivedSectionsVanishingAux4 φ d hcd hconv hprodF hqcF B hBcov hBacyc n E hqc hLE i hi U hU

/-- A uniform cohomological bound on quasi-coherent modules extends to bounded-above
objects with quasi-coherent cohomology, given Postnikov convergence on the source,
preservation of countable products and of quasi-coherent cohomology by the derived
direct image, and an acyclic basis on the target site. -/
@[blueprint "stack_etale_derived_direct_image_bound_from_qcoh"]
theorem derivedDirectImageUpperBound_of_singleBound
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [_hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (d : ℤ) :
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    (hcd : ∀ (M : SheafOfModules (ringCatSheaf S)),
      SheafOfModules.isQuasicoherent (ringCatSheaf S) M →
      ∀ i : ℤ, d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj
            ((DerivedCategory.singleFunctor (SheafOfModules (ringCatSheaf S)) 0).obj M)))) →
    (hconv : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ [Limits.HasProduct fun k : ℕ =>
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E).obj ⟨k⟩],
      @Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit _ _ _ _ _
        (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
        DerivedCategory.instPretriangulated
        (Stacks.DerivedLimit.truncGETower (SheafOfModules (ringCatSheaf S)) E) _ E) →
    (hprodF : ∀ (X : ℕ → DerivedCategory (SheafOfModules (ringCatSheaf S))),
      Limits.PreservesLimit (Discrete.functor X) (unboundedTotalDirectImage φ)) →
    (hqcF : ∀ (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf S)) j).obj E)) →
      ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((DerivedCategory.homologyFunctor (SheafOfModules (ringCatSheaf R)) j).obj
          ((unboundedTotalDirectImage φ).obj E))) →
    (hd : ∃ B : ObjectProperty C, Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B ∧
      (∀ (U : C), B U → ∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M → ∀ (p : ℕ), 0 < p →
        Limits.IsZero (((SheafOfModules.evaluation (ringCatSheaf R)
          (Opposite.op U)).rightDerived p).obj M)) ∧
      (∀ (M : SheafOfModules (ringCatSheaf R)),
        SheafOfModules.isQuasicoherent (ringCatSheaf R) M →
        (∀ (U : C), B U → Limits.IsZero
          ((SheafOfModules.evaluation (ringCatSheaf R) (Opposite.op U)).obj M)) →
        Limits.IsZero M)) →
    ∀ (n : ℤ)
      (E : DerivedCategory (SheafOfModules (ringCatSheaf S))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) j).obj E)) →
      (∀ i : ℤ, n < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf S)) (c := ComplexShape.up ℤ) i).obj E)) →
      ∀ i : ℤ, n + d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage φ).obj E)) := by
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf S)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro hcd hconv hprodF hqcF hd n E hqc hLE i hi
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  exact derivedDirectImageBoundAssemblyAux φ d
    (unboundedTotalDirectImage_isTriangulatedAux φ) hcd hconv hprodF hqcF hd n E hqc hLE i hi
