module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_cohomology_finrank
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SmoothDualizingModule
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OnSpaceMonoidal
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHom
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomMonoidalComparison
import TauCeti.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseAlgebras
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseExteriorSymmetricAlgebra
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerPresheafModel
import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.RingedSpaceTrace

public section
open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules MonoidalClosed Opposite
namespace HodgeAtoms

private theorem lowDegreeDualPresheafIso
    {X : Scheme.{u}} (M N : X.Modules) :
    Nonempty (((CategoryTheory.ihom M.val).obj N.val) ≅
      Stacks.internalHom X.presheaf M.val N.val) := by
  let : MonoidalClosed (PresheafOfModulesOfCommRing X.presheaf) :=
    TauCeti.PresheafOfModules.monoidalClosed X.presheaf
  exact ⟨(Adjunction.rightAdjointUniq (ihom.adjunction M.val)
    (Stacks.PresheafOfModules.InternalHom.tensorLeftInternalHomAdjunction
      X.presheaf M.val)).app N.val⟩

private theorem lowDegreeDualIso
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] :
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    Nonempty ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf) ≅
      Stacks.Duality.dualModule M) := by
  letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  obtain ⟨Φiso⟩ := lowDegreeDualPresheafIso M
    (SheafOfModules.unit S.scheme.ringCatSheaf)
  refine ⟨Iso.refl _ ≪≫ (PresheafOfModules.sheafification
    (𝟙 S.scheme.ringCatSheaf.obj)).mapIso Φiso ≪≫ ?_⟩
  have hφ : Stacks.CategoryTheory.Sheaf.toRingCatMap (Opens.grothendieckTopology S.scheme)
      (𝟙 S.scheme.sheaf.obj) = 𝟙 S.scheme.ringCatSheaf.obj := by
    ext X
    simp [Stacks.CategoryTheory.Sheaf.toRingCatMap]
  have heq : (PresheafOfModules.sheafification (𝟙 S.scheme.ringCatSheaf.obj)).obj
        (Stacks.Duality.dualModule M).val =
      (Stacks.PresheafOfModules.moduleSheafification (Opens.grothendieckTopology S.scheme)
        (𝟙 S.scheme.sheaf.obj)).obj (Stacks.Duality.dualModule M).val := by
    simp only [Stacks.PresheafOfModules.moduleSheafification, hφ]
  exact eqToIso heq ≪≫ Stacks.SheafOfModules.sheafifySectionsIso (Stacks.Duality.dualModule M)

private theorem lowDegreeTensorIso
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (A B : S.scheme.Modules) :
    Nonempty (TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf A B ≅
      Stacks.Duality.tensorModule A B) :=
  ⟨TauCeti.SheafOfModules.tensorProductIso S.scheme.sheaf A B ≪≫
    (Stacks.SheafOfModules.OnSpace.sheafModuleLocalizedTensorIso
      S.scheme.toRingedSpace A B).symm ≪≫
    Stacks.SheafOfModules.OnSpace.sheafModuleTensorCompareIso
      S.scheme.toRingedSpace A B⟩

private noncomputable def lowDegreeExtCompIso
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (F : S.scheme.Modules) (X : (Opens S.scheme)ᵒᵖ) :
    ((PresheafOfModulesOfCommRing.exteriorPower (R := S.scheme.sheaf.obj) 2).obj F.val).obj X ≅
      (Stacks.PresheafOfModules.exteriorAlgebraPiece (2 : ℤ) F.val).obj X := by
  letI : Module ↥(S.scheme.sheaf.obj.obj X)
      ↥((Stacks.PresheafOfModules.exteriorAlgebraPieceAb (2 : ℤ) F.val).obj X) :=
    inferInstanceAs (Module ↥(S.scheme.sheaf.obj.obj X)
      ↥(Stacks.ExteriorAlgebra.intPiece ↥(S.scheme.sheaf.obj.obj X) ↥(F.val.obj X) (2 : ℤ)))
  refine ⟨ModuleCat.ofHom
      (LinearEquiv.ofEq _ _ (Stacks.ExteriorAlgebra.intPiece_ofNat _ _ 2).symm).toLinearMap,
    ModuleCat.ofHom
      (LinearEquiv.ofEq _ _ (Stacks.ExteriorAlgebra.intPiece_ofNat _ _ 2)).toLinearMap, ?_, ?_⟩
  · ext x
    exact Subtype.ext rfl
  · ext x
    exact Subtype.ext rfl

private theorem lowDegreePresheafExtIso
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (F : S.scheme.Modules) :
    Nonempty ((PresheafOfModulesOfCommRing.exteriorPower (R := S.scheme.sheaf.obj) 2).obj
        F.val ≅
      Stacks.PresheafOfModules.exteriorAlgebraPiece (2 : ℤ) F.val) :=
  ⟨PresheafOfModules.isoMk (fun X => lowDegreeExtCompIso S F X) (by
    intro X Y f
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro s
    show (((PresheafOfModulesOfCommRing.exteriorPower (R := S.scheme.sheaf.obj) 2).obj
          F.val).map f ≫
        (ModuleCat.restrictScalars
          (CommRingCat.Hom.hom (S.scheme.sheaf.obj.map f))).map
          (lowDegreeExtCompIso S F Y).hom) (ModuleCat.exteriorPower.mk s)
      = ((lowDegreeExtCompIso S F X).hom ≫
          (Stacks.PresheafOfModules.exteriorAlgebraPiece (2 : ℤ) F.val).map f)
          (ModuleCat.exteriorPower.mk s)
    change (ModuleCat.restrictScalars
          (CommRingCat.Hom.hom (S.scheme.sheaf.obj.map f))).map
          (lowDegreeExtCompIso S F Y).hom
        (((PresheafOfModulesOfCommRing.exteriorPower (R := S.scheme.sheaf.obj) 2).obj
          F.val).map f (ModuleCat.exteriorPower.mk s))
      = (Stacks.PresheafOfModules.exteriorAlgebraPiece (2 : ℤ) F.val).map f
          ((lowDegreeExtCompIso S F X).hom (ModuleCat.exteriorPower.mk s))
    apply Subtype.ext
    simp only [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
    change ((exteriorPower.ιMulti _ _ (fun j => F.val.map f (s j)) :
        ↥(⋀[↥(S.scheme.sheaf.obj.obj Y)]^2 ↥(F.val.obj Y))) :
        ExteriorAlgebra ↥(S.scheme.sheaf.obj.obj Y) ↥(F.val.obj Y))
      = Stacks.ExteriorAlgebra.mapₛₗ _ _
          ((exteriorPower.ιMulti _ _ s :
            ↥(⋀[↥(S.scheme.sheaf.obj.obj X)]^2 ↥(F.val.obj X))) :
            ExteriorAlgebra ↥(S.scheme.sheaf.obj.obj X) ↥(F.val.obj X))
    exact (congrArg (ExteriorAlgebra.ιMulti _ _) (funext fun j => by
      rw [PresheafOfModules.restrictₛₗ_apply])).trans
      (Stacks.ExteriorAlgebra.mapₛₗ_ιMulti _ (F.val.restrictₛₗ f) _ s).symm)⟩

private theorem lowDegreeOmegaIso
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    Nonempty ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
        (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme) ≅
      Stacks.Duality.dualizingModule S.structureMap) := by
  letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
  obtain ⟨eDiff⟩ : Nonempty (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
      ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials S.structureMap) := by
    obtain ⟨e, -⟩ := HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials
      S.scheme S.structureMap rfl
    exact ⟨e.symm ≪≫ Iso.refl _
      ≪≫ (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise _).symm ≪≫ Iso.refl _⟩
  obtain ⟨eP⟩ := lowDegreePresheafExtIso S
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials S.structureMap)
  obtain ⟨eExt⟩ : Nonempty ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials S.structureMap)
      ≅ Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower
          (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials S.structureMap) 2) :=
    ⟨SheafOfModules.exteriorPowerIso 2 _
      ≪≫ (PresheafOfModules.sheafification (𝟙 _)).mapIso eP
      ≪≫ Stacks.SheafOfModules.presheafModelExteriorPowerIso (Opens.grothendieckTopology S.scheme) _
          (Stacks.SheafOfModules.algebras _ _) (Stacks.SheafOfModules.sheafifySectionsIso _).symm 2⟩
  obtain ⟨eSt⟩ := (Stacks.Duality.nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth
    S.structureMap 2).2
  exact ⟨(SheafOfModules.exteriorPower S.scheme.sheaf 2).mapIso eDiff ≪≫ eExt ≪≫ eSt.symm⟩

/-- The Serre-duality dimension equality in the degrees that can be nonzero on a surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.low_degree_dimension_duality"]
theorem surfaceLineBundleLowDegreeDimensionDuality
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let ΩS := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
    let ωS := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let Mdual := (ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)
    let F := M
    let Fdual := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Mdual
    let dim : S.scheme.Modules → ℤ → ℕ := fun G q =>
      if hq : 0 ≤ q then
        letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme G q.toNat
        Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat)
      else 0
    ∀ q : ℤ, 0 ≤ q → q ≤ 2 → dim Fdual q = dim F (2 - q) := by
  refine fun q hq0 hq2 => ?_
  letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  obtain ⟨eΩ⟩ := lowDegreeOmegaIso S
  obtain ⟨eD⟩ := lowDegreeDualIso S M
  obtain ⟨eT⟩ := lowDegreeTensorIso S
    ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
      (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme))
    ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf))
  have eFdual : TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf
        ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
          (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme))
        ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)) ≅
      Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule S.structureMap)
        (Stacks.Duality.dualModule M) :=
    eT ≪≫ ((Stacks.SheafOfModules.Tensor.sheafTensor S.scheme.sheaf).mapIso eΩ).app _
      ≪≫ ((Stacks.SheafOfModules.Tensor.sheafTensor S.scheme.sheaf).obj
        (Stacks.Duality.dualizingModule S.structureMap)).mapIso eD
  have hfin : ∀ n : ℕ, n ≤ 2 →
      @Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf
          ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
            (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme))
          ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf))) n) _ _
        (AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme _ n) =
      @Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (2 - n)) _ _
        (AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme M (2 - n)) := by
    intro n hn
    have h1 := (surfaceStacksCohomologyFinrankEq S.structureMap
      (TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf
        ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
          (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme))
        ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf))) n).symm
    have h2 : Module.finrank ℂ (Stacks.Duality.sheafCohomology S.structureMap
          (TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf
            ((SheafOfModules.exteriorPower S.scheme.sheaf 2).obj
              (AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme))
            ((CategoryTheory.ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)))
          (n : ℤ)) =
        Module.finrank ℂ (Stacks.Duality.sheafCohomology S.structureMap
          (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule S.structureMap)
            (Stacks.Duality.dualModule M)) (n : ℤ)) := by
      apply LinearEquiv.finrank_eq
      letI : HasDerivedCategory (SheafOfModules (Stacks.structureSheafRing
          S.scheme.toRingedSpace)) := HasDerivedCategory.standard _
      letI : HasDerivedCategory S.scheme.Modules := HasDerivedCategory.standard _
      letI : HasDerivedCategory (ModuleCat
          (Stacks.Cohomology.GlobalKunneth.baseRing S.scheme.toRingedSpace)) :=
        HasDerivedCategory.standard _
      exact ((ModuleCat.restrictScalars
        (Stacks.Duality.globalRingHom S.structureMap)).mapIso
        ((DerivedCategory.homologyFunctor _ (n : ℤ)).mapIso
          ((Stacks.Cohomology.GlobalKunneth.baseSections S.scheme.toRingedSpace).mapIso
            ((DerivedCategory.singleFunctor _ 0).mapIso eFdual)))).toLinearEquiv
    have h3 := surfaceLineBundleStacksFinrank S hSdim M (n : ℤ) (2 - (n : ℤ)) (by omega)
    have h4 := surfaceStacksCohomologyFinrankEq S.structureMap M (2 - n)
    have hcast : ((2 - n : ℕ) : ℤ) = 2 - (n : ℤ) := by omega
    rw [hcast] at h4
    exact h1.trans (h2.trans (h3.trans h4))
  have hc : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hfin 0 (by norm_num)
  · exact hfin 1 (by norm_num)
  · exact hfin 2 (by norm_num)

end HodgeAtoms

end
