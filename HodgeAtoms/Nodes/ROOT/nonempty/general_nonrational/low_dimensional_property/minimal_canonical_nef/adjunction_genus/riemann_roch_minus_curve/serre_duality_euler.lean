module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Hironaka.Scheme.Modules.IdealSheaf
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality
public section
open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

/-- Serre duality Euler characteristics on a smooth projective surface. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler"]
theorem serreDualityEuler
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (C : AlgebraicGeometry.Scheme) [IsIntegral C]
    (f : C ⟶ AlgebraicGeometry.Spec (.of ℂ))
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hC : topologicalKrullDim C = 1)
    [TauCeti.SheafOfModules.IsInvertible i.ker.toModules] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let ΩS := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
    let ωS := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let Ounit := SheafOfModules.unit S.scheme.ringCatSheaf
    let Mminus := i.ker.toModules
    let MminusDual := (ihom Mminus).obj Ounit
    let OminusTensor := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS MminusDual
    (Scheme.Modules.eulerCharBelow ℂ S.scheme OminusTensor 3 =
      Scheme.Modules.eulerCharBelow ℂ S.scheme Mminus 3) ∧
    (Scheme.Modules.eulerCharBelow ℂ S.scheme ωS 3 =
      Scheme.Modules.eulerCharBelow ℂ S.scheme Ounit 3) := by
  letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
  letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
  letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
    TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
  let ΩS : S.scheme.Modules := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
  let ωS : S.scheme.Modules := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
  let Ounit : S.scheme.Modules := SheafOfModules.unit S.scheme.ringCatSheaf
  let Mminus := i.ker.toModules
  let MminusDual : S.scheme.Modules := (ihom Mminus).obj Ounit
  let OminusTensor := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS MminusDual
  have hM := surfaceLineBundleSerreDuality S hSdim hS Mminus
  rcases hM with ⟨_, _, hdimM⟩
  change (Scheme.Modules.eulerCharBelow ℂ S.scheme OminusTensor 3 =
      Scheme.Modules.eulerCharBelow ℂ S.scheme Mminus 3) ∧
    (Scheme.Modules.eulerCharBelow ℂ S.scheme ωS 3 =
      Scheme.Modules.eulerCharBelow ℂ S.scheme Ounit 3)
  constructor
  · letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 0) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OminusTensor 0
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 2) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Mminus 2
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OminusTensor 1
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Mminus 1
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 2) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OminusTensor 2
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 0) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Mminus 0
    have h0 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 0) =
        Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 2) := by
      simpa using hdimM 0
    have h1 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 1) =
        Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 1) := by
      simpa using hdimM 1
    have h2 : Module.finrank ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OminusTensor 2) =
        Module.finrank ℂ
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Mminus 0) := by
      simpa using hdimM 2
    have hdefO := _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def
      (k := ℂ) (X := S.scheme) (M := (OminusTensor : S.scheme.Modules)) (n := 3)
    have hdefM := _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def
      (k := ℂ) (X := S.scheme) (M := Mminus) (n := 3)
    rw [hdefO, hdefM]
    simp [Finset.sum_range_succ, h0, h1, h2]
    ring
  · let OunitTensor : S.scheme.Modules := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS
      ((ihom Ounit).obj (SheafOfModules.unit S.scheme.ringCatSheaf))
    letI : TauCeti.SheafOfModules.IsInvertible Ounit :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit S.scheme
    have hSDO := surfaceLineBundleSerreDuality S hSdim hS Ounit
    rcases hSDO with ⟨_, _, hdimO⟩
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OunitTensor 0) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OunitTensor 0
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Ounit 2) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Ounit 2
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OunitTensor 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OunitTensor 1
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Ounit 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Ounit 1
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology OunitTensor 2) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme OunitTensor 2
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Ounit 0) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme Ounit 0
    let dim : S.scheme.Modules → ℤ → ℕ := fun G q =>
      if hq : 0 ≤ q then
        letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat) :=
          AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ S.scheme G q.toNat
        Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat)
      else 0
    have h0 : dim OunitTensor 0 = dim Ounit 2 := by
      simpa [dim, ΩS, ωS, OunitTensor] using hdimO 0
    have h1 : dim OunitTensor 1 = dim Ounit 1 := by
      simpa [dim, ΩS, ωS, OunitTensor] using hdimO 1
    have h2 : dim OunitTensor 2 = dim Ounit 0 := by
      simpa [dim, ΩS, ωS, OunitTensor] using hdimO 2
    have h0' := h0
    have h1' := h1
    have h2' := h2
    simp [dim] at h0' h1' h2'
    have hdefTensor := _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def
      (k := ℂ) (X := S.scheme) (M := (OunitTensor : S.scheme.Modules)) (n := 3)
    have hdefUnit := _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def
      (k := ℂ) (X := S.scheme) (M := Ounit) (n := 3)
    have hEulerTensor : Scheme.Modules.eulerCharBelow ℂ S.scheme OunitTensor 3 =
        Scheme.Modules.eulerCharBelow ℂ S.scheme Ounit 3 := by
      rw [hdefTensor, hdefUnit]
      simp [Finset.sum_range_succ, h0', h1', h2']
      ring
    letI : MonoidalCategory (SheafOfModules S.scheme.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : MonoidalClosed (SheafOfModules S.scheme.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    have hDualIsoBase :
        @CategoryTheory.Iso (SheafOfModules S.scheme.ringCatSheaf) (inferInstance)
          ((ihom Ounit).obj (SheafOfModules.unit S.scheme.ringCatSheaf)) Ounit := by
      change (ihom Ounit).obj
          (CategoryTheory.MonoidalCategoryStruct.tensorUnit
            (SheafOfModules S.scheme.ringCatSheaf)) ≅ Ounit
      exact CategoryTheory.MonoidalClosed.unitIsoSelf
        (C := SheafOfModules S.scheme.ringCatSheaf) Ounit
    have hTensorIsoBase :
        @CategoryTheory.Iso (SheafOfModules S.scheme.ringCatSheaf) (inferInstance)
          OunitTensor ωS := by
      simpa [Ounit, OunitTensor, TauCeti.SheafOfModules.tensorUnit_eq] using
        (TauCeti.SheafOfModules.tensorProductIso S.scheme.sheaf ωS
          ((ihom Ounit).obj (SheafOfModules.unit S.scheme.ringCatSheaf)) ≪≫
          (ωS.tensorUnderlyingIso
            ((ihom Ounit).obj (SheafOfModules.unit S.scheme.ringCatSheaf))).symm ≪≫
          CategoryTheory.MonoidalCategory.whiskerLeftIso ωS hDualIsoBase ≪≫
          CategoryTheory.MonoidalCategoryStruct.rightUnitor ωS)
    let moduleCategoryFunctor :
        SheafOfModules S.scheme.ringCatSheaf ⥤ S.scheme.Modules :=
      { obj := fun M => M
        map := fun {M N} f => f
        map_id := by intro M; rfl
        map_comp := by intro M N P f g; rfl }
    have hTensorIso : OunitTensor ≅ ωS := by
      simpa [moduleCategoryFunctor] using moduleCategoryFunctor.mapIso hTensorIsoBase
    calc
      Scheme.Modules.eulerCharBelow ℂ S.scheme ωS 3 =
          Scheme.Modules.eulerCharBelow ℂ S.scheme OunitTensor 3 :=
        (_root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr
          (k := ℂ) (X := S.scheme) hTensorIso 3).symm
      _ = Scheme.Modules.eulerCharBelow ℂ S.scheme Ounit 3 := hEulerTensor

end HodgeAtoms
