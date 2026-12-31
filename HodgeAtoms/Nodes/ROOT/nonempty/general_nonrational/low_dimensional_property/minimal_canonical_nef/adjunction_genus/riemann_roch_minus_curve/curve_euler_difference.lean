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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler
@[expose] public section
open CategoryTheory MonoidalCategory MonoidalClosed TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.curve_euler_difference"]
theorem riemannRochMinusCurveEulerDifference
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (C : Scheme) [IsIntegral C]
    (f : C ⟶ Spec (.of ℂ))
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (hOver : i ≫ S.structureMap = f)
    (hC : topologicalKrullDim C = 1) :
    letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : C.Over (Spec (.of ℂ)) := ⟨f⟩
    let OS : S.scheme.Modules := SheafOfModules.unit S.scheme.ringCatSheaf
    let Ominus : S.scheme.Modules := i.ker.toModules
    let Oplus : S.scheme.Modules := (ihom Ominus).obj OS
    let ΩS := S.scheme.relativeDifferentials ℂ
    let ωS : S.scheme.Modules := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let L : S.scheme.Modules := ωS ⊗ Oplus
    let LC : C.Modules := (Scheme.Modules.pullback i).obj L
    let OC : C.Modules := SheafOfModules.unit C.ringCatSheaf
    2 * (Scheme.Modules.eulerCharBelow ℂ S.scheme Ominus 3 -
      Scheme.Modules.eulerCharBelow ℂ S.scheme OS 3) =
      Scheme.Modules.eulerCharBelow ℂ C LC 3 -
        Scheme.Modules.eulerCharBelow ℂ C OC 3 := by
  subst f
  let : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
  let : C.Over (Spec (.of ℂ)) := ⟨i ≫ S.structureMap⟩
  obtain ⟨_, hI, _, _, _, _, _, _, _, _, _, hCurve⟩ :=
    structure_sequence_euler S.scheme S.structureMap C i hC
  let : TauCeti.SheafOfModules.IsInvertible i.ker.toModules := hI
  have hTwist := twisted_structure_sequence_euler S.scheme S.structureMap C i hC
  obtain ⟨hTwistedDual, hCanonical⟩ :=
    serreDualityEuler S hSdim hS C (i ≫ S.structureMap) i rfl hC
  let ωS : S.scheme.Modules :=
    (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj (S.scheme.relativeDifferentials ℂ)
  let Oplus : S.scheme.Modules :=
    (ihom i.ker.toModules).obj (SheafOfModules.unit S.scheme.ringCatSheaf)
  have hLine : Scheme.Modules.eulerCharBelow ℂ S.scheme (ωS ⊗ Oplus) 3 =
      Scheme.Modules.eulerCharBelow ℂ S.scheme i.ker.toModules 3 := by
    let e : ωS ⊗ Oplus ≅ TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Oplus :=
      ωS.tensorUnderlyingIso Oplus ≪≫ (TauCeti.SheafOfModules.tensorProductIso _ ωS Oplus).symm
    exact (Scheme.Modules.eulerCharBelow_congr (X := S.scheme) ℂ e 3).trans hTwistedDual
  dsimp only [ωS, Oplus] at hLine
  dsimp only at hCurve hTwist hCanonical ⊢
  rw [hTwist, hCurve]
  erw [hLine, hCanonical]
  ring

end HodgeAtoms
