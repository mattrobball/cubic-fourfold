module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.finite_modification_h1_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import TauCeti.AlgebraicGeometry.Curves.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If a scheme-theoretic irreducible component of a prestable curve has vanishing `H¹`,
then the normalization obtained from its generic point also has vanishing `H¹`. -/
@[blueprint "stable_map_component_normalization_h1_zero"]
theorem subsingleton_cohomology_one_normalization_of_component
    (K : Type u) [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [IsNoetherian X] {E : Set X} (hE : E ∈ irreducibleComponents X)
    (hC : let C := X.irreducibleComponent E hE
      letI : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1)) :
    Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (X.fromSpecResidueField hE.1.genericPoint).normalization.ringCatSheaf)
      1) := by
  let C := X.irreducibleComponent E hE
  letI : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
  let f := X.fromSpecResidueField hE.1.genericPoint
  letI : QuasiCompact f := by infer_instance
  letI : QuasiSeparated f := by infer_instance
  let N := f.normalization
  letI : N.Over (Spec (.of K)) := ⟨f.fromNormalization ≫ p⟩
  obtain ⟨ν, hCurveC, hCurveN, hFinite, hModification, hOver, hFactor⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K p hE
  letI : Scheme.IsCurveOver (X := C) K := hCurveC
  letI : Scheme.IsCurveOver (X := N) K := hCurveN
  letI : IsFinite ν := hFinite
  letI : IsModification ν := hModification
  letI : ν.IsOver (Spec (.of K)) := hOver
  have hComponent :
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) := hC
  exact HodgeAtoms.subsingleton_cohomology_one_of_finite_modification K ν hComponent

end HodgeAtoms
