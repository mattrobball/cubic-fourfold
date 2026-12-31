module
public import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CurvePicardBaseCase
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.Basic

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A normalized component of a geometric genus zero marked map is
a nontrivial smooth integral curve embedded in the source. -/
theorem bigJFixed_normalized_branch {S Y : Scheme.{0}} (sY : Y ⟶ S)
    {K : Type} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    IsIntegral f.normalization ∧ Nontrivial f.normalization ∧ Mono ν ∧
      Smooth (ν ≫ C.toBase) ∧ IsSeparated (ν ≫ C.toBase) := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  have : QuasiCompact f := inferInstanceAs
    (QuasiCompact (C.total.fromSpecResidueField hE.1.genericPoint))
  have : QuasiSeparated f :=
    AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace f
  let ν := f.fromNormalization
  show IsIntegral f.normalization ∧ Nontrivial f.normalization ∧ Mono ν ∧
    Smooth (ν ≫ C.toBase) ∧ IsSeparated (ν ≫ C.toBase)
  have : Stacks.AlgebraicGeometry.IsNormal f.normalization :=
    Stacks.AlgebraicGeometry.isNormal_normalization_fromSpecResidueField
      hE.1.genericPoint
  have : AlgebraicGeometry.IsIntegral f.normalization :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  have : AlgebraicGeometry.IsFinite ν :=
    HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K C.toBase
      hE.1.genericPoint
  have : AlgebraicGeometry.IsNoetherian C.total := {
    __ := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian C.toBase
    __ := QuasiCompact.compactSpace_of_compactSpace C.toBase }
  let : f.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
  have : AlgebraicGeometry.IsProper (f.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (AlgebraicGeometry.IsProper (ν ≫ C.toBase))
  obtain ⟨-, -, hcurveN, -, -, -⟩ :=
    HodgeAtoms.component_generic_normalization_is_modification K C.toBase hE
  have : f.normalization.IsCurveOver K := hcurveN
  have hdim1 : topologicalKrullDim f.normalization = 1 :=
    AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  have hNontriv : Nontrivial f.normalization :=
    TauCeti.nontrivial_of_topologicalKrullDim_pos (by rw [hdim1]; decide)
  have : Stacks.AlgebraicGeometry.IsCurve K (f.normalization ↘ Spec (.of K)) :=
    { toIsVariety :=
        { toIsIntegral := inferInstance
          toIsSeparated := inferInstance
          toLocallyOfFiniteType := inferInstance
          toQuasiCompact := inferInstance }
      topologicalKrullDim_eq_one := hdim1 }
  have hSmooth : Smooth (f.normalization ↘ Spec (.of K)) :=
    Stacks.AlgebraicGeometry.smooth_of_isNormal_of_isCurve K
      (f.normalization ↘ Spec (.of K))
  refine ⟨inferInstance, hNontriv, ?_, hSmooth, inferInstance⟩
  exact HodgeAtoms.Stack.mono_markedMap_fromNormalization sY k n ξ hE

end HodgeAtoms
