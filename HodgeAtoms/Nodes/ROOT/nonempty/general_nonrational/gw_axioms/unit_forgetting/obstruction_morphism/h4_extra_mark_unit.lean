module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_unit_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_exceptional

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

/-- The local extra-mark model on a chart carrying the two stable maps suffices
for the structure-sheaf unit, without identifying a particular chosen stabilization. -/
theorem extraMarkStructureSheafUnit
    (V : SmoothProjectiveComplexVariety) (n : ℕ) (S : Over (Spec (.of ℂ)))
    [IsLocallyNoetherian S.left]
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hn : 0 < n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hζ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (δ : S.left ⟶ ζ.obj.of.obj.curve.total)
    (hδ : δ ≫ ζ.obj.of.obj.curve.toBase = 𝟙 S.left)
    (hmodel : extraMarkFiberDescription hn
      (PrestableMap.const (q := 𝟙 S.left) ξ.obj.of.obj.curve (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S.left) ζ.obj.of.obj.curve (𝟙 _) (by simp))
      (Iso.refl S.left) ρ hbase δ hδ) :
    IsIso (derivedStructureSheafUnit ρ) := by
  obtain ⟨-, -, -, hmarks, hgeo⟩ :=
    (extraMarkFiberDescription_iff hn
      (PrestableMap.const (q := 𝟙 S.left) ξ.obj.of.obj.curve (𝟙 _) (by simp))
      (PrestableMap.const (q := 𝟙 S.left) ζ.obj.of.obj.curve (𝟙 _) (by simp))
      (Iso.refl S.left) ρ hbase δ hδ).mp hmodel
  let π := ζ.obj.of.obj.curve.toBase
  have hfiber : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      IsIso (derivedStructureSheafUnit
        (pullback.map ξ.obj.of.obj.curve.toBase s π s ρ (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp))) := by
    intro K _ _ s
    exact (stabilization_fiber_unit V β n hn hβn S ξ hβ ζ hζ ρ hbase hmap hmarks K s
      (extraMark_isIso_off_finite (hgeo K s))).2.1
  have hfiber' : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      IsIso (derivedStructureSheafUnit
        (pullback.map (ρ ≫ π) s π s ρ (𝟙 _) (𝟙 _) (by simp) (by simp))) := by
    intro K _ _ s
    have aux (p : ξ.obj.of.obj.curve.total ⟶ S.left) (e : ρ ≫ π = p) :
        IsIso (derivedStructureSheafUnit
          (pullback.map p s π s ρ (𝟙 _) (𝟙 _) (by simpa using e.symm) (by simp))) →
        IsIso (derivedStructureSheafUnit
          (pullback.map (ρ ≫ π) s π s ρ (𝟙 _) (𝟙 _) (by simp) (by simp))) := by
      subst p
      exact id
    exact aux _ hbase (hfiber K s)
  have hpre : PrestableFamily (ρ ≫ π) := by
    rw [show ρ ≫ π = ξ.obj.of.obj.curve.toBase from hbase]
    infer_instance
  have : IsProper ρ := IsProper.of_comp ρ π
  have : LocallyOfFinitePresentation ρ := locallyOfFinitePresentation_of_comp ρ π
  exact (stabilizationUnitBaseChange π ρ
    (inferInstance : PrestableFamily π).atWorstNodalOfRelativeDimensionOne
    hpre.atWorstNodalOfRelativeDimensionOne hfiber').1

end HodgeAtoms.Stack
