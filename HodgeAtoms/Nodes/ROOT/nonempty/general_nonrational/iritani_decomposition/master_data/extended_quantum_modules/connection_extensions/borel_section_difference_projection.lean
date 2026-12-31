module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

public section

open CategoryTheory

namespace HodgeAtoms

/-- The Borel projection to a point kills the difference of the Borel section
classes at two fixed points: each section class maps back to the common class,
so their difference maps to zero. This is the projection-kernel step only; it
uses no fibration exactness. -/
@[blueprint "borel_section_difference_projection"]
theorem borelSectionDifference_projection_eq_zero
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {w w' : Y} (hw : ∀ t : ℂˣ, t • w = w) (hw' : ∀ t : ℂˣ, t • w' = w')
    (k n : ℕ)
    (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
      (borelApproximation PUnit.{1} k) n)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map
        (borelApproximationMap (ContinuousMap.const Y PUnit.unit)
          (fun _ _ => Subsingleton.elim _ _) k)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
              (fun t _ => (hw t).symm) k)).hom σ -
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} w')
              (fun t _ => (hw' t).symm) k)).hom σ) = 0 := by
  have hproj : ∀ (x : Y) (hx : ∀ t : ℂˣ, t • x = x),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => Subsingleton.elim _ _) k)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ ℤ)).map
            (borelApproximationMap (ContinuousMap.const PUnit.{1} x)
              (fun t _ => (hx t).symm) k)).hom σ) = σ := by
    intro x hx
    have hid := (borelApproximationMap_const_comp_singularHomology_map_id x k n
      (fun t _ => (hx t).symm) (fun _ _ => Subsingleton.elim _ _)).2
    have hmap := congrArg (fun g => g.hom) hid
    have happ := LinearMap.congr_fun hmap σ
    rw [CategoryTheory.Functor.map_comp] at happ
    simpa using happ
  rw [map_sub, hproj w hw, hproj w' hw', sub_self]

end HodgeAtoms
