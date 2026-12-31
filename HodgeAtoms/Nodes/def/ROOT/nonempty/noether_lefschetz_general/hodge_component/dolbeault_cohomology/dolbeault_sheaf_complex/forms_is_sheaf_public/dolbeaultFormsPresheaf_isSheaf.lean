module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf
public import Mathlib.LinearAlgebra.TensorPower.Basic

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u v




/-- The presheaf `U ↦ A^{p,r}(U)` of smooth `(p,r)`-forms on a complex manifold `Y` is a sheaf for
the open-cover topology of `Y`: smooth forms of type `(p,r)` glue uniquely from compatible local
families (smoothness and type are local conditions). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf"]
theorem HodgeAtoms.dolbeaultFormsPresheaf_isSheaf
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of Y))
      (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r) := by
  refine HodgeAtoms.isSheaf_of_pointwise_values (V := E [⋀^Fin (p + r)]→L[ℝ] ℂ)
    (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r)
    (fun W ξ y => (ξ.1.1 y : E [⋀^Fin (p + r)]→L[ℝ] ℂ)) ?_ ?_ ?_
  · intro W a b h
    exact Subtype.ext (Subtype.ext (funext fun y => congrFun h y))
  · intro W W' h ξ y
    exact HodgeAtoms.dolbeaultFormsPresheaf_map_value Y p r W W' h ξ y
  · intro ι W U sf s0 hcov hle hagree
    exact HodgeAtoms.dolbeaultFormsPresheaf_exists_glue Y p r ι W U sf s0 hcov hle hagree

end
