module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

open CategoryTheory TopologicalSpace
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- The Dolbeault operator commutes with restriction of smooth forms: for opens `V ≤ U`,
restricting a smooth `(p,r)`-form from `U` to `V` and then applying `∂̄` on `V` agrees with
applying `∂̄` on `U` and then restricting the `(p,r+1)`-form to `V`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.dbar_naturality"]
theorem HodgeAtoms.dolbeaultDbar_naturality
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) (U V : (Opens Y)ᵒᵖ) (i : U ⟶ V) :
    (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).map i ≫
        ModuleCat.ofHom ((ofComplexManifold E ↥V.unop).delBarType (F := ℂ) p r) =
      ModuleCat.ofHom ((ofComplexManifold E ↥U.unop).delBarType (F := ℂ) p r) ≫
        (HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p (r + 1)).map i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  have hmap (q : ℕ)
      (α : (ofComplexManifold E ↥U.unop).typeForms (F := ℂ) p q) :
      ((HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p q).map i).hom α =
        TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le) p q α := rfl
  change (ofComplexManifold E ↥V.unop).delBarType (F := ℂ) p r
      (((HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r).map i).hom ξ) =
    ((HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p (r + 1)).map i).hom
      ((ofComplexManifold E ↥U.unop).delBarType (F := ℂ) p r ξ)
  rw [hmap r ξ, hmap (r + 1) _]
  exact TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackType
    (ofComplexManifold E ↥V.unop)
    (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le)
    (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le) p r ξ

end
