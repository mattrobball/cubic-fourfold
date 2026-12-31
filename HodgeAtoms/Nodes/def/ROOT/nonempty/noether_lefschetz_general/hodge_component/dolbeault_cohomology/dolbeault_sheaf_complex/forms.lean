module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Relative
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- The presheaf of complex vector spaces `U ↦ A^{p,r}(U)` of smooth forms of type `(p,r)` on a
complex manifold `Y`: sections over `U` are the `(p,r)`-type forms on `U` with complex
coefficients, and restriction along `V ≤ U` is Tau Ceti's pullback of type forms along the
inclusion `V ↪ U`. The specialization to `ℂ` is the mathematics: `Y` is a complex manifold
(modelled on a complex vector space) and Dolbeault type `(p,r)` is defined using the complex
structure and complex-valued forms, so both the manifold and the coefficients are complex. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms"]
noncomputable def HodgeAtoms.dolbeaultFormsPresheaf
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) : (Opens Y)ᵒᵖ ⥤ ModuleCat.{u} ℂ :=
  { obj := fun U =>
      ModuleCat.of ℂ
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U.unop).typeForms (F := ℂ) p r)
    map := fun {U V} i =>
      ModuleCat.ofHom
        (TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le) p r)
    map_id := fun U => by
      apply ModuleCat.hom_ext
      show TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) (𝟙 U).unop.le)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) (𝟙 U).unop.le) p r =
        LinearMap.id
      have hfun : TopologicalSpace.Opens.inclusion (𝟙 U).unop.le =
          (id : ↥U.unop → ↥U.unop) := by
        funext x
        rfl
      rw [TauCeti.SmoothAlmostComplexStructure.mpullbackType_congr hfun _ _ contMDiff_id
        (TauCeti.isPseudoholomorphic_id _)]
      exact TauCeti.SmoothAlmostComplexStructure.mpullbackType_id _ p r
    map_comp := fun {U V W} i j => by
      apply ModuleCat.hom_ext
      show TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
          (contMDiff_inclusion (I := 𝓘(ℝ, E)) (i ≫ j).unop.le)
          (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) (i ≫ j).unop.le) p r =
        TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
            (contMDiff_inclusion (I := 𝓘(ℝ, E)) j.unop.le)
            (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) j.unop.le) p r ∘ₗ
          TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
            (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le)
            (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le) p r
      have hfun : TopologicalSpace.Opens.inclusion i.unop.le ∘
            TopologicalSpace.Opens.inclusion j.unop.le =
          TopologicalSpace.Opens.inclusion (i ≫ j).unop.le := by
        funext x
        rfl
      have hcomp := TauCeti.SmoothAlmostComplexStructure.mpullbackType_comp (F := ℂ)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) j.unop.le)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) j.unop.le)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) i.unop.le)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) i.unop.le) p r
      rw [TauCeti.SmoothAlmostComplexStructure.mpullbackType_congr hfun _ _
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) (i ≫ j).unop.le)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) (i ≫ j).unop.le)] at hcomp
      exact hcomp }

end
