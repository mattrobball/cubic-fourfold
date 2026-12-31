module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.dbar_naturality
public import Mathlib.CategoryTheory.Sites.Sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf_public.dolbeaultFormsPresheaf_isSheaf

@[expose] public section

open CategoryTheory TopologicalSpace
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- The degree-`r` differential of the smooth Dolbeault complex: the morphism of sheaves
`A^{p,r} ⟶ A^{p,r+1}` given on each open `U` by Tau Ceti’s `delBarType` at type `(p,r)`; it is natural in
`U` by `HodgeAtoms.dolbeaultDbar_naturality`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential"]
noncomputable def HodgeAtoms.dolbeaultSheafDifferential
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p r : ℕ) :
    (⟨HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r,
        HodgeAtoms.dolbeaultFormsPresheaf_isSheaf (E := E) Y p r⟩ :
          Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)) ⟶
      (⟨HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p (r + 1),
        HodgeAtoms.dolbeaultFormsPresheaf_isSheaf (E := E) Y p (r + 1)⟩ :
          Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)) :=
  ⟨⟨fun U => ModuleCat.ofHom ((ofComplexManifold E ↥U.unop).delBarType (F := ℂ) p r),
    fun {U V} i => HodgeAtoms.dolbeaultDbar_naturality Y p r U V i⟩⟩

end
