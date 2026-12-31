module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.coversTop_of_epi_sigma_desc_representables
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.epi_sigma_desc_of_coversTop_representables
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.epi_sigma_desc_sections_of_epi
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.geometricMorphism_epi_sigma_desc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

/-- A target-site cover refining the inverse image of a source family. -/
@[blueprint "module_inverse_image_local_chart_cover"]
theorem moduleInverseImageLocalChartCover
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {I₀ : Type w} (X : I₀ → C) (hX : J.CoversTop X) :
    ∃ (I : Type w) (Y : I → D) (index : I → I₀)
      (p : ∀ i, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X (index i))))).obj.obj
        (op (Y i))), K.CoversTop Y := by
  classical
  -- The source family gives a jointly epimorphic family of representable sheaves.
  have h1 : Epi (CategoryTheory.Limits.Sigma.desc (fun j : I₀ =>
      CategoryTheory.Limits.IsTerminal.from CategoryTheory.Limits.terminalIsTerminal
        ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j))))) :=
    epi_sigma_desc_of_coversTop_representables X hX
  -- A geometric morphism sends it to a jointly epimorphic family of inverse images.
  have h2 : Epi (CategoryTheory.Limits.Sigma.desc (fun j : I₀ =>
      CategoryTheory.Limits.IsTerminal.from CategoryTheory.Limits.terminalIsTerminal
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))))) :=
    geometricMorphism_epi_sigma_desc f X h1
  -- Refine by representables over all sections of the inverse images.
  have h3 : Epi (CategoryTheory.Limits.Sigma.desc
      (fun (i : Σ (j : I₀) (d : D),
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))).obj.obj (op d)) =>
      CategoryTheory.Limits.IsTerminal.from CategoryTheory.Limits.terminalIsTerminal
        ((presheafToSheaf K (Type w)).obj (yoneda.obj (i.2.1))))) :=
    epi_sigma_desc_sections_of_epi
      (fun j => f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))) h2
  -- A jointly epimorphic family of representables covers the terminal object.
  have hTop : K.CoversTop (I := Σ (j : I₀) (d : D),
      (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))).obj.obj (op d))
      (fun i => i.2.1) :=
    coversTop_of_epi_sigma_desc_representables
      (fun (i : Σ (j : I₀) (d : D),
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))).obj.obj (op d)) =>
      i.2.1) h3
  exact ⟨Σ (j : I₀) (d : D),
      (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (X j)))).obj.obj (op d),
    fun i => i.2.1, fun i => i.1, fun i => i.2.2, hTop⟩

end HodgeAtoms.Stack
