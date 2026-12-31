module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.finite_locally_free_projective_bundle_flat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For any scheme `S`, Deligne–Mumford stack `Y` over `S`, natural number `r`, and finite locally
free `𝒪_Y`-module `F` of constant rank `r`, the projective bundle projection `p : P_Y(F) → Y` is
flat. -/
@[blueprint "stack_projective_bundle_is_flat"]
theorem stackProjectiveBundle_isFlat
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    IsFlatMorphismDMStacks (stackProjectiveBundleProj Y hY F hF).left := by
  intro T t U p hpEt _hpSurj
  let M := (projectiveBundleTestModule hY F hF t).dual
  let D : SheafOfModules T.ringCatSheaf := M.obj
  have : D.IsLocallyFree := M.property.1
  have : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  obtain ⟨R, e, hR⟩ := stackProjectiveBundle_chart Y hY F hF t
  have hπFlat : Flat M.obj.projectiveBundleπ :=
    finiteLocallyFree_projectiveBundle_isFlat M
  obtain ⟨q, hqEt, hfac⟩ :=
    etale_factor_of_spaceRep_scheme R e M.obj.projectiveBundleπ hR p hpEt
  have hqFlat : Flat q := by
    have : Etale q := hqEt
    exact inferInstance
  rw [hfac]
  exact MorphismProperty.comp_mem (W := @Flat.{u}) q M.obj.projectiveBundleπ hqFlat hπFlat

end HodgeAtoms.Stack
