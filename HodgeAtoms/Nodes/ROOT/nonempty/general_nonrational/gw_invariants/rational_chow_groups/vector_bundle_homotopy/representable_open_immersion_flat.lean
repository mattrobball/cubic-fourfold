module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion of stacks is flat in the native sense tested on scheme atlases. -/
@[blueprint "representable_open_immersion_flat"]
theorem representableOpenImmersion_flat {X Y : SchPseudofunctor.{u}}
    (f : Y.StrongTrans X)
    (h : representableOpenImmersion X Y f) : IsFlatMorphismDMStacks f := by
  intro T t U p hpEt _hpSurj
  obtain ⟨R, V, e, hjOpen⟩ := h.2.2 T t
  let j : V ⟶ T := yoneda.preimage (e.inv ≫ R.toBase)
  have hjFlat : Flat j := by
    have : IsOpenImmersion j := hjOpen
    exact inferInstance
  have hR : R.toBase = e.hom ≫ yoneda.map j := by
    simp [j]
  obtain ⟨q, hqEt, hfac⟩ := etale_factor_of_spaceRep_scheme R e j hR p hpEt
  have hqFlat : Flat q := by
    have : Etale q := hqEt
    exact inferInstance
  rw [hfac]
  exact MorphismProperty.comp_mem (W := @Flat.{u}) q j hqFlat hjFlat

end HodgeAtoms.Stack
