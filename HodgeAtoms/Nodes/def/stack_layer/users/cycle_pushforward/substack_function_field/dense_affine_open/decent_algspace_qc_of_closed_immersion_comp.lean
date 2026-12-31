module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Quasi-compactness descends from a composite with a monomorphism of presheaves of sets
on schemes. -/
@[blueprint "decent_algspace_qc_of_closed_immersion_comp"]
theorem decentAlgSpace_qcOfClosedImmersionComp
    {X Y W : Scheme.{u}ᵒᵖ ⥤ Type u} (i : Y ⟶ W) [Mono i]
    (α : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y)
    {γ : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} W}
    (hγ : homOfStrongTrans γ = homOfStrongTrans α ≫ i)
    (hqc : dmFiniteTypeProperStacks.IsQuasiCompactStackHom γ) :
    dmFiniteTypeProperStacks.IsQuasiCompactStackHom α := by
  let g : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} W :=
    CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} i
  have hG : IsGroupoidValued (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y) :=
    fun _ => inferInstance
  have hg : ∀ T : Scheme.{u}, (g.app (.mk (op T))).toFunctor.Full ∧
      (g.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    have hinj : Function.Injective (i.app (op T)) :=
      (CategoryTheory.mono_iff_injective (i.app (op T))).mp
        ((CategoryTheory.NatTrans.mono_iff_mono_app i).mp inferInstance (op T))
    constructor
    · refine ⟨?_⟩
      intro a a' β
      obtain ⟨⟨x⟩⟩ := a
      obtain ⟨⟨y⟩⟩ := a'
      have hxy : x = y := hinj (hom_eq W β)
      exact ⟨homOfEq Y hxy, Subsingleton.elim _ _⟩
    · refine ⟨?_⟩
      intro a b f g _g
      exact Subsingleton.elim _ _
  have hgI : homOfStrongTrans g = i := rfl
  have hhm : homOfStrongTrans (α ≫ g) = homOfStrongTrans γ := by
    rw [(homOfStrongTrans_functorial).2.1 α g, hgI, hγ]
  have e : γ ≅ α ≫ g :=
    ((mapNatTransHomOfStrongTransIso (α ≫ g)).symm.trans
      (hhm ▸ mapNatTransHomOfStrongTransIso γ)).symm
  have hcomp : IsRepresentableWith IsQuasiCompactHom (α ≫ g) :=
    isRepresentableWith_of_iso e hqc
  exact isRepresentableWith_of_comp_fullyFaithful α g hG hg hcomp

end HodgeAtoms.Stack
