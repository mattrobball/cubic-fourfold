module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The normalization morphism `ν : S ⟶ W` of a normalization datum is proper: it is
representable by finite scheme morphisms, hence proper as a morphism of Deligne–Mumford stacks. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_morphism_proper"]
theorem normalization_morphism_proper {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (ν : normalizationDatum X W) :
    IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      (closedSubstack_inherits_stack_properties X W) ν.nu := by
  have hX : IsDeligneMumford ν.source.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
  have hY := closedSubstack_inherits_stack_properties X W
  have hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      ν.nu.left :=
    ⟨ν.finite.1, ν.finite.2.1, fun T t =>
      let ⟨R, hR⟩ := ν.finite.2.2 T t
      ⟨R, (finite_presheaf_iff R.toBase).mp hR⟩⟩
  exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hX hY ν.nu hfin,
    isProperMorphismDMStacks_of_representable_finite_lft hX hY ν.nu hfin,
    isProperMorphismDMStacks_of_representable_finite_separated hX hY ν.nu hfin,
    isProperMorphismDMStacks_of_representable_finite_closed hX hY ν.nu hfin⟩

end HodgeAtoms.Stack
