module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion between separated finite-type Deligne–Mumford stacks is proper. -/
@[blueprint "proper_morphism_dm_stacks_of_closed_immersion"]
theorem isProperMorphismDMStacks_of_isClosedImmersion {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : Stack.IsClosedImmersion p.left) :
    IsProperMorphismDMStacks hX hY p := by
  have hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
    refine ⟨X.X.isGroupoid, Y.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hp.2.2 T t
    have hsq := hR.rep.isPullback (𝟙 (yoneda.obj T))
    have : IsIso (hR.rep.fst (𝟙 (yoneda.obj T))) := hsq.isIso_fst_of_isIso
    have hci : AlgebraicGeometry.IsClosedImmersion (hR.rep.snd (𝟙 (yoneda.obj T))) :=
      hR.property _ _ _ hsq
    refine ⟨R, _, asIso (hR.rep.fst (𝟙 (yoneda.obj T))), ?_⟩
    have h : (asIso (hR.rep.fst (𝟙 (yoneda.obj T)))).hom ≫ R.toBase =
        yoneda.map (hR.rep.snd (𝟙 (yoneda.obj T))) :=
      hsq.w.trans (Category.comp_id _)
    rw [h, yoneda.preimage_map]
    infer_instance
  exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hX hY p hfin,
    isProperMorphismDMStacks_of_representable_finite_lft hX hY p hfin,
    isProperMorphismDMStacks_of_representable_finite_separated hX hY p hfin,
    isProperMorphismDMStacks_of_representable_finite_closed hX hY p hfin⟩

end HodgeAtoms.Stack
