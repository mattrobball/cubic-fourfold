module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.pullback_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_lifts_proper_graph

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Properness cancellation into a 2-fibre product: if the second projection is proper
and the composite of `h` with it is proper, then `h` is proper. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_proper"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_proper
    {B : Scheme.{u}} {A P X Y : StackOver B}
    (hA : IsDeligneMumford A.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack A ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack A)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (p : StackOver.Hom P Y) (f : StackOver.Hom X Y)
    (hQ : IsDeligneMumford (StackOver.twoFibreProduct p f).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p f) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p f))
    (h : StackOver.Hom A (StackOver.twoFibreProduct p f)) (b : StackOver.Hom A X)
    (hb : IsProperMorphismDMStacks hA hX b)
    (hsnd : IsProperMorphismDMStacks hQ hX (StackOver.twoFibreProductSnd p f))
    (e : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (h.left.vcomp (StackOver.twoFibreProductSnd p f).left) b.left)) :
    IsProperMorphismDMStacks hA hQ h := by
  obtain ⟨eiso⟩ := e
  obtain ⟨δs, eAs, eBs, hcohs, hδs⟩ := hsnd.2.2.1
  have hR : IsDeligneMumford (StackOver.twoFibreProduct b (StackOver.twoFibreProductSnd p f)).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct b (StackOver.twoFibreProductSnd p f)) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct b (StackOver.twoFibreProductSnd p f)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (product_separated_dm_stack b (StackOver.twoFibreProductSnd p f) hA.2.2 hX.2.2 hQ.2.2 hA.2.1 hX.2.1 hQ.2.1
        hA.1 hX.1 hQ.1).2
    · exact (product_separated_dm_stack b (StackOver.twoFibreProductSnd p f) hA.2.2 hX.2.2 hQ.2.2 hA.2.1 hX.2.1 hQ.2.1
        hA.1 hX.1 hQ.1).1
    · exact twoFibreProduct_finiteType b (StackOver.twoFibreProductSnd p f) hA.1 hX.1 hQ.1 hA.2.1 hX.2.1 hQ.2.1
        hA.2.2 hX.2.2 hQ.2.2
  have hπ : IsProperMorphismDMStacks hR hQ (StackOver.twoFibreProductSnd b (StackOver.twoFibreProductSnd p f)) :=
    pullback_proper b (StackOver.twoFibreProductSnd p f) hA hX hQ hb
  have hcomp : (h.left ≫ (StackOver.twoFibreProductSnd p f).left) = h.left.vcomp (StackOver.twoFibreProductSnd p f).left := rfl
  have θ1 : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (𝟙 A.X.toSchPseudofunctor ≫ b.left) b.left :=
    Pseudofunctor.StrongTrans.leftUnitor b.left
  let θ : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (𝟙 A.X.toSchPseudofunctor ≫ b.left) (h.left ≫ (StackOver.twoFibreProductSnd p f).left) :=
    θ1 ≪≫ eiso.symm ≪≫ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hcomp).symm
  let Γs := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b.left (StackOver.twoFibreProductSnd p f).left
    (𝟙 A.X.toSchPseudofunctor) h.left θ
  have hΓover_eq : Γs ≫ (StackOver.twoFibreProduct b (StackOver.twoFibreProductSnd p f)).toBase = A.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    congr 1
  let Γover : StackOver.Hom A (StackOver.twoFibreProduct b (StackOver.twoFibreProductSnd p f)) := CategoryTheory.Over.homMk Γs hΓover_eq
  have hΓproperStack : IsProperStack Γover.left :=
    graphIsProperStack_of_diagonal_isProper b.left (StackOver.twoFibreProductSnd p f).left h.left θ δs eAs eBs hcohs hδs
  have hΓ : IsProperMorphismDMStacks hA hR Γover :=
    representableProperDM_morphism hA hR Γover hΓproperStack
  have hcompP := dmStackProperComposition hA hR hQ Γover (StackOver.twoFibreProductSnd b (StackOver.twoFibreProductSnd p f)) hΓ hπ
  have hiso := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} b.left (StackOver.twoFibreProductSnd p f).left
      (𝟙 A.X.toSchPseudofunctor) h.left θ
  exact dmStacks_iso_transfer_proper hA hQ hiso hcompP

end HodgeAtoms.Stack
