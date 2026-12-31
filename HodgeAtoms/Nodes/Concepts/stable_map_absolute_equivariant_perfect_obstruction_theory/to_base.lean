module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_scheme_action
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

/-- The structure morphism is equivariant for the trivial action on the base scheme. -/
theorem equivariantDmToBase {S : Scheme.{u}} {G : Over S} [GrpObj G]
    (X : StackOver S) (act : DmStackGroupAction (G := G) X.X X.toBase) :
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    ∃ (actS : DmStackGroupAction (G := G) base.X base.toBase),
      actS.smul = groupSchemeActionProjectionPseudofunctor G base ∧
      Nonempty (EquivariantDmStackMorphism X.X base.X X.toBase base.toBase X.toBase act actS) := by
  intro base
  let actS := trivialSchemeStackGroupAction (S := S) (G := G)
  have hw : X.toBase.vcomp base.toBase = X.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) X.toBase)
  let f : StackOver.Hom X base := Over.homMk X.toBase hw
  let p := groupSchemeActionProductMap G f
  obtain ⟨h₁, h₂⟩ := groupSchemeActionProductMap_projections G f
  refine ⟨actS, trivialSchemeStackGroupAction_smul_eq_proj, ⟨⟨hw, p.left, h₁, h₂, ?_⟩⟩⟩
  have ha : actS.smul = (groupSchemeActionProduct G base).toBase := by
    exact (hom_schemeStack_eq_of_iso
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) actS.smul)).symm.trans actS.smul_over
  rw [act.smul_over, ha]
  exact p.w.symm

end HodgeAtoms
