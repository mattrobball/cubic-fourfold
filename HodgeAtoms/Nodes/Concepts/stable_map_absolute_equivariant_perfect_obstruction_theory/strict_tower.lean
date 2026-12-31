module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.to_base
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a strictly invariant map to a trivial action choose the equivariant
structure map of the source by composition through the target. -/
theorem strictInvariantTower {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X B : StackOver S} (p : StackInGroupoids.Hom X.X B.X)
    (a : DmStackGroupAction (G := G) X.X X.toBase)
    (b : DmStackGroupAction (G := G) B.X B.toBase)
    (hb : b.smul = groupSchemeActionProjectionPseudofunctor G B)
    (hp : p.vcomp B.toBase = X.toBase)
    (hi : a.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor G X).vcomp p) :
    let Z : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    ∃ (s : DmStackGroupAction (G := G) Z.X Z.toBase)
      (_hs : s.smul = groupSchemeActionProjectionPseudofunctor G Z)
      (m : EquivariantDmStackMorphism X.X Z.X X.toBase Z.toBase X.toBase a s)
      (r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b)
      (k : EquivariantDmStackMorphism B.X Z.X B.toBase Z.toBase B.toBase b s),
      m.onProduct = r.onProduct.vcomp k.onProduct := by
  intro Z
  obtain ⟨s, hs, ⟨k⟩⟩ := equivariantDmToBase B b
  let f : StackOver.Hom X B := Over.homMk p hp
  obtain ⟨h₁, h₂⟩ := groupSchemeActionProductMap_projections G f
  let r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b :=
    ⟨hp, (groupSchemeActionProductMap G f).left, h₁, h₂, by rw [hb, hi]; exact h₂.symm⟩
  have hw : X.toBase.vcomp Z.toBase = X.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) X.toBase)
  refine ⟨s, hs, ⟨hw, r.onProduct.vcomp k.onProduct, ?_, ?_, ?_⟩, r, k, rfl⟩
  · rw [strongTrans_vcomp_assoc, k.onProduct_fst, r.onProduct_fst]
  · rw [strongTrans_vcomp_assoc, k.onProduct_snd, ← strongTrans_vcomp_assoc,
      r.onProduct_snd, strongTrans_vcomp_assoc, hp]
  · rw [strongTrans_vcomp_assoc, ← k.smul_hom, ← strongTrans_vcomp_assoc,
      ← r.smul_hom, strongTrans_vcomp_assoc, hp]

end HodgeAtoms
