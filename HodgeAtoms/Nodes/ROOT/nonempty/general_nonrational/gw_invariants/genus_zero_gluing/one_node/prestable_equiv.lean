module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_resolution

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **The stack of prestable curves and its obstruction theory are unique.** Two models of the stack of
prestable curves with `n` marks are equivalent over the complex numbers, compatibly with the curves of
the stable maps, and the complexes of the two obstruction theories are isomorphic. -/
theorem PrestableTheory.exists_equiv {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T T' : PrestableTheory Y n β) :
    (∃ w : StackOver.Hom T.base T'.base, w.left.IsFiberwiseEquiv ∧
      Nonempty (Cell((stableMapDMRealization Y n β).X, T'.B; T.p.vcomp w.left, T'.p))) ∧
    Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules (stableMapDMRealization Y n β).X))
      inferInstance (DerivedCategory.Q.obj T.theory.pot.resolution)
      (DerivedCategory.Q.obj T'.theory.pot.resolution)) := by
  obtain ⟨w, _, hw, _, hc, _⟩ := exists_prestableTheory_equiv T' T
  exact ⟨⟨w, hw, hc⟩, T.resolution_iso T'⟩

end HodgeAtoms.Stack
