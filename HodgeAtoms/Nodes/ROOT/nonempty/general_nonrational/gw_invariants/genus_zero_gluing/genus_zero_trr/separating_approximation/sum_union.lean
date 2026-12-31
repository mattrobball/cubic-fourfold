module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.union_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.union_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.union_represent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.union_model
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The complement of the intersection of two closed substacks with scheme complements is a scheme. -/
theorem schemeOpenSum_union {W : StackOver S₀} (Z Z₁ Z₂ : ClosedSubstack W.X)
    (hz : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z.objects.prop ⟨op T⟩ x ↔ Z₁.objects.prop ⟨op T⟩ x ∧
        Z₂.objects.prop ⟨op T⟩ x)
    (h₁ : ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z₁.openComplement W).1),
      e.left.IsFiberwiseEquiv)
    (h₂ : ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z₂.openComplement W).1),
      e.left.IsFiberwiseEquiv) :
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement W).1),
      e.left.IsFiberwiseEquiv := by
  let X := (Z.openComplement W).1
  obtain ⟨U, a, hu, ht, ho⟩ := schemeOpenUnion_charts Z Z₁ Z₂ hz h₁ h₂
  obtain ⟨ht', hs⟩ := schemeOpenUnion_small X U a ht ho
  obtain ⟨P, c, hP, surj, heq, hmap, finish⟩ := schemeOpenUnion_model X ht' hs
  apply finish
  apply schemeOpenUnion_represent P hP U (fun i => c (U i) (a i))
  · intro i T g h hh
    rw [← hmap, ← hmap] at hh
    exact hu i T g h ((heq _ _ _).mp hh).some
  · intro T y
    obtain ⟨x, rfl⟩ := surj T y
    obtain ⟨O, hO, h⟩ := ho T x
    refine ⟨O, hO, fun i S s => ?_⟩
    rw [← h i S s]
    exact exists_congr fun g => by rw [← hmap, ← hmap, heq]

end HodgeAtoms.Stack
