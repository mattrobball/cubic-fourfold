module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The smooth clutching chart covers the matching family. The lift uses the
node itself, so no surviving output marking or étaleness of the family is needed. -/
theorem bigJFixed_clutching_lift
    {U M B C D P X W Q : StackInGroupoids.{0}}
    {π : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor} {κ : U.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {t : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {r : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {a : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {b₀ : M.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {j : X.toSchPseudofunctor ⟶ W.toSchPseudofunctor} {h : X.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {h₀ : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {γ : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {w : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor} {p : P.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (cart : IsTwoCartesian w p h₀ γ) (hκ : IsTwoCartesian π κ t r)
    (sq : IsTwoCartesian h j r h₀) (ha : IsTwoCartesian a π j b₀)
    (tot : a ≫ h ≅ κ)
    (u : D.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (hu : u ≫ r ≅ γ)
    (g : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (c : g ≫ t ≅ q ≫ γ) :
    ∃ z : Q.toSchPseudofunctor ⟶ P.toSchPseudofunctor, Nonempty (z ≫ w ≅ g ≫ b₀) ∧
      Nonempty (z ≫ p ≅ q) := by
  have d : g ≫ t ≅ (q ≫ u) ≫ r :=
    c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q hu.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q u r).symm
  obtain ⟨v, ⟨vg⟩, _⟩ := isTwoCartesian_lift_over_stack (V := Q) hκ g (q ≫ u) d
  obtain ⟨aa⟩ := nonempty_iso_of_isTwoCartesian ha
  obtain ⟨b⟩ := nonempty_iso_of_isTwoCartesian sq
  obtain ⟨e⟩ := nonempty_iso_of_isTwoCartesian hκ
  have f : π ≫ (b₀ ≫ h₀) ≅ π ≫ t :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) π b₀ h₀).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) aa.symm h₀ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) a j h₀ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a b.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) a h r).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) tot r ≪≫ e.symm
  refine isTwoCartesian_lift_over_stack (V := Q) cart (g ≫ b₀) q ?_
  exact Bicategory.associator (B := SchPseudofunctor.{0}) g b₀ h₀ ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) vg.symm (b₀ ≫ h₀) ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) v π (b₀ ≫ h₀) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v f ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) v π t).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) vg t ≪≫ c

end HodgeAtoms.Stack
