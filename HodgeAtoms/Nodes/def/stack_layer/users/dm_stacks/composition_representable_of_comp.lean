module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_of_comp

/-! # Composites of representable morphisms, for any composable properties -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `P₁`, `P₂`, `P₃` be properties of morphisms of schemes such that a `P₁` morphism followed
by a `P₂` morphism has `P₃`. If `f` is representable by algebraic spaces with `P₁` projections and
`g` with `P₂` projections, then `f ≫ g` is representable by algebraic spaces with `P₃`
projections: the composite is representable (`compositeRepresentation_of_representable`) and
its projection has `P₃` on some étale presentation (`compositeProjection_of_comp`). -/
@[blueprint "def.stack_layer.users.dm_stacks.composition_representable_of_comp"]
theorem compositionRepresentable_of_comp {A B C : SchPseudofunctor.{u}}
    {P₁ P₂ P₃ : MorphismProperty Scheme.{u}}
    (hP : ∀ {X Y Z : Scheme.{u}} (k : X ⟶ Y) (l : Y ⟶ Z), P₁ k → P₂ l → P₃ (k ≫ l))
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome P₁) f)
    (hg : IsRepresentableWith (HoldsViaSome P₂) g) :
    IsRepresentableWith (HoldsViaSome P₃) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg.2.2 T t
  have hfre : IsRepresentableWith (fun _ _ _ => True) f :=
    ⟨hf.1, hf.2.1, fun _ _ => ⟨(hf.2.2 _ _).choose, trivial⟩⟩
  obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hfre T t R
  exact ⟨Q, compositeProjection_of_comp hP f g hf T t R hR Q⟩

end HodgeAtoms.Stack
