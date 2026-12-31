module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

/-- Opens of test schemes invariant under isomorphism and commuting with
pullback define an open substack. Its objects are precisely the tests on
which the specified open is the whole scheme. -/
theorem exists_open_substack_of_natural_opens (B : StackInGroupoids.{u})
    (O : ∀ T : Scheme.{u}, B.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (iso : ∀ (T : Scheme.{u}) (x y : B.toSchPseudofunctor.obj ⟨op T⟩),
      (x ≅ y) → O T x = O T y)
    (pull : ∀ (T V : Scheme.{u}) (g : V ⟶ T) (x : B.toSchPseudofunctor.obj ⟨op T⟩),
      O V ((B.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x) :
    ∃ (A : StackInGroupoids.{u}) (j : StackInGroupoids.Hom A B),
      representableOpenImmersion B.toSchPseudofunctor A.toSchPseudofunctor j ∧
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Full) ∧
      (∀ T : Scheme.{u}, (j.app ⟨op T⟩).toFunctor.Faithful) ∧
      ∀ (T : Scheme.{u}) (x : B.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ y : A.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((j.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔ O T x = ⊤ := by
  let P : B.toSchPseudofunctor.ObjectProperty := ⟨fun a x => O a.as.unop x = ⊤⟩
  have : P.IsClosedUnderIsomorphisms := by
    constructor
    rintro ⟨⟨T⟩⟩
    constructor
    intro x y e hx
    exact (iso T x y e).symm.trans hx
  have : P.IsClosedUnderMapObj := by
    constructor
    rintro ⟨⟨T⟩⟩ ⟨⟨V⟩⟩ x hx ⟨⟨g⟩⟩
    change O T x = ⊤ at hx
    exact (pull T V g x).trans (by rw [hx]; rfl)
  have st : P.fullsubcategory.IsStack Scheme.fppfTopology := by
    apply (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S => B.isGroupoid S.unop) P).mpr
    intro T x R hR h
    change O T x = ⊤
    refine top_le_iff.mp ?_
    intro t _
    obtain ⟨V,g,hg,y,rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR t
    have hy : g ⁻¹ᵁ O T x = ⊤ := (pull T V g x).symm.trans (h g hg)
    exact hy.ge (show y ∈ (⊤ : V.Opens) from trivial)
  let A : StackInGroupoids.{u} := ⟨P.fullsubcategory, fun T =>
    show IsGroupoid (P.prop ⟨op T⟩).FullSubcategory from inferInstance, st⟩
  let j : StackInGroupoids.Hom A B := P.ι
  have full (T : Scheme.{u}) : (j.app ⟨op T⟩).toFunctor.Full :=
    (P.prop ⟨op T⟩).fullyFaithfulι.full
  have faithful (T : Scheme.{u}) : (j.app ⟨op T⟩).toFunctor.Faithful :=
    (P.prop ⟨op T⟩).fullyFaithfulι.faithful
  have image (T : Scheme.{u}) (x : B.toSchPseudofunctor.obj ⟨op T⟩) :
      (∃ y : A.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty ((j.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔ O T x = ⊤ := by
    constructor
    · rintro ⟨y,⟨e⟩⟩
      exact (iso T y.obj x e).symm.trans y.property
    · intro h
      exact ⟨⟨x,h⟩,⟨Iso.refl x⟩⟩
  refine ⟨A,j,representableOpenImmersion_of_open_essential_image j full faithful ?_,
    full,faithful,image⟩
  intro T x
  refine ⟨O T x, fun V g => ?_⟩
  rw [image, pull, ← top_le_iff]
  constructor
  · rintro h _ ⟨v,rfl⟩
    exact h (show v ∈ (⊤ : V.Opens) from trivial)
  · exact fun h v _ => h ⟨v,rfl⟩

end HodgeAtoms.Stack
