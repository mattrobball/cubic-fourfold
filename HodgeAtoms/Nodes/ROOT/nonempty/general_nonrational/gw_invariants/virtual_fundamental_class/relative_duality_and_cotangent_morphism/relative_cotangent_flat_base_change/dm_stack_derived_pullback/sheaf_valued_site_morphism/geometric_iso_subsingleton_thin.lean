module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.Iso

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w

namespace GeometricMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Two geometric morphisms into the sheaf topos of a thin site have at most one
invertible 2-morphism between them. -/
@[blueprint "geometric_iso_subsingleton_thin"]
theorem iso_subsingleton_of_isThin [Quiver.IsThin C] (f g : GeometricMorphism J K) :
    Subsingleton (GeometricMorphism.Iso f g) := by
  have := f.preservesFiniteLimits
  have := g.preservesFiniteLimits
  -- maps into the inverse image of a representable sheaf are unique
  have hsub : ∀ (U : C) (Z : Sheaf K (Type w))
      (a b : Z ⟶ g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), a = b := by
    intro U Z a b
    let G := presheafToSheaf J (Type w) ⋙ g.L
    have hm : Mono (terminal.from (yoneda.obj U)) :=
      ⟨fun s t _ => by
        ext V x
        exact Subsingleton.elim (α := (unop V ⟶ U)) _ _⟩
    have hG : Mono (G.map (terminal.from (yoneda.obj U))) := inferInstance
    have hT : IsTerminal (G.obj (⊤_ _)) := IsTerminal.isTerminalObj G _ terminalIsTerminal
    exact (cancel_mono (G.map (terminal.from (yoneda.obj U)))).1 (hT.hom_ext _ _)
  have halpha : ∀ p q : f.L ⟶ g.L, p = q := by
    intro p q
    ext1
    funext F
    apply (f.adj.homEquiv _ _).injective
    have key : ∀ (U : C) (t : (presheafToSheaf J (Type w)).obj (yoneda.obj U) ⟶ F),
        t ≫ f.adj.homEquiv _ _ (p.app F) = t ≫ f.adj.homEquiv _ _ (q.app F) := by
      intro U t
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
        p.naturality, q.naturality, hsub U _ (p.app _) (q.app _)]
    apply (sheafToPresheaf J (Type w)).map_injective
    ext V x
    have h := congrArg ((sheafificationAdjunction J (Type w)).homEquiv _ _) (key V.unop
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)))
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply] at h
    have h' := congrArg yonedaEquiv h
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
    exact h'
  refine ⟨fun a b => ?_⟩
  obtain ⟨α, β, u, c⟩ := a
  obtain ⟨α', β', u', c'⟩ := b
  obtain rfl : α = α' := Iso.ext (halpha _ _)
  obtain rfl : β = β' := by
    ext1
    ext1
    funext F
    apply (g.adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      ← cancel_epi (α.hom.app (f.R.obj F)), ← α.hom.naturality_assoc, ← α.hom.naturality_assoc]
    exact (NatTrans.congr_app c F).trans (NatTrans.congr_app c' F).symm
  rfl

end GeometricMorphism
