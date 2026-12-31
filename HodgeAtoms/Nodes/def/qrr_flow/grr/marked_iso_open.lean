module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

/-- An isomorphism of families of schemes over a stack carrying one section to another gives a common open neighbourhood of the sections in the two stacks of points. -/
theorem qrrIsoMarkedOpen {Q P₁ P₂ : StackInGroupoids.{u}}
    (π₁ : P₁.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (π₂ : P₂.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (K₁ K₂ : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u})
    (b₁ : ∀ z, K₁.obj z ⟶ z.base) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (L : K₁ ⟶ K₂) (hL : ∀ z, L.app z ≫ b₂ z = b₁ z) (hiso : ∀ z, IsIso (L.app z))
    (t₁ : Q.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (t₂ : Q.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor) (c : t₁ ≫ π₁ ≅ t₂ ≫ π₂)
    (ht : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      (A₁.point at(T,(t₁.app ⟨op T⟩).toFunctor.obj q)).1 ≫ L.app _ ≫
        K₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
          ((c.hom.as.app ⟨op T⟩).toNatTrans.app q)) = (A₂.point at(T,(t₂.app ⟨op T⟩).toFunctor.obj q)).1) :
    ∃ (A : StackInGroupoids.{u}) (u₁ : A.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion P₁.toSchPseudofunctor A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion P₂.toSchPseudofunctor A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ π₁ ≅ u₂ ≫ π₂) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧ Nonempty (s ≫ u₂ ≅ t₂) := by
  let Λ : sectionPresheaf K₁ b₁ h₁ ⟶ sectionPresheaf K₂ b₂ h₂ :=
    { app z := ↾fun s => ⟨s.1 ≫ L.app z.unop, by rw [Category.assoc, hL, s.2]⟩
      naturality := by
        intro z w f
        ext s
        refine congrArg Subtype.val (sectionPresheaf_map_eq K₂ b₂ h₂ f.unop
          ⟨s.1 ≫ L.app z.unop, by rw [Category.assoc, hL, s.2]⟩
          ⟨((sectionPresheaf K₁ b₁ h₁).map f s).1 ≫ L.app w.unop, by
            rw [Category.assoc, hL, ((sectionPresheaf K₁ b₁ h₁).map f s).2]⟩ ?_).symm
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (L.naturality f.unop).symm).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.app z.unop)
          (sectionPresheaf_map_comp K₁ b₁ h₁ f.unop s)).trans (Category.assoc _ _ _)) }
  exact exists_matching_open π₁ π₂ Λ A₁.point A₂.point A₁.natural A₂.natural A₁.lift A₂.lift
    A₁.exists_point A₂.exists_point
    (by
      intro z s s' e
      have := hiso z.unop
      exact Subtype.ext ((cancel_mono (L.app z.unop)).1 (congrArg Subtype.val e)))
    (sectionPresheaf_separated K₂ b₂ h₂) (fun _ _ => ⊤) (fun _ _ => ⊤)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by
      intro z σ _
      have := hiso z
      refine ⟨⟨σ.1 ≫ inv (L.app z), ?_⟩, ?_⟩
      · rw [← hL, Category.assoc, IsIso.inv_hom_id_assoc, σ.2]
      · apply Subtype.ext
        change (σ.1 ≫ inv (L.app z)) ≫ L.app z = σ.1
        simp) t₁ t₂ c
    (by
      intro T q
      refine sectionPresheaf_map_eq K₂ b₂ h₂ _ _ _ ((Category.assoc _ _ _).trans ((ht T q).trans ?_))
      exact (Category.id_comp _).symm)
    (by intros; rfl)

end HodgeAtoms
