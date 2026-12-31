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
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

/-- **The common open part of a family of curves and of a piece of it.** Over a stack `Q` let the
family `K₂` be glued from the closed pieces `K₁` and `K₀` along a section of each, and let `P₁` and `P₂` be
the stacks of sections of `K₁` and of `K₂`. Then there is a stack that is open in
`P₁` and in `P₂`, over `Q`, and that contains all pairs of sections that match and avoid the
glued section. -/
theorem exists_open_of_glued {Q P₁ P₂ : StackInGroupoids.{u}}
    (π₁ : P₁.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (π₂ : P₂.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (K₁ K₂ K₀ : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u})
    (b₁ : ∀ z, K₁.obj z ⟶ z.base) (b₂ : ∀ z, K₂.obj z ⟶ z.base) (b₀ : ∀ z, K₀.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (h₀ : ∀ {z w} (f : z ⟶ w), IsPullback (K₀.map f) (b₀ z) (b₀ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (L : K₁ ⟶ K₂) (R : K₀ ⟶ K₂) (hL : ∀ z, L.app z ≫ b₂ z = b₁ z) (hR : ∀ z, R.app z ≫ b₂ z = b₀ z)
    (m : ∀ z, (sectionPresheaf K₁ b₁ h₁).obj (op z)) (m₀ : ∀ z, z.base ⟶ K₀.obj z)
    (nm : ∀ {z w} (f : z ⟶ w), (m z).1 ≫ K₁.map f = f.base ≫ (m w).1)
    (cm : ∀ z, IsClosedImmersion (m z).1) (cm₀ : ∀ z, IsClosedImmersion (m₀ z))
    (cL : ∀ z, IsClosedImmersion (L.app z)) (cR : ∀ z, IsClosedImmersion (R.app z))
    (po : ∀ z, IsPushout (m z).1 (m₀ z) (L.app z) (R.app z))
    (t₁ : Q.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (t₂ : Q.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor) (c : t₁ ≫ π₁ ≅ t₂ ≫ π₂)
    (ht : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      (A₁.point at(T,(t₁.app ⟨op T⟩).toFunctor.obj q)).1 ≫ L.app _ ≫
        K₂.map ((CoGrothendieck.ι Q.toSchPseudofunctor T).map
          ((c.hom.as.app ⟨op T⟩).toNatTrans.app q)) = (A₂.point at(T,(t₂.app ⟨op T⟩).toFunctor.obj q)).1)
    (hO : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩) (t : T),
      (A₁.point at(T,(t₁.app ⟨op T⟩).toFunctor.obj q)).1 t ∉ Set.range (m _).1) :
    ∃ (A : StackInGroupoids.{u}) (u₁ : A.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion P₁.toSchPseudofunctor A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion P₂.toSchPseudofunctor A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ π₁ ≅ u₂ ≫ π₂) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧ Nonempty (s ≫ u₂ ≅ t₂) := by
  let U (z : CoGrothendieck Q.toSchPseudofunctor) : (K₁.obj z).Opens :=
    ⟨(Set.range (m z).1)ᶜ, (Scheme.Hom.isClosedEmbedding (m z).1).isClosed_range.isOpen_compl⟩
  let U' (z : CoGrothendieck Q.toSchPseudofunctor) : (K₂.obj z).Opens :=
    ⟨(Set.range (R.app z))ᶜ, (Scheme.Hom.isClosedEmbedding (R.app z)).isClosed_range.isOpen_compl⟩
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
  have ptw {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W} {g' : W ⟶ Z}
      (e : f ≫ g = f' ≫ g') (t : X) : g (f t) = g' (f' t) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  exact exists_matching_open π₁ π₂ Λ A₁.point A₂.point A₁.natural A₂.natural A₁.lift A₂.lift
    A₁.exists_point A₂.exists_point
    (by
      intro z s s' e
      have := cL z.unop
      exact Subtype.ext ((cancel_mono (L.app z.unop)).1 (congrArg Subtype.val e)))
    (sectionPresheaf_separated K₂ b₂ h₂) (fun z σ => σ.1 ⁻¹ᵁ U z) (fun z σ => σ.1 ⁻¹ᵁ U' z)
    (by
      intro z w f σ
      ext t
      refine not_congr ((mem_range_iff_of_isPullback (h₁ f)
        (IsPullback.of_vert_isIso (fst := f.base) (snd := 𝟙 z.base) (f := 𝟙 w.base) ⟨by simp⟩)
        (m z).2 (m w).2 (nm f) _).trans ?_)
      rw [ptw (sectionPresheaf_map_comp K₁ b₁ h₁ f σ) t])
    (by
      intro z w f σ
      ext t
      refine not_congr ((mem_range_iff_of_isPullback (h₂ f) (h₀ f) (hR z) (hR w)
        (R.naturality f).symm _).trans ?_)
      rw [ptw (sectionPresheaf_map_comp K₂ b₂ h₂ f σ) t])
    (by
      intro z σ
      ext t
      have := cm z
      have := cm₀ z
      exact not_congr (range_of_isPushout (po z) (σ.1 t)))
    (by
      intro z σ hσ
      have := cm z
      have := cm₀ z
      have := cL z
      have := cR z
      obtain ⟨τ, hτ⟩ := exists_lift_of_isPushout (po z) σ.1
        (fun t => show t ∈ σ.1 ⁻¹ᵁ U' z from hσ ▸ trivial)
      exact ⟨⟨τ, by rw [← hL, ← Category.assoc, hτ, σ.2]⟩, Subtype.ext hτ⟩) t₁ t₂ c
    (by
      intro T q
      refine sectionPresheaf_map_eq K₂ b₂ h₂ _ _ _ ((Category.assoc _ _ _).trans ((ht T q).trans ?_))
      exact (Category.id_comp _).symm)
    (by
      intro T q
      exact top_le_iff.mp fun t _ => hO T q t)

end HodgeAtoms.Stack
