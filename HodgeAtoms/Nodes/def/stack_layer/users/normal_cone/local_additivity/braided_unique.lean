module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- Any two braided monoidal structures on `h(φ)` on `U`-fibres whose tensor comparisons agree on
`μ'([p, 0]_φ, [q, 0]_φ)` for all objects `x, y` and local sections `p, q` are equal. -/
@[blueprint "pushforward_local_additive_braided_unique"]
theorem QuotientObject.pushforward_local_additive_braided_unique
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    [HasWeakSheafify (J.over U) (Type w)]
    [(J.over U).WEqualsLocallyBijective (Type w)]
    [MonoidalCategory (sliceQuotientObjects J A B d U)]
    [BraidedCategory (sliceQuotientObjects J A B d U)]
    [MonoidalCategory (sliceQuotientObjects J A' B' d' U)]
    [BraidedCategory (sliceQuotientObjects J A' B' d' U)]
    (μ' : ∀ (x y : sliceQuotientObjects J A' B' d' U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (F₁ F₂ : (QuotientObject.pushforward φ₀ φ₁ comm).Braided)
    (h : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F₁.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ F₂.toLaxMonoidal x y).toIso.hom.hom.hom.app (op W)
          (μ' _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
            ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q))) :
    F₁ = F₂ := by
  let G := QuotientObject.pushforward (J := J.over U) φ₀ φ₁ comm
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal := by
    funext x y
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext W r
    have hS := (J.over U).intersection_covering (x.torsor.coversTop W.unop) (y.torsor.coversTop W.unop)
    apply ((G.obj (x ⊗ y)).torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X, ⟨p₀⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q₀⟩⟩, ⟨j⟩⟩⟩
    change (G.obj (x ⊗ y)).torsor.sheaf.obj.map k.op
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal x y).toIso.hom.hom.hom.app W r) =
      (G.obj (x ⊗ y)).torsor.sheaf.obj.map k.op
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal x y).toIso.hom.hom.hom.app W r)
    rw [← (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal x y).toIso.hom.hom.hom.naturality_apply,
      ← (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal x y).toIso.hom.hom.hom.naturality_apply]
    let p : x.torsor.sheaf.obj.obj (op Z) := x.torsor.sheaf.obj.map i.op p₀
    let q : y.torsor.sheaf.obj.obj (op Z) := y.torsor.sheaf.obj.map j.op q₀
    let s := μ' (G.obj x) (G.obj y) Z
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) p)
      ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op Z) q)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op Z)) s
      ((G.obj x ⊗ G.obj y).torsor.sheaf.obj.map k.op r)
    rw [← hg, (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal x y).toIso.hom.map_smul,
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal x y).toIso.hom.map_smul, h x y Z p q]
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal =
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal := by
    have hl₁ := @Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ G F₁.toLaxMonoidal (𝟙_ _)
    have hl₂ := @Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ G F₂.toLaxMonoidal (𝟙_ _)
    have hμeq : @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal (𝟙_ _) (𝟙_ _) =
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal (𝟙_ _) (𝟙_ _) := by
      rw [hμ]
    have hwhisk : @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal ▷ G.obj (𝟙_ _) =
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal ▷ G.obj (𝟙_ _) := by
      have hc : (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal ▷ G.obj (𝟙_ _)) ≫
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal (𝟙_ _) (𝟙_ _) ≫
            G.map (λ_ (𝟙_ _)).hom) =
          (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal ▷ G.obj (𝟙_ _)) ≫
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal (𝟙_ _) (𝟙_ _) ≫
            G.map (λ_ (𝟙_ _)).hom) := by
        rw [← Category.assoc, ← Category.assoc]
        calc
          _ = (λ_ (G.obj (𝟙_ _))).hom := hl₁.symm
          _ = _ := by rw [hμeq]; exact hl₂
      have : IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal (𝟙_ _) (𝟙_ _)) :=
        ⟨⟨@Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₁.toOplaxMonoidal (𝟙_ _) (𝟙_ _),
          F₁.μ_δ (𝟙_ _) (𝟙_ _), F₁.δ_μ (𝟙_ _) (𝟙_ _)⟩⟩
      exact (cancel_mono _).1 hc
    have hwhiskUnit : @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal ▷ (𝟙_ _) =
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal ▷ (𝟙_ _) := by
      have : IsIso (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal) :=
        ⟨⟨@Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₁.toOplaxMonoidal, F₁.ε_η, F₁.η_ε⟩⟩
      have hc : (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal ▷ (𝟙_ _)) ≫
          (G.obj (𝟙_ _) ◁ @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal) =
          (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal ▷ (𝟙_ _)) ≫
          (G.obj (𝟙_ _) ◁ @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal) := by
        rw [← whisker_exchange, ← whisker_exchange, hwhisk]
      exact (cancel_mono _).1 hc
    have hρ : (ρ_ (𝟙_ _)).hom ≫ @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal =
        (ρ_ (𝟙_ _)).hom ≫ @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal := by
      rw [← rightUnitor_naturality, ← rightUnitor_naturality, hwhiskUnit]
    exact (cancel_epi (ρ_ (𝟙_ _)).hom).1 hρ
  have hη : @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₁.toOplaxMonoidal =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₂.toOplaxMonoidal := by
    calc
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₁.toOplaxMonoidal =
          @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₁.toOplaxMonoidal ≫
            (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₂.toLaxMonoidal ≫
              @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₂.toOplaxMonoidal) := by
        rw [F₂.ε_η, Category.comp_id]
      _ = (@Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₁.toOplaxMonoidal ≫
            @Functor.LaxMonoidal.ε _ _ _ _ _ _ G F₁.toLaxMonoidal) ≫
            @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₂.toOplaxMonoidal := by
        rw [← hε, Category.assoc]
      _ = @Functor.OplaxMonoidal.η _ _ _ _ _ _ G F₂.toOplaxMonoidal := by
        rw [F₁.η_ε, Category.id_comp]
  have hδ : @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₁.toOplaxMonoidal =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₂.toOplaxMonoidal := by
    funext x y
    have hμxy : @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal x y =
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal x y := by
      rw [hμ]
    calc
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₁.toOplaxMonoidal x y =
          @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₁.toOplaxMonoidal x y ≫
            (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₂.toLaxMonoidal x y ≫
              @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₂.toOplaxMonoidal x y) := by
        rw [F₂.μ_δ, Category.comp_id]
      _ = (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₁.toOplaxMonoidal x y ≫
            @Functor.LaxMonoidal.μ _ _ _ _ _ _ G F₁.toLaxMonoidal x y) ≫
            @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₂.toOplaxMonoidal x y := by
        rw [← hμxy, Category.assoc]
      _ = @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G F₂.toOplaxMonoidal x y := by
        rw [F₁.δ_μ, Category.id_comp]
  exact Functor.Braided.ext hε hμ hη hδ

end HodgeAtoms.Stack
