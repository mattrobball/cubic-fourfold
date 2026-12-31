module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Types.Basic

public section
open CategoryTheory Limits Opposite
namespace HodgeAtoms
universe v u v₁ u₁ v₂ u₂ w

private theorem presheaf_comp {Q : Type u} [Category.{v} Q] (G : Qᵒᵖ ⥤ Type w) {a b c : Qᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (x : G.obj a) : G.map (f ≫ g) x = G.map g (G.map f x) := by simp

private theorem presheaf_id {Q : Type u} [Category.{v} Q] (G : Qᵒᵖ ⥤ Type w) {a : Qᵒᵖ}
    (x : G.obj a) : G.map (𝟙 a) x = x := by simp

variable {Q : Type u} [Category.{v} Q] {A₁ : Type u₁} [Category.{v₁} A₁] {A₂ : Type u₂}
  [Category.{v₂} A₂] {p₁ : A₁ ⥤ Q} {p₂ : A₂ ⥤ Q} {G₁ G₂ : Qᵒᵖ ⥤ Type w}
  {L : G₁ ⟶ G₂} (hL : ∀ q, Function.Injective (L.app q))
  (a₁ : ∀ x, G₁.obj (op (p₁.obj x))) (a₂ : ∀ x, G₂.obj (op (p₂.obj x)))
  (n₂ : ∀ {x x'} (f : x ⟶ x'), G₂.map (p₂.map f).op (a₂ x') = a₂ x)

/-- Two categories of points of presheaves `G₁ ⊆ G₂`: among pairs with matching points, arrows are
those of the first member. -/
theorem fibrePoints_fst_bijective
    (l₂ : ∀ {x x'} (θ : p₂.obj x ⟶ p₂.obj x'), G₂.map θ.op (a₂ x') = a₂ x →
      ∃! e : x ⟶ x', p₂.map e = θ)
    (n₁ : ∀ {x x'} (f : x ⟶ x'), G₁.map (p₁.map f).op (a₁ x') = a₁ x)
    (b b' : CategoricalPullback p₁ p₂)
    (h : G₂.map b.iso.hom.op (a₂ b.snd) = L.app _ (a₁ b.fst))
    (h' : G₂.map b'.iso.hom.op (a₂ b'.snd) = L.app _ (a₁ b'.fst)) :
    Function.Bijective (fun φ : b ⟶ b' => φ.fst) := by
  have key (f : b.fst ⟶ b'.fst) :
      G₂.map (b.iso.inv ≫ p₁.map f ≫ b'.iso.hom).op (a₂ b'.snd) = a₂ b.snd := by
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
    refine (congrArg (fun t => G₂.map b.iso.inv.op (G₂.map (p₁.map f).op t)) h').trans ?_
    refine (congrArg (G₂.map b.iso.inv.op)
      ((NatTrans.naturality_apply L (p₁.map f).op (a₁ b'.fst)).symm.trans
        (congrArg (fun t => L.app _ t) (n₁ f)))).trans ?_
    refine (congrArg (G₂.map b.iso.inv.op) h.symm).trans ?_
    refine (presheaf_comp G₂ b.iso.hom.op b.iso.inv.op (a₂ b.snd)).symm.trans ?_
    rw [← op_comp, b.iso.inv_hom_id]
    exact presheaf_id G₂ _
  refine ⟨fun φ ψ e => CategoricalPullback.hom_ext e ?_, fun f => ?_⟩
  · have e' : φ.fst = ψ.fst := e
    refine (l₂ _ (key φ.fst)).unique ?_ ?_
    · rw [φ.w, Iso.inv_hom_id_assoc]
    · rw [e', ψ.w, Iso.inv_hom_id_assoc]
  · obtain ⟨e, he, -⟩ := l₂ _ (key f)
    exact ⟨{ fst := f, snd := e, w := by rw [he, Iso.hom_inv_id_assoc] }, rfl⟩

include hL n₂ in
/-- Two categories of points of presheaves `G₁ ⊆ G₂`: among pairs with matching points, arrows are
those of the second member. -/
theorem fibrePoints_snd_bijective
    (l₁ : ∀ {x x'} (θ : p₁.obj x ⟶ p₁.obj x'), G₁.map θ.op (a₁ x') = a₁ x →
      ∃! e : x ⟶ x', p₁.map e = θ)
    (b b' : CategoricalPullback p₁ p₂)
    (h : G₂.map b.iso.hom.op (a₂ b.snd) = L.app _ (a₁ b.fst))
    (h' : G₂.map b'.iso.hom.op (a₂ b'.snd) = L.app _ (a₁ b'.fst)) :
    Function.Bijective (fun φ : b ⟶ b' => φ.snd) := by
  have key (f : b.snd ⟶ b'.snd) :
      G₁.map (b.iso.hom ≫ p₂.map f ≫ b'.iso.inv).op (a₁ b'.fst) = a₁ b.fst := by
    apply hL
    refine (NatTrans.naturality_apply L _ _).trans ?_
    refine (congrArg (G₂.map _) h'.symm).trans ?_
    refine (presheaf_comp G₂ b'.iso.hom.op _ (a₂ b'.snd)).symm.trans ?_
    rw [← op_comp, Category.assoc, Category.assoc, b'.iso.inv_hom_id, Category.comp_id, op_comp,
      Functor.map_comp]
    exact (congrArg (G₂.map b.iso.hom.op) (n₂ f)).trans h
  refine ⟨fun φ ψ e => CategoricalPullback.hom_ext ?_ e, fun f => ?_⟩
  · have e' : φ.snd = ψ.snd := e
    refine (l₁ _ (key φ.snd)).unique ?_ ?_
    · rw [← φ.w_assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [e', ← ψ.w_assoc, Iso.hom_inv_id, Category.comp_id]
  · obtain ⟨e, he, -⟩ := l₁ _ (key f)
    exact ⟨{ fst := e, snd := f, w := by simp [he] }, rfl⟩

/-- Every point of the smaller presheaf has a matching pair. -/
theorem fibrePoints_fst_exists
    (s₂ : ∀ q (σ : G₂.obj (op q)), ∃ (x : A₂) (θ : q ≅ p₂.obj x), G₂.map θ.hom.op (a₂ x) = σ)
    (x : A₁) : ∃ b : CategoricalPullback p₁ p₂, b.fst = x ∧
      G₂.map b.iso.hom.op (a₂ b.snd) = L.app _ (a₁ b.fst) := by
  obtain ⟨y, θ, h⟩ := s₂ (p₁.obj x) (L.app _ (a₁ x))
  exact ⟨⟨x, y, θ⟩, rfl, h⟩

/-- Every point of the larger presheaf that comes from the smaller one has a matching pair. -/
theorem fibrePoints_snd_exists
    (s₁ : ∀ q (σ : G₁.obj (op q)), ∃ (x : A₁) (θ : q ≅ p₁.obj x), G₁.map θ.hom.op (a₁ x) = σ)
    (y : A₂) (τ : G₁.obj (op (p₂.obj y))) (hτ : L.app _ τ = a₂ y) :
    ∃ b : CategoricalPullback p₁ p₂, b.snd = y ∧
      G₂.map b.iso.hom.op (a₂ b.snd) = L.app _ (a₁ b.fst) := by
  obtain ⟨x, θ, h⟩ := s₁ _ τ
  refine ⟨⟨x, y, θ.symm⟩, rfl, ?_⟩
  refine (congrArg (G₂.map θ.inv.op) (hτ.symm.trans (congrArg (fun t => L.app _ t) h.symm))).trans ?_
  refine (NatTrans.naturality_apply L θ.inv.op _).symm.trans (congrArg (fun t => L.app _ t) ?_)
  refine (presheaf_comp G₁ θ.hom.op θ.inv.op (a₁ x)).symm.trans ?_
  rw [← op_comp, θ.inv_hom_id]
  exact presheaf_id G₁ _

end HodgeAtoms
