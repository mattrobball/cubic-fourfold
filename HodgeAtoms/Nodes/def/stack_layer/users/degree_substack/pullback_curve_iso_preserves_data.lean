module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.pullback_curve_iso_preserves_markings
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.pullback_curve_iso_preserves_target

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A stage isomorphism of pullback curves that preserves the markings and target map at the
limit preserves them after refinement. -/
@[blueprint "pullback_curve_iso_preserves_data"]
theorem pullback_curve_iso_preserves_data {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) (i : I)
    {S Y T₀ T₁ : Scheme.{u}} (sY : Y ⟶ S) [LocallyOfFiniteType sY]
    (s : D.obj i ⟶ S) (r₀ : T₀ ⟶ S) (r₁ : T₁ ⟶ S)
    {n : ℕ} (P₀ : PointedPrestableFamily T₀ n) (P₁ : PointedPrestableFamily T₁ n)
    (h₀ : D.obj i ⟶ T₀) (h₁ : D.obj i ⟶ T₁)
    (hs₀ : h₀ ≫ r₀ = s) (hs₁ : h₁ ≫ r₁ = s)
    (m₀ : P₀.total ⟶ Y) (m₁ : P₁.total ⟶ Y)
    (hm₀ : m₀ ≫ sY = P₀.toBase ≫ r₀) (hm₁ : m₁ ≫ sY = P₁.toBase ≫ r₁)
    (j : I) (t : j ⟶ i)
    (b : (P₀.pullback (D.map t ≫ h₀)).total ≅ (P₁.pullback (D.map t ≫ h₁)).total)
    (hb : b.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    let Q₀ := pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map t ≫ h₀)
      (𝟙 _) (c.π.app j) (𝟙 _) (by simp) (by simpa only [Category.comp_id] using (c.w_assoc t h₀).symm)
    (∀ v, (P₀.pullback (c.π.app i ≫ h₀)).marking v ≫ Q₀ ≫ b.hom ≫ pullback.fst _ _ =
      c.π.app i ≫ h₁ ≫ P₁.marking v) →
    Q₀ ≫ b.hom ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀ →
    ∃ (k : I) (f : k ⟶ j)
      (e : (P₀.pullback (D.map (f ≫ t) ≫ h₀)).total ≅
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).total),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      (∀ v, (P₀.pullback (D.map (f ≫ t) ≫ h₀)).marking v ≫ e.hom =
        (P₁.pullback (D.map (f ≫ t) ≫ h₁)).marking v) ∧
      e.hom ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀ ∧
      pullback.map P₀.toBase (c.π.app i ≫ h₀) P₀.toBase (D.map (f ≫ t) ≫ h₀)
        (𝟙 _) (c.π.app k) (𝟙 _) (by simp) (by simpa only [Category.comp_id] using (c.w_assoc (f ≫ t) h₀).symm) ≫
          e.hom ≫ pullback.fst _ _ = Q₀ ≫ b.hom ≫ pullback.fst _ _ ∧
      ∃ l : pullback P₀.toBase (D.map (f ≫ t) ≫ h₀) ⟶
          pullback P₀.toBase (D.map t ≫ h₀),
        l ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ D.map f ∧
        e.hom ≫ pullback.fst _ _ = l ≫ b.hom ≫ pullback.fst _ _ := by
  intro q hMark hMap
  obtain ⟨k₁, f₁, b₁, hb₁, hMark₁, hπ₁, l₁, h₁₀, h₁₁, he₁⟩ :=
    pullback_curve_iso_preserves_markings hc i P₀ P₁ h₀ h₁ j t b hb hMark
  dsimp [q] at hMap
  obtain ⟨k, f, e, he, hMark', hMap', hπ, v, hf, l₂, h₂₀, h₂₁, he₂⟩ :=
    pullback_curve_iso_preserves_target hc i sY s r₀ r₁ P₀ P₁ h₀ h₁ hs₀ hs₁
      m₀ m₁ hm₀ hm₁ j t b hb k₁ f₁ b₁ hb₁ hMark₁ hπ₁ hMap
  refine ⟨k, f, e, he, hMark', hMap', hπ, l₂ ≫ l₁, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁₀, h₂₀]
  · rw [Category.assoc, h₁₁, ← Category.assoc, h₂₁, Category.assoc]
    rw [← D.map_comp v f₁, ← hf]
  · rw [Category.assoc l₂ l₁]
    exact he₂.trans (congrArg (l₂ ≫ ·) he₁)

end HodgeAtoms.Stack
