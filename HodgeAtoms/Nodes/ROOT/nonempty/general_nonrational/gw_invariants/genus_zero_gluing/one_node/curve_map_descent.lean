module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_map_descent_aux

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Maps between the total spaces of two families of marked curves, given compatibly over the members
of a covering sieve of the base, come from one map. -/
theorem exists_descended_totalMap {T : Scheme.{u}}
    (S : Sieve T) (hS : S ∈ Scheme.fppfTopology T) {n₁ k : ℕ} {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁)
    (φ₁ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk h'.obj.left (Y₁ h')))
    (b₁ : ∀ h : S.arrows.category, (c₁ h).base = h.obj.hom)
    (p₁ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₁ f).base = f.hom.left ∧ φ₁ f ≫ c₁ h' = c₁ h)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀)
    (φ₀ : ∀ {h h' : S.arrows.category}, (h ⟶ h') → ((CoGrothendieck.mk h.obj.left (Y₀ h) :
      CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk h'.obj.left (Y₀ h')))
    (b₀ : ∀ h : S.arrows.category, (c₀ h).base = h.obj.hom)
    (p₀ : ∀ {h h' : S.arrows.category} (f : h ⟶ h'), (φ₀ f).base = f.hom.left ∧ φ₀ f ≫ c₀ h' = c₀ h)
    (θ : ∀ h : S.arrows.category, (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (hθ : ∀ h : S.arrows.category, θ h ≫ (familyOf (Y₀ h)).space.hom.hom = (familyOf (Y₁ h)).space.hom.hom)
    (comm : ∀ {h h' : S.arrows.category} (f : h ⟶ h'),
      θ h ≫ markedCurveTotalMap (φ₀ f) = markedCurveTotalMap (φ₁ f) ≫ θ h') :
    ∃ t : (familyOf X₁).space ⟶ (familyOf X₀).space,
      ∀ h : S.arrows.category, markedCurveTotalMap (c₁ h) ≫ t.left.hom = θ h ≫ markedCurveTotalMap (c₀ h) := by
  have hmem : ∀ h : S.arrows.category, S.arrows (h.obj.hom) := fun h => h.property
  have hcoverS : Sieve.ofArrows (fun h : S.arrows.category => h.obj.left)
      (fun h : S.arrows.category => h.obj.hom) = S := by
    apply Sieve.ext
    intro Y g
    rw [Sieve.mem_ofArrows_iff]
    constructor
    · rintro ⟨i, a, rfl⟩
      exact S.downward_closed (hmem i) a
    · intro hg
      exact ⟨Presieve.categoryMk S.arrows g hg, 𝟙 _, by
        show g = 𝟙 _ ≫ g; rw [Category.id_comp]⟩
  have hcover : Sieve.ofArrows (fun h : S.arrows.category => h.obj.left)
      (fun h : S.arrows.category => h.obj.hom) ∈ Scheme.fppfTopology T := by
    rw [hcoverS]; exact hS
  have hX : Presheaf.IsSheaf Scheme.fppfTopology (familyOf X₀).space.left.obj :=
    (familyOf X₀).space.left.property.isSheaf
  have hc1 : ∀ h : S.arrows.category, IsPullback (markedCurveTotalMap (c₁ h))
      (familyOf (Y₁ h)).space.hom.hom (familyOf X₁).space.hom.hom (yoneda.map (h.obj.hom)) :=
    fun h => descendedTotalMap_cart (c₁ h) (h.obj.hom) (b₁ h)
  have hc0 : ∀ h : S.arrows.category, IsPullback (markedCurveTotalMap (c₀ h))
      (familyOf (Y₀ h)).space.hom.hom (familyOf X₀).space.hom.hom (yoneda.map (h.obj.hom)) :=
    fun h => descendedTotalMap_cart (c₀ h) (h.obj.hom) (b₀ h)
  have hcompat' : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : S.arrows.category)
      (g : V ⟶ i.obj.left) (hh : V ⟶ k.obj.left)
      (hg : g ≫ i.obj.hom = q) (hh2 : hh ≫ k.obj.hom = q),
      pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map g)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫
        ((hc1 i).isoPullback.inv ≫ θ i ≫ markedCurveTotalMap (c₀ i)) =
      pullback.lift (pullback.fst (familyOf X₁).space.hom.hom (yoneda.map q))
          (pullback.snd (familyOf X₁).space.hom.hom (yoneda.map q) ≫ yoneda.map hh)
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hh2]) ≫
        ((hc1 k).isoPullback.inv ≫ θ k ≫ markedCurveTotalMap (c₀ k)) := by
    intro V q i k g hh hg hh2
    exact (descendedTotalMap_key S Y₁ c₁ φ₁ p₁ Y₀ c₀ φ₀ p₀ θ comm hc1 hg
      (hg ▸ S.downward_closed (hmem i) g)).trans
      (descendedTotalMap_key S Y₁ c₁ φ₁ p₁ Y₀ c₀ φ₀ p₀ θ comm hc1 hh2
        (hh2 ▸ S.downward_closed (hmem k) hh)).symm
  obtain ⟨θ₀, hθ₀, -⟩ := sheafHomGlue (U := fun h : S.arrows.category => h.obj.left)
    (fun h : S.arrows.category => h.obj.hom) hcover hX
    (familyOf X₁).space.hom.hom (familyOf X₀).space.hom.hom
    (fun h : S.arrows.category => (hc1 h).isoPullback.inv ≫ θ h ≫ markedCurveTotalMap (c₀ h))
    (descendedTotalMap_comp_space_hom S Y₁ c₁ Y₀ c₀ θ hc1 (descendedTotalMap_comp_space_hom_left S Y₁ Y₀ c₀ θ hθ hc0)) hcompat'
  exact descendedTotalMap_assemble S Y₁ c₁ Y₀ c₀ θ hc1 θ₀ hθ₀.1 (fun h => hθ₀.2 h)

end HodgeAtoms
