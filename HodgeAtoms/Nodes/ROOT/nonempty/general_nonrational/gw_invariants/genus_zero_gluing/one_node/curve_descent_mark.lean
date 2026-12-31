module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent_section

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Over one member of a cover, a descended map of total spaces carries a marking of the
source family to the corresponding marking of the target family. -/
theorem marking_comp_eq_of_member {T U : Scheme.{u}} {n₁ k : ℕ} {j₁ : Fin n₁} {j₀ : Fin k}
    {X₁ : Family n₁ T} {X₀ : Family k T} {Y₁ : Family n₁ U} {Y₀ : Family k U}
    {c₁ : (CoGrothendieck.mk U Y₁ : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶
      CoGrothendieck.mk T X₁}
    {c₀ : (CoGrothendieck.mk U Y₀ : CoGrothendieck (markedCurveStack.{u} k)) ⟶
      CoGrothendieck.mk T X₀}
    {θ : (familyOf Y₁).space.left.obj ⟶ (familyOf Y₀).space.left.obj}
    (t : (familyOf X₁).space ⟶ (familyOf X₀).space)
    (hm : ((familyOf Y₁).marking j₁).hom ≫ θ = ((familyOf Y₀).marking j₀).hom)
    (ht : markedCurveTotalMap c₁ ≫ t.left.hom = θ ≫ markedCurveTotalMap c₀)
    (hbase : c₁.base = c₀.base) :
    yoneda.map c₁.base ≫ ((familyOf X₁).marking j₁).hom ≫ t.left.hom =
      yoneda.map c₁.base ≫ ((familyOf X₀).marking j₀).hom := by
  calc yoneda.map c₁.base ≫ ((familyOf X₁).marking j₁).hom ≫ t.left.hom
      = (((familyOf Y₁).marking j₁).hom ≫ markedCurveTotalMap c₁) ≫ t.left.hom := by
        rw [← Category.assoc, (markedCurveTotalMap_cartesian c₁).2 j₁]
    _ = ((familyOf Y₁).marking j₁).hom ≫ (θ ≫ markedCurveTotalMap c₀) := by
        rw [Category.assoc, ht]
    _ = ((familyOf Y₀).marking j₀).hom ≫ markedCurveTotalMap c₀ := by
        rw [← Category.assoc, hm]
    _ = yoneda.map c₀.base ≫ ((familyOf X₀).marking j₀).hom :=
        (markedCurveTotalMap_cartesian c₀).2 j₀
    _ = yoneda.map c₁.base ≫ ((familyOf X₀).marking j₀).hom := by rw [hbase]

/-- A descended map of total spaces carries a marking of the source family to the marking of
the target family that it carries over every member of the cover. -/
theorem marking_comp_eq_of_descended {T : Scheme.{u}}
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T) (S : Sieve T)
    (hS : S = Sieve.ofArrows 𝒰.X 𝒰.f) {n₁ k : ℕ} {j₁ : Fin n₁} {j₀ : Fin k}
    {X₁ : Family n₁ T} {X₀ : Family k T}
    (Y₁ : ∀ h : S.arrows.category, Family n₁ h.obj.left)
    (c₁ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₁ h) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk T X₁)
    (b₁ : ∀ h : S.arrows.category, (c₁ h).base = h.obj.hom)
    (Y₀ : ∀ h : S.arrows.category, Family k h.obj.left)
    (c₀ : ∀ h : S.arrows.category, (CoGrothendieck.mk h.obj.left (Y₀ h) :
      CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk T X₀)
    (b₀ : ∀ h : S.arrows.category, (c₀ h).base = h.obj.hom)
    (θ : ∀ h : S.arrows.category,
      (familyOf (Y₁ h)).space.left.obj ⟶ (familyOf (Y₀ h)).space.left.obj)
    (hm : ∀ h : S.arrows.category,
      ((familyOf (Y₁ h)).marking j₁).hom ≫ θ h = ((familyOf (Y₀ h)).marking j₀).hom)
    (t : (familyOf X₁).space ⟶ (familyOf X₀).space)
    (ht : ∀ h : S.arrows.category,
      markedCurveTotalMap (c₁ h) ≫ t.left.hom = θ h ≫ markedCurveTotalMap (c₀ h)) :
    ((familyOf X₁).marking j₁).hom ≫ t.left.hom = ((familyOf X₀).marking j₀).hom := by
  set α : yoneda.obj T ⟶ (familyOf X₁).space.left.obj :=
    ((familyOf X₁).marking j₁).hom with hα
  set β : yoneda.obj T ⟶ (familyOf X₀).space.left.obj :=
    ((familyOf X₀).marking j₀).hom with hβ
  apply yonedaEquiv.injective
  apply eq_of_forall_map_cover 𝒰.f (cover_sieve_mem_fppf 𝒰)
    (familyOf X₀).space.left.property.isSheaf
  intro i
  rw [map_yonedaEquiv', map_yonedaEquiv']
  let h : S.arrows.category := S.arrows.categoryMk (𝒰.f i) (by
    rw [hS]
    exact (Sieve.mem_ofArrows_iff 𝒰.X 𝒰.f (𝒰.f i)).2 ⟨i, 𝟙 _, (Category.id_comp _).symm⟩)
  have key : yoneda.map (𝒰.f i) ≫ (α ≫ t.left.hom) = yoneda.map (𝒰.f i) ≫ β := by
    have key1 := marking_comp_eq_of_member (t := t) (c₁ := c₁ h) (c₀ := c₀ h) (θ := θ h)
      (hm := hm h) (ht := ht h) (hbase := by rw [b₁ h, b₀ h])
    have e1 : (c₁ h).base = 𝒰.f i := b₁ h
    rw [e1] at key1
    exact key1
  have h2 := congrFun (congrArg (fun φ : yoneda.obj (𝒰.X i) ⟶
      (familyOf X₀).space.left.obj =>
    ⇑(ConcreteCategory.hom (φ.app (op (𝒰.X i))))) key) (𝟙 (𝒰.X i))
  simp only [NatTrans.comp_app, CategoryTheory.hom_comp, Function.comp_apply, yoneda_map_app,
    TypeCat.ofHom_apply, Category.id_comp, Opposite.unop_op] at h2
  exact h2

end HodgeAtoms
