module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_pushout

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- Over a scheme mapping to a chart base, the glued family is still the pushout of the two
pieces along the node marks, compatibly with the inclusions of the pieces into the glued
family, when the chart inclusions of the pieces are over the chart base. -/
theorem chart_isPushout_pullback {T U V : Scheme.{u}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k}
    {ι₁ : A₁.space.left.obj ⟶ A.space.left.obj} {ι₂ : A₂.space.left.obj ⟶ A.space.left.obj}
    (f : U ⟶ T)
    (P₁ : PointedPrestableFamily U n₁) (P₂ : PointedPrestableFamily U n₂)
    (P : PointedPrestableFamily U k)
    (c₁ : Chart(A₁, f) ≅ yoneda.obj P₁.total) (c₂ : Chart(A₂, f) ≅ yoneda.obj P₂.total)
    (c : Chart(A, f) ≅ yoneda.obj P.total)
    (hc₁ : IsCurveChart A₁ f P₁ c₁) (hc₂ : IsCurveChart A₂ f P₂ c₂) (hc : IsCurveChart A f P c)
    (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total)
    (hpo : IsPushout (P₁.marking i₁) (P₂.marking i₂) a b)
    (ha : yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ ι₁)
    (ha2 : yoneda.map a ≫ c.inv ≫ pullback.snd _ _ = c₁.inv ≫ pullback.snd _ _)
    (hb : yoneda.map b ≫ c.inv ≫ pullback.fst _ _ = c₂.inv ≫ pullback.fst _ _ ≫ ι₂)
    (hb2 : yoneda.map b ≫ c.inv ≫ pullback.snd _ _ = c₂.inv ≫ pullback.snd _ _)
    (g : V ⟶ U) :
    ∃ (c₁ᵥ : Chart(A₁, g ≫ f) ≅ yoneda.obj (P₁.pullback g).total)
      (c₂ᵥ : Chart(A₂, g ≫ f) ≅ yoneda.obj (P₂.pullback g).total)
      (cᵥ : Chart(A, g ≫ f) ≅ yoneda.obj (P.pullback g).total)
      (ã₁ : (P₁.pullback g).total ⟶ (P.pullback g).total)
      (ã₂ : (P₂.pullback g).total ⟶ (P.pullback g).total),
      IsCurveChart A₁ (g ≫ f) (P₁.pullback g) c₁ᵥ ∧
      IsCurveChart A₂ (g ≫ f) (P₂.pullback g) c₂ᵥ ∧
      IsCurveChart A (g ≫ f) (P.pullback g) cᵥ ∧
      IsPushout ((P₁.pullback g).marking i₁) ((P₂.pullback g).marking i₂) ã₁ ã₂ ∧
      ã₁ ≫ pullback.snd P.toBase g = pullback.snd P₁.toBase g ∧
      ã₂ ≫ pullback.snd P.toBase g = pullback.snd P₂.toBase g ∧
      c₁ᵥ.hom ≫ yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι₁ ∧
      c₂ᵥ.hom ≫ yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ι₂ := by
  have ht₁ : yoneda.map P₁.toBase = c₁.inv ≫ pullback.snd _ _ := by
    rw [← hc₁.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht₂ : yoneda.map P₂.toBase = c₂.inv ≫ pullback.snd _ _ := by
    rw [← hc₂.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have ht : yoneda.map P.toBase = c.inv ≫ pullback.snd _ _ := by
    rw [← hc.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have haover : a ≫ P.toBase = P₁.toBase := by
    have key : yoneda.map (a ≫ P.toBase) = yoneda.map P₁.toBase := by
      calc yoneda.map (a ≫ P.toBase) = yoneda.map a ≫ c.inv ≫ pullback.snd _ _ := by
            rw [CategoryTheory.Functor.map_comp, ht]
        _ = c₁.inv ≫ pullback.snd _ _ := ha2
        _ = yoneda.map P₁.toBase := ht₁.symm
    exact CategoryTheory.Yoneda.fullyFaithful.map_injective key
  have hbover : b ≫ P.toBase = P₂.toBase := by
    have key : yoneda.map (b ≫ P.toBase) = yoneda.map P₂.toBase := by
      calc yoneda.map (b ≫ P.toBase) = yoneda.map b ≫ c.inv ≫ pullback.snd _ _ := by
            rw [CategoryTheory.Functor.map_comp, ht]
        _ = c₂.inv ≫ pullback.snd _ _ := hb2
        _ = yoneda.map P₂.toBase := ht₂.symm
    exact CategoryTheory.Yoneda.fullyFaithful.map_injective key
  obtain ⟨c₁ᵥ, ht₁', hm₁, hcomp₁⟩ := chart_pullback A₁ f P₁ c₁ hc₁.toBase hc₁.marking g
  obtain ⟨c₂ᵥ, ht₂', hm₂, hcomp₂⟩ := chart_pullback A₂ f P₂ c₂ hc₂.toBase hc₂.marking g
  obtain ⟨cᵥ, ht', hm, hcomp⟩ := chart_pullback A f P c hc.toBase hc.marking g
  obtain ⟨ã₁, ã₂, hpoᵥ, hã₁fst, hã₁snd, hã₂fst, hã₂snd⟩ :=
    pointedPrestable_pushout_pullback P₁ P₂ P a b hpo haover hbover g
  have e1 : yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _ =
      yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫ pullback.fst _ _ ≫ ι₁ := by
    calc yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _
        = yoneda.map ã₁ ≫ yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫
            pullback.fst _ _ := by rw [hcomp]
      _ = yoneda.map (pullback.fst P₁.toBase g ≫ a) ≫ c.inv ≫ pullback.fst _ _ := by
          simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, hã₁fst]
      _ = yoneda.map (pullback.fst P₁.toBase g) ≫
            (yoneda.map a ≫ c.inv ≫ pullback.fst _ _) := by
          rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫ pullback.fst _ _ ≫ ι₁ := by
          rw [ha]
  have e2 : yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _ =
      yoneda.map (pullback.fst P₂.toBase g) ≫ c₂.inv ≫ pullback.fst _ _ ≫ ι₂ := by
    calc yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _
        = yoneda.map ã₂ ≫ yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫
            pullback.fst _ _ := by rw [hcomp]
      _ = yoneda.map (pullback.fst P₂.toBase g ≫ b) ≫ c.inv ≫ pullback.fst _ _ := by
          simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, hã₂fst]
      _ = yoneda.map (pullback.fst P₂.toBase g) ≫
            (yoneda.map b ≫ c.inv ≫ pullback.fst _ _) := by
          rw [CategoryTheory.Functor.map_comp]; simp only [Category.assoc]
      _ = yoneda.map (pullback.fst P₂.toBase g) ≫ c₂.inv ≫ pullback.fst _ _ ≫ ι₂ := by
          rw [hb]
  refine ⟨c₁ᵥ, c₂ᵥ, cᵥ, ã₁, ã₂, ⟨ht₁', hm₁⟩, ⟨ht₂', hm₂⟩, ⟨ht', hm⟩, hpoᵥ, hã₁snd, hã₂snd,
    ?_, ?_⟩
  · calc c₁ᵥ.hom ≫ yoneda.map ã₁ ≫ cᵥ.inv ≫ pullback.fst _ _
        = c₁ᵥ.hom ≫ (yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫
            pullback.fst _ _ ≫ ι₁) := by rw [e1]
      _ = (c₁ᵥ.hom ≫ yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫
            pullback.fst _ _) ≫ ι₁ := by simp only [Category.assoc]
      _ = ((c₁ᵥ.hom ≫ c₁ᵥ.inv) ≫ pullback.fst _ _) ≫ ι₁ := by
          rw [← hcomp₁]; simp only [← Category.assoc]
      _ = pullback.fst _ _ ≫ ι₁ := by
          simp only [Iso.hom_inv_id, Category.id_comp]
  · calc c₂ᵥ.hom ≫ yoneda.map ã₂ ≫ cᵥ.inv ≫ pullback.fst _ _
        = c₂ᵥ.hom ≫ (yoneda.map (pullback.fst P₂.toBase g) ≫ c₂.inv ≫
            pullback.fst _ _ ≫ ι₂) := by rw [e2]
      _ = (c₂ᵥ.hom ≫ yoneda.map (pullback.fst P₂.toBase g) ≫ c₂.inv ≫
            pullback.fst _ _) ≫ ι₂ := by simp only [Category.assoc]
      _ = ((c₂ᵥ.hom ≫ c₂ᵥ.inv) ≫ pullback.fst _ _) ≫ ι₂ := by
          rw [← hcomp₂]; simp only [← Category.assoc]
      _ = pullback.fst _ _ ≫ ι₂ := by
          simp only [Iso.hom_inv_id, Category.id_comp]

end HodgeAtoms
