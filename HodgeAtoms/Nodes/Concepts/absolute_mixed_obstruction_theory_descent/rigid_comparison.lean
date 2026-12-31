module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Two routes ending on a faithful Cartesian atlas coincide if they agree after projection
and on a family of points detecting automorphisms of the target. -/
theorem mixedAtlasRigidComparison {X Q S D : StackInGroupoids.{u}}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {cell : i ≫ q ≅ l ≫ t}
    (h : IsTwoCartesianWithCell (F := Q) (X := D) (F' := X) (X' := S) q t i l cell)
    {K : SchPseudofunctor.{u}} {v : K ⟶ X.toSchPseudofunctor}
    {z : K ⟶ Q.toSchPseudofunctor}
    (a b : z ≅ v ≫ i) (P : ∀ V, K.obj V → Prop)
    (hf : ∀ V, (i.app V).toFunctor.Faithful)
    (hr : ∀ e : v ≅ v, (∀ V x, P V x → cellAt e.hom V x = 𝟙 _) →
      ∀ V x, cellAt e.hom V x = 𝟙 _)
    (hp : ∀ V x, (q.app V).toFunctor.map (cellAt a.hom V x) =
      (q.app V).toFunctor.map (cellAt b.hom V x))
    (hu : ∀ V x, P V x → cellAt a.hom V x = cellAt b.hom V x) :
    ∀ V x, cellAt a.hom V x = cellAt b.hom V x := by
  let d := a.symm ≪≫ b
  have ed V x : cellAt d.hom V x = cellAt a.inv V x ≫ cellAt b.hom V x := rfl
  have ea V x : cellAt a.inv V x ≫ cellAt a.hom V x = 𝟙 _ :=
    congrArg (fun m => (m.as.app V).toNatTrans.app x) a.inv_hom_id
  obtain ⟨e, he⟩ := exists_two_cell_of_withCell h (v := v) (v' := v) d.hom
    (𝟙 (v ≫ l)) (by
      intro V x
      have eq : (q.app V).toFunctor.map (cellAt d.hom V x) = 𝟙 _ := by
        rw [ed, CategoryTheory.Functor.map_comp, ← hp, ← CategoryTheory.Functor.map_comp,
          ea, CategoryTheory.Functor.map_id]
      rw [eq, Category.id_comp]
      change _ = _ ≫ (t.app V).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.comp_id])
  have er := hr e (by
    intro V x hx
    apply (i.app V).toFunctor.map_injective
    rw [(he V x).1, CategoryTheory.Functor.map_id, ed, ← hu V x hx, ea]
    rfl)
  intro V x
  have hd := (he V x).1
  rw [er, CategoryTheory.Functor.map_id, ed] at hd
  have ha : cellAt a.hom V x ≫ cellAt a.inv V x = 𝟙 _ :=
    congrArg (fun m => (m.as.app V).toNatTrans.app x) a.hom_inv_id
  exact (Category.comp_id _).symm.trans ((congrArg (cellAt a.hom V x ≫ ·) hd).trans
    (by rw [← Category.assoc, ha, Category.id_comp]))

end HodgeAtoms
