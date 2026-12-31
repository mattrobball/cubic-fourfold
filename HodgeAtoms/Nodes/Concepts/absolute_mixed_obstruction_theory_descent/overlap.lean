module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_lift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Cancel the two corner identities along an overlap. The only additional
identity needed is the transport law for the two trivializations. -/
theorem cornerCell_overlap {C : Type*} [Category* C] [IsGroupoid C]
    {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ W L : C}
    (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂) (g₂' : B₂ ⟶ A₂)
    (b₁ : B₁ ⟶ D₁) (b₂ : B₂ ⟶ D₂)
    (e₁ : D₁ ⟶ E₁) (e₂ : D₂ ⟶ E₂)
    (a₁ : A₁ ⟶ E₁) (a₂ : A₂ ⟶ E₂)
    (h : A₂ ⟶ A₁) (k : E₂ ⟶ E₁)
    (y : W ⟶ B₁) (y' : B₁ ⟶ W) (j : W ⟶ L) (j' : L ⟶ W) (m : D₂ ⟶ L)
    (hg : g₂' ≫ g₂ = 𝟙 _) (hy : y' ≫ y = 𝟙 _) (hj : j ≫ j' = 𝟙 _)
    (h₁ : g₁ ≫ b₁ ≫ e₁ = a₁) (h₂ : g₂ ≫ b₂ ≫ e₂ = a₂)
    (hn : h ≫ a₁ = a₂ ≫ k)
    (ht : m ≫ j' ≫ y ≫ b₁ ≫ e₁ = e₂ ≫ k) :
    g₂' ≫ h ≫ g₁ ≫ y' ≫ j = b₂ ≫ m := by
  apply (cancel_mono (j' ≫ y ≫ b₁ ≫ e₁)).mp
  simp only [Category.assoc, reassoc_of% hj,
    reassoc_of% hy, h₁, hn, ← h₂, reassoc_of% hg, ht]

/-- Project a quotient overlap to the base using naturality of the mixed
square. Only the change of the two trivializations remains to be checked. -/
theorem cornerCell_overlap_route {P Z Q X S D : StackInGroupoids.{u}}
    {v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {n : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {R : Z.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (γ : v ≫ f ≅ p ≫ i) (β : i ≫ q ≅ l ≫ n) (α : f ≫ q ≅ R)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x₁ x₂ : P.toSchPseudofunctor.obj V)
    (y : X.toSchPseudofunctor.obj V)
    (h : (v.app V).toFunctor.obj x₂ ⟶ (v.app V).toFunctor.obj x₁)
    (t : (i.app V).toFunctor.obj y ⟶ (i.app V).toFunctor.obj ((p.app V).toFunctor.obj x₁))
    (t' : (i.app V).toFunctor.obj ((p.app V).toFunctor.obj x₁) ⟶ (i.app V).toFunctor.obj y)
    (ht : t' ≫ t = 𝟙 _)
    (m : (n.app V).toFunctor.obj ((l.app V).toFunctor.obj ((p.app V).toFunctor.obj x₂)) ⟶
      (n.app V).toFunctor.obj ((l.app V).toFunctor.obj y))
    (e : ∀ x, (n.app V).toFunctor.obj ((l.app V).toFunctor.obj ((p.app V).toFunctor.obj x)) ⟶
      (R.app V).toFunctor.obj ((v.app V).toFunctor.obj x))
    (he : ∀ x, (q.app V).toFunctor.map (cellAt γ.hom V x) ≫
      cellAt β.hom V ((p.app V).toFunctor.obj x) ≫ e x =
      cellAt α.hom V ((v.app V).toFunctor.obj x))
    (hm : m ≫ cellAt β.inv V y ≫ (q.app V).toFunctor.map t ≫
      cellAt β.hom V ((p.app V).toFunctor.obj x₁) ≫ e x₁ =
        e x₂ ≫ (R.app V).toFunctor.map h) :
    (q.app V).toFunctor.map (cellAt γ.inv V x₂ ≫ (f.app V).toFunctor.map h ≫
      cellAt γ.hom V x₁ ≫ t') ≫ cellAt β.hom V y =
      cellAt β.hom V ((p.app V).toFunctor.obj x₂) ≫ m := by
  have hg : cellAt γ.inv V x₂ ≫ cellAt γ.hom V x₂ = 𝟙 _ :=
    congrArg (fun a => cellAt a V x₂) γ.inv_hom_id
  have hb : cellAt β.hom V y ≫ cellAt β.inv V y = 𝟙 _ :=
    congrArg (fun a => cellAt a V y) β.hom_inv_id
  have hg' := congrArg (fun a => (q.app V).toFunctor.map a) hg
  have ht' := congrArg (fun a => (q.app V).toFunctor.map a) ht
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at hg' ht'
  simp only [Functor.map_comp, Category.assoc]
  have := D.isGroupoid
  exact cornerCell_overlap (C := D.toSchPseudofunctor.obj V)
    ((q.app V).toFunctor.map (cellAt γ.hom V x₁))
    ((q.app V).toFunctor.map (cellAt γ.hom V x₂))
    ((q.app V).toFunctor.map (cellAt γ.inv V x₂))
    (cellAt β.hom V ((p.app V).toFunctor.obj x₁))
    (cellAt β.hom V ((p.app V).toFunctor.obj x₂))
    (e x₁) (e x₂) (cellAt α.hom V ((v.app V).toFunctor.obj x₁))
    (cellAt α.hom V ((v.app V).toFunctor.obj x₂))
    ((q.app V).toFunctor.map ((f.app V).toFunctor.map h)) ((R.app V).toFunctor.map h)
    ((q.app V).toFunctor.map t) ((q.app V).toFunctor.map t')
    (cellAt β.hom V y) (cellAt β.inv V y) m
    hg' ht' hb
    (he x₁) (he x₂) ((α.hom.as.app V).toNatTrans.naturality h) hm

end HodgeAtoms.Stack
