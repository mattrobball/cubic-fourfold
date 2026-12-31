module
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

theorem nodePulledCell {A B C D : StackInGroupoids.{0}}
    {u : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {v : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {p : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {q : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (h : IsTwoCartesian (A := A) (B := B) (C := C) (D := D) u v p q) :
    ∃ β : u ≫ p ≅ v ≫ q, IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p q u v β := by
  obtain ⟨⟨g₁,g₂,g₃,P,k,l,c,e⟩,ha,hk,hl⟩ := h
  change P = A.toSchPseudofunctor at ha
  subst P
  change HEq k u at hk
  change HEq l v at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  exact ⟨c,IsTwoCartesianWithCell.of_square ⟨g₁,g₂,g₃,_,u,v,c,e⟩ rfl HEq.rfl HEq.rfl HEq.rfl⟩

/-- A chart of a pullback lifts to a chart for a further base change.
The lift and the commutation cell are chosen together. -/
theorem nodePulledChart {C₁ C N N₁ W W₁ : StackInGroupoids.{0}}
    {u : N₁.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {p₁ : N₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {p : N.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {q : W₁.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (hu : IsTwoCartesian (A := N₁) (B := N) (C := W₁) (D := W) u p₁ p q)
    {c : C₁.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {k : C₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor}
    {r : C.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (hk : IsTwoCartesian (A := C₁) (B := W₁) (C := C) (D := W) k c q r)
    (e : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor) (ε : e ≫ p ≅ r) :
    ∃ f : C₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor,
      IsTwoCartesian (A := C₁) (B := N₁) (C := C) (D := N) f c u e := by
  obtain ⟨β,hβ⟩ := nodePulledCell hu
  obtain ⟨ρ,hρ⟩ := nodePulledCell hk
  let θ := α_ c e p ≪≫ Bicategory.whiskerLeftIso c ε ≪≫ ρ.symm
  obtain ⟨f,α,δ,hf⟩ := exists_lift_of_withCell hβ (c ≫ e) k θ
  refine ⟨f,isTwoCartesian_of_withCell (withCell_symm
    (withCell_cancel hβ (withCell_symm hρ) ε.hom δ.hom α.symm ?_))⟩
  intro V x
  rw [← hf, ← Category.assoc, ← Functor.map_comp]
  have hi : cellAt α.inv V x ≫ cellAt α.hom V x = 𝟙 _ :=
    congrArg (fun t => cellAt t V x) α.inv_hom_id
  change (p.app V).toFunctor.map (cellAt α.inv V x ≫ cellAt α.hom V x) ≫
    (𝟙 _ ≫ cellAt ε.hom V ((c.app V).toFunctor.obj x) ≫ cellAt ρ.inv V x) = _
  rw [hi, (p.app V).toFunctor.map_id, Category.id_comp, Category.id_comp]
  rfl

end HodgeAtoms.Stack
