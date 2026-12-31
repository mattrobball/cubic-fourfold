module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.atlas_iso

public noncomputable section
open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct (fst snd liftCompFst liftCompSnd isoMk)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardEquivariantOfFirst {S : Scheme.{0}} {X Y N Z : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pu : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X N π p}
    {B : PointedContractingA1Action Y Z q pu}
    (hu : u ≫ p ≅ pu) (P : ActionMorphismOver A u B)
    (φ : Z.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π u)
    (e : φ ≫ fst.{1,0} π u ≅ P.q) (s : φ ≫ snd.{1,0} π u ≅ q)
    (h : ∀ t (w : Z.toSchPseudofunctor.obj t),
      (π.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app w) ≫
        (P.over.hom.as.app t).toNatTrans.app w =
      ((φ.app t).toFunctor.obj w).iso.hom ≫
        (u.app t).toFunctor.map ((s.hom.as.app t).toNatTrans.app w)) :
    ∃ M : EquivariantMorphism B (A.pullback u pu hu), M.φ = φ := by
  apply exists_equivariantMorphism_of_pullback_iso P hu φ
  let a := liftCompFst.{1,0} π u P.q q P.over
  let b := liftCompSnd.{1,0} π u P.q q P.over
  refine isoMk π u (e ≪≫ a.symm) (s ≪≫ b.symm) ?_
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro t
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext w
  change (π.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app w ≫
      𝟙 ((P.q.app t).toFunctor.obj w)) ≫ 𝟙 _ ≫ (P.over.hom.as.app t).toNatTrans.app w ≫ 𝟙 _ =
    𝟙 _ ≫ ((φ.app t).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
      (u.app t).toFunctor.map ((s.hom.as.app t).toNatTrans.app w ≫ 𝟙 ((q.app t).toFunctor.obj w))
  simp only [Category.comp_id, Category.id_comp]
  exact h t w

end HodgeAtoms.Stack.CotangentLocal
