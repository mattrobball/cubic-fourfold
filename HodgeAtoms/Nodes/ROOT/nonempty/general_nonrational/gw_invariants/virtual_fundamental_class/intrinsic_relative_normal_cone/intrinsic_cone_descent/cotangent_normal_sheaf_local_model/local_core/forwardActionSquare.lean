module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardEquivariant

public noncomputable section
open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct (fst snd)

namespace HodgeAtoms.Stack.CotangentLocal

variable {S : Scheme.{0}} {X Y N Z : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pu : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

def chartForwardScalarOver
    (φ : Z.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π u)
    (s : φ ≫ snd.{1,0} π u ≅ q) :
    (φ ≫ fst.{1,0} π u) ≫ π ≅ q ≫ u :=
  (α_ φ _ _) ≪≫ whiskerLeftIso φ (TauCeti.Stack.twoFiberProduct.iso π u) ≪≫
    (α_ φ _ _).symm ≪≫ whiskerRightIso s u

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardEquivariantOfLaws
    {A : PointedContractingA1Action X N π p}
    {B : PointedContractingA1Action Y Z q pu}
    (hu : u ≫ p ≅ pu)
    (φ : Z.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π u)
    (s : φ ≫ snd.{1,0} π u ≅ q)
    (M : ActionMorphismOver A u B)
    (hm : M.q = φ ≫ fst.{1,0} π u) (ho : HEq M.over (chartForwardScalarOver φ s)) :
    ∃ L : EquivariantMorphism B (A.pullback u pu hu), L.φ = φ := by
  rcases M with ⟨m,o,z,a,hz,ha,h1,h0,hmul,hn⟩
  dsimp only at hm ho
  subst m
  have he : o = chartForwardScalarOver φ s := eq_of_heq ho
  subst o
  refine chartForwardEquivariantOfFirst hu
    (show ActionMorphismOver A u B from ⟨_, _, z, a, hz, ha, h1, h0, hmul, hn⟩)
    φ (Iso.refl _) s ?_
  intro t w
  let y := (φ.app t).toFunctor.obj w
  change (π.app t).toFunctor.map (𝟙 y.fst) ≫
    𝟙 _ ≫ y.iso.hom ≫ 𝟙 _ ≫ (u.app t).toFunctor.map ((s.hom.as.app t).toNatTrans.app w) = _
  erw [(π.app t).toFunctor.map_id, Category.id_comp, Category.id_comp, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
