module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardGeometric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOverScheme
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardOfSlice {U : Scheme.{0}} {N X Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    (d : StackInGroupoids.Hom Z (schemeStack U))
    {D : Type 1} [Category.{1} D] (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2})
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.IsEquivalence]
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [b.IsEquivalence]
    (B : D ⥤ Scheme.{0}) (s : n ⋙ forget P ≅ map π ⋙ b)
    (θ : b ⋙ B ≅ forget X.toSchPseudofunctor)
    {q : D} (K : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1,2})
    (G : Z.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
    (z : G.functor ⋙ forget K ⋙ Over.forget q ⋙ B ≅ forget Z.toSchPseudofunctor)
    (c : K ⟶ (Over.forget q).op.toPseudofunctor.comp P)
    (hc : ∀ a, (c.app a).toFunctor.IsEquivalence) :
    let t : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj t
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} π u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} π u)
    let V := G.functor ⋙ map c ⋙ sliceTotalComparison P q
    ∀ i : b.obj w ≅ q,
    (∀ x, z.inv.app x ≫ B.map (G.functor.obj x).base.hom ≫ B.map i.inv ≫ θ.hom.app w =
      ((map d).obj x).fiber.down.as) →
    ∃ φ : StackInGroupoids.Hom Z (twoFibreProductStack π u), φ.IsFiberwiseEquiv ∧
      Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} π u ≅ d) ∧
      ∃ α : map φ ⋙ L ⋙ n ≅ V ⋙ CostructuredArrow.proj (forget P) q,
        ∀ x, let y := (map φ).obj x
             (∀ f : R.obj y ⟶ t, (α.hom.app x).base ≫ (G.functor.obj x).base.hom =
               s.hom.app (L.obj y) ≫ b.map
                 ((ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ i.hom) ∧
             B.map (α.inv.app x).base ≫ B.map (s.hom.app (L.obj y)) ≫
               θ.hom.app ((map π).obj (L.obj y)) = z.hom.app x := by
  intro t w L R V i hg
  have hm := coGrothendieckMap_isEquivalence c hc
  have hs := sliceTotalComparison_isEquivalence P q
  have hv : V.IsEquivalence := by unfold V; infer_instance
  exact chartForwardOverScheme π u d V n b s B θ z i hg

end HodgeAtoms.Stack.CotangentLocal
