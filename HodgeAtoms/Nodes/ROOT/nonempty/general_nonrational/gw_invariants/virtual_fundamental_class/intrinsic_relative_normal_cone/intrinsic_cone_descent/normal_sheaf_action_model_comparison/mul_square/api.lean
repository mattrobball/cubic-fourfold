module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.post_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_pasting
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)


set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulSquare {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    (L' : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic')
    (G : PicardStackMorphism Pic Pic'
      (fun z => L.monoidal z.as.unop) (fun z => L'.monoidal z.as.unop)
      (fun z => L.symmetric z.as.unop) (fun z => L'.symmetric z.as.unop)
      (fun f => L.restrictionMonoidal f) (fun f => L'.restrictionMonoidal f))
    (k : PicardStackScalarCompatibility L L' G)
    {x y z w : (totalStack Pic).CoGrothendieck} :
    let q := scalarProdSnd (RR(Base)) Fbig
    let P := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} q (totalStackProj Pic))
    let P' := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} q (totalStackProj Pic'))
    let A := map (nativeScalarAction L)
    let A' := map (nativeScalarAction L')
    let u := totalStackMorphism G.toStrongTrans
    let v := scalarDomainMorphism (R := RR(Base)) G.toStrongTrans
    let S := map v
    let T := map u
    ∀ (σ : P ⋙ T ≅ S ⋙ P') (β : A ⋙ T ≅ S ⋙ A'),
    (∀ a, σ.hom.app a = 𝟙 (T.obj (P.obj a))) →
    (∀ a, β.hom.app a = (coGrothendieckMapIso (totalStackEquivariance L L' G k)).hom.app a) →
    let shift := fun {x y} (a : ScalarActionComparisonAt P A x y) =>
      (⟨S.obj a.point, T.mapIso a.projection ≪≫ σ.app a.point,
        T.mapIso a.action ≪≫ β.app a.point⟩ :
          ScalarActionComparisonAt P' A' (T.obj x) (T.obj y))
    ∀ (a : ScalarActionComparisonAt P A x y) (b : ScalarActionComparisonAt P A x z)
      (c : ScalarActionComparisonAt P A y w) (f : z ⟶ w) (r : (RR(Base)).obj (op a.point.base)),
      scalarMultiplicationComparisonPasting a b c f (nativeScalarMultiplicationAt L a.point r) →
      scalarMultiplicationComparisonPasting (shift a) (shift b) (shift c) (T.map f)
        (nativeScalarMultiplicationAt L' (S.obj a.point) r) := by
  intro q P P' A A' u v S T σ β hs hb shift a b c f r h
  let n := nativeScalarMultiplicationAt L a.point r
  let n' := nativeScalarMultiplicationAt L' (S.obj a.point) r
  refine Exists.elim h fun i h => ?_
  refine Exists.elim h fun o h => ?_
  refine Exists.elim (normalPostMulCell L L' G k a.point r σ β hs hb) fun j h₁ => ?_
  refine Exists.elim h₁ fun l h₂ => ?_
  unfold scalarMultiplicationComparisonPasting
  dsimp only [shift, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv]
  with_reducible
    refine normalPostMulPasting P A P' A' S T σ β
      a.projection b.projection c.projection a.action b.action c.action f n.cell n'.cell
      (eqToHom n.productProjection) (eqToHom n.iteratedProjection)
      (eqToHom n'.productProjection) (eqToHom n'.iteratedProjection)
      j l h₂.1 h₂.2.1 h₂.2.2 i o h.1 h.2.1 h.2.2

end HodgeAtoms.Stack
