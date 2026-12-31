module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.two_cartesian.api
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_cocone
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_two_squares
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
open TauCeti.Stack.twoFiberProduct

/-- Extension from the fppf slice preserves a specified Cartesian square.
Compare the given apex to the canonical pullback before extension. -/
theorem ofSliceMap_twoCartesianSquareAt {S : Scheme.{u}}
    (Y F G H : FppfSliceStack S) (f : F.val ⟶ G.val) (g : H.val ⟶ G.val)
    (k : Y.val ⟶ F.val) (p : Y.val ⟶ H.val) (sq : TwoCartesianSquareAt f g k p) :
    IsTwoCartesian
      (StackOver.ofSliceMap Y.property.1 F.property.1 Y.property.2 F.property.2 k).left
      (StackOver.ofSliceMap Y.property.1 H.property.1 Y.property.2 H.property.2 p).left
      (StackOver.ofSliceMap F.property.1 G.property.1 F.property.2 G.property.2 f).left
      (StackOver.ofSliceMap H.property.1 G.property.1 H.property.2 G.property.2 g).left := by
  have := F.property.2
  have := G.property.2
  have := H.property.2
  let P := TauCeti.Stack.twoFiberProduct.{u+1,u} f g
  have hg (U : (Over S)ᵒᵖ) : IsGroupoid (P.obj ⟨U⟩) := by
    have := F.property.1 U
    have := H.property.1 U
    have := G.property.1 U
    change IsGroupoid (Limits.CategoricalPullback (f.app ⟨U⟩).toFunctor (g.app ⟨U⟩).toFunctor)
    infer_instance
  have hs : P.IsStack (Scheme.fppfTopology.over S) := by unfold P; infer_instance
  let T : Y.val ⟶ P := lift.{u+1,u} f g k p sq.comm
  have he (U : Over S) : (T.app ⟨op U⟩).toFunctor.IsEquivalence := by
    have h := isEquivalence_of_twoCartesianSquareAt sq.comm sq rfl (op U)
    let e : (k ≫ f).app ⟨op U⟩ ≅ (p ≫ g).app ⟨op U⟩ :=
      ⟨sq.comm.hom.as.app ⟨op U⟩, sq.comm.inv.as.app ⟨op U⟩,
       congrArg (fun m => m.as.app ⟨op U⟩) sq.comm.hom_inv_id,
       congrArg (fun m => m.as.app ⟨op U⟩) sq.comm.inv_hom_id⟩
    rw [show Pseudofunctor.StrongTrans.isoApp sq.comm ⟨op U⟩ = e from
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)] at h
    exact h
  have ht := StackOver.ofSliceMap_isFiberwiseEquiv Y.property.1 hg Y.property.2 hs T he
  have hc := StackOver.ofSliceMap_twoFiberProduct_isTwoCartesian f g F.property.1 H.property.1
    G.property.1 F.property.2 H.property.2 G.property.2 hg hs
  let a : P ⟶ F.val := fst.{u+1,u} f g
  let b : P ⟶ H.val := snd.{u+1,u} f g
  let ca := StackOver.ofSliceMapComp Y.property.1 hg F.property.1 Y.property.2 hs F.property.2
    T a (T ≫ a) (Pseudofunctor.CoGrothendieck.mapCompIso T a).symm (fun _ => rfl)
  let cb := StackOver.ofSliceMapComp Y.property.1 hg H.property.1 Y.property.2 hs H.property.2
    T b (T ≫ b) (Pseudofunctor.CoGrothendieck.mapCompIso T b).symm (fun _ => rfl)
  obtain ⟨ia⟩ := StackOver.ofSliceMap_iso_of_iso Y.property.1 F.property.1 Y.property.2
    F.property.2 (liftCompFst.{u+1,u} f g k p sq.comm)
  obtain ⟨ib⟩ := StackOver.ofSliceMap_iso_of_iso Y.property.1 H.property.1 Y.property.2
    H.property.2 (liftCompSnd.{u+1,u} f g k p sq.comm)
  have h := bigJFixed_precompose ht (ca ≪≫ ia) hc
  exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot (cb ≪≫ ib) (Iso.refl _)
    (isTwoCartesian_swap h))
end HodgeAtoms.Stack
