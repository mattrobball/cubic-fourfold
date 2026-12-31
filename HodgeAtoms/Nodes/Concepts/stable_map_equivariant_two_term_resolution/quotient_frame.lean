module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient_unit
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the classifying stack composed after its standard atlas is isomorphic to the identity. -/
theorem frameAtlasOverBase {S : Scheme.{u}} (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom] :
    let B := quotientStackOver D.X (Over.mk (𝟙 S))
    let c := quotientAtlasMap D.X (Over.mk (𝟙 S))
    Nonempty (Iso (C := (schemeStack S).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (c.vcomp B.toBase) (𝟙 _)) := by
  intro B c
  obtain ⟨hs, ht⟩ := quotientAtlasMap_isRepresentable D.X (Over.mk (𝟙 S))
  have h := quotientAtlasMap_atlasStr D.X (Over.mk (𝟙 S)) hs ht
  have z : ((c.vcomp B.toBase).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
      (show ULift.{u+1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) :=
    congrArg (fun f : S ⟶ S => ULift.up.{u+1} (Discrete.mk f)) h
  exact ⟨(StackInGroupoids.yonedaEquiv S (schemeStack S)).functor.preimageIso (eqToIso z)⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a map to a classifying stack, the upper leg of a Cartesian square with the standard atlas may be taken to be the structure map of the total space. -/
theorem frameSquareOverBase {S U : Scheme.{u}} (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom] {M : StackOver S}
    (g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S))))
    (p : StackInGroupoids.Hom (schemeStack U) M.X)
    (q : StackInGroupoids.Hom (schemeStack U) (schemeStack S))
    (hc : IsTwoCartesian (A := schemeStack U) (B := schemeStack S) (C := M.X)
        (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
        q p (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left) :
    IsTwoCartesian (A := schemeStack U) (B := schemeStack S) (C := M.X)
        (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
        (p.vcomp M.toBase) p (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left := by
  let B := quotientStackOver D.X (Over.mk (𝟙 S))
  let c := quotientAtlasMap D.X (Over.mk (𝟙 S))
  obtain ⟨r⟩ := frameAtlasOverBase D
  obtain ⟨s⟩ := hc.twoCell
  have w : g.left.vcomp B.toBase = M.toBase := Over.w g
  have y : Iso (C := (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      q (p.vcomp M.toBase) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q r.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) q c B.toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s B.toBase ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) p g.left B.toBase ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p (eqToIso w)
  exact isTwoCartesian_of_iso_top_bot y (Iso.refl _) hc

set_option backward.isDefEq.respectTransparency false in
/-- If a stack M over S is equivalent to an action quotient of a scheme P by a smooth affine group D, the pullback of the standard atlas of BD along the induced classifying map is represented by P with its structure map to S. -/
theorem frameSquareOfQuotientEquivalence {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P : Over S) (hP : X.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj P))
    {M : StackOver S} (d : StackOver.Hom M (stackActionQuotient G X A))
    (hd : d.left.IsFiberwiseEquiv) :
    let g : StackOver.Hom M (quotientStackOver G.X (Over.mk (𝟙 S))) :=
      (show M.toOver ⟶ (stackActionQuotient G X A).toOver from d) ≫
        (show (stackActionQuotient G X A).toOver ⟶ (quotientStackOver G.X (Over.mk (𝟙 S))).toOver from
          stackActionQuotientForget G X A)
    ∃ p : StackInGroupoids.Hom (schemeStack P.left) M.X,
      IsTwoCartesian (A := schemeStack P.left) (B := schemeStack S) (C := M.X)
        (D := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
        (p.vcomp M.toBase) p (quotientAtlasMap G.X (Over.mk (𝟙 S))) g.left := by
  intro g
  let Q := stackActionQuotient G X A
  let B := quotientStackOver G.X (Over.mk (𝟙 S))
  let f : Q.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := (stackActionQuotientForget G X A).left
  let a : M.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := d.left
  obtain ⟨e,he,⟨i⟩,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d hd
  let b : Q.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := e.left
  have j : Iso (C := Q.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) f (b ≫ a ≫ f) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) i.symm f ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) b a f
  obtain ⟨u,q,hu⟩ := quotientSchemeFrameSquare G X A P hP
  have hc := isTwoCartesian_postcomp_left_of_equiv (e := e.left) (bot' := g.left)
    (isTwoCartesian_of_iso_bottom j hu)
    (fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 he V.as.unop) rfl
  exact ⟨_, frameSquareOverBase G g _ _ hc⟩

end HodgeAtoms
