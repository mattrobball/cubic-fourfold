module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_action_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_iso
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

open HodgeAtoms.Stack
namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false


set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence with the classifying pullback and a represented comparison scheme give a cartesian chart presentation compatible with the automorphism action. -/
theorem frameComparisonChartExists {S U : Scheme.{u}}
    (H : Over S) [GrpObj H] {P Z : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {G : SchPseudofunctor.{u}} (z : Z.toSchPseudofunctor ⟶ G)
    (e : (schemeStack S).toSchPseudofunctor ⟶ G)
    (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (a : ∀ T : Over S, (T ⟶ H) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (ha : ∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ H),
        a T' (f ≫ g) = framePointRestriction e f.left T.hom T'.hom (Over.w f).symm ≪≫
          (G.map f.left.op.toLoc).toFunctor.mapIso (a T g) ≪≫
          (framePointRestriction e f.left T.hom T'.hom (Over.w f).symm).symm)
    (ho : ∀ T, a T 1 = Iso.refl _) (hm : ∀ T x y, a T (x * y) = a T x ≪≫ a T y)
    (hL : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    (r : U ⟶ S) (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (W : Over S) (π : W ⟶ Over.mk r)
    (R : SpaceRep q v) (D : SpaceRep e (v ≫ z))
    (i : yoneda.obj W.left ≅ D.space) (hi : i.hom ≫ D.toBase = yoneda.map π.left)
    (hbase : ∀ (A : Scheme.{u}ᵒᵖ) (x : twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A),
      x.fst = ULift.up (Discrete.mk (x.snd.down.as ≫ r))) :
    let V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, v, hv⟩
    ∃ (_inst : ModObj H W) (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
      (j : yoneda.obj W.left ≅ Y.V.obj) (s : (sectionPairPresheaf q V hZ hP).obj (op Y)),
      frameComparisonChart H hP hZ q z e L θ a r v hv W π Y j s ∧
      ∀ Y' : AlgebraicSpaceEtaleObject P.toSchPseudofunctor, Function.Bijective
        (fun f : Y' ⟶ Y => (sectionPairPresheaf q V hZ hP).map f.op s) := by
  intro V
  obtain ⟨d,hd,hn,hs⟩ := frameSpaceRepPoints D π.left i hi
  have hf (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W.left) :
      (d A x).fst = ULift.up (Discrete.mk (x ≫ W.hom)) := by
    rw [hbase,hs]
    exact congrArg (fun g => ULift.up (Discrete.mk g))
      ((Category.assoc x π.left r).trans (congrArg (x ≫ ·) (Over.w π)))
  obtain ⟨act,E,hE,hact⟩ :=
    frameActionPointEquiv e (v ≫ z) π d hd hn hf hs a ha ho hm
  obtain ⟨j,hj,hpt⟩ := exists_chart_iso_of_lift z e q v L θ hL R W.left π.left d hd hn hs
  obtain ⟨w,hw,c,hc,hpair⟩ := stackProperDirectImageSpaceRepChartPair_explicit hP hZ q v hv R
  refine ⟨act,⟨⟨R.space,R.isAlgebraicSpace⟩,w,hw⟩,j,⟨ObjectProperty.homMk R.toBase,c⟩,
    ⟨hj,fun _ x => R.objOf x,E,hc,hact,?_⟩,hpair⟩
  intro T t x
  exact (hpt (op T.left) x.val.left).trans (hE T t x)

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism at the identity point of a comparison chart yields an equivariant product decomposition over the base. -/
theorem frameComparisonTrivialization {S U : Scheme.{u}}
    (H : Over S) [GrpObj H] {P Z : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {G : SchPseudofunctor.{u}} (z : Z.toSchPseudofunctor ⟶ G)
    (e : (schemeStack S).toSchPseudofunctor ⟶ G)
    (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (a : ∀ T : Over S, (T ⟶ H) ≃
      ((e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
       (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩))
    (r : U ⟶ S)
        (v : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
        (W₀ : Over S) (π₀ : W₀ ⟶ Over.mk r) [ModObj H W₀]
        (Y : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
        (j : yoneda.obj W₀.left ≅ Y.V.obj)
        (s : (sectionPairPresheaf q ⟨AlgSpace.ofScheme.obj U, v, hv⟩ hZ hP).obj (op Y))
    (h : frameComparisonChart H hP hZ q z e L θ a r v hv W₀ π₀ Y j s)
    (i : (e.app ⟨op U⟩).toFunctor.obj ⟨⟨r⟩⟩ ≅
      ((v ≫ z).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) :
    ∃ w : H ⊗ Over.mk r ≅ W₀, w.hom ≫ π₀ = snd H (Over.mk r) ∧
      @IsModHom _ _ _ _ _ _ H _ _ W₀ (TauCeti.freeModObj H (Over.mk r)) _ w.hom := by
  obtain ⟨_,_,E,_,hact,_⟩ := h
  let σ := (E (Over.mk r) (𝟙 _)).symm i
  exact frameIsoChartTrivialization (fun T : Over S => G.obj ⟨op T.left⟩)
    (fun T => (e.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩) π₀ a
    (fun T t => ((v ≫ z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩) E hact σ.val σ.property

end HodgeAtoms
