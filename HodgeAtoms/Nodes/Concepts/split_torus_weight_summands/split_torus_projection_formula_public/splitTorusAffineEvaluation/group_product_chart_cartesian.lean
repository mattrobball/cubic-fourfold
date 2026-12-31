module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

/-!
# Scheme charts of `G ×_S Y` over a scheme chart of `Y`

For a scheme `U` over `Y` and a scheme `Z` over `G ×_S Y` whose points are the pairs of a point of
`G` and a point of `U` with the same image in `S`, the square over `G ×_S Y ⟶ Y` is 2-Cartesian.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme `Z` over `G ×_S Y` whose points are the pairs of a point of `G` and a point of a scheme
`U` over `Y` with the same image in `S` is the base change of `U` along `G ×_S Y ⟶ Y`. -/
theorem groupProduct_chart_isTwoCartesian {S : Scheme.{u}} (G : Over S) (Y : StackOver S)
    {Z U : Scheme.{u}} (w : StackInGroupoids.Hom (schemeStack Z) (groupSchemeActionProduct G Y).X)
    (b : Z ⟶ U) (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Z).toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp w (groupSchemeActionProjectionPseudofunctor G Y))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap b) a))
    (hinj : ∀ (B : Scheme.{u}ᵒᵖ) (q q' : B.unop ⟶ Z),
      ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as =
        ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q'))).fst.down.as →
      q ≫ b = q' ≫ b → q = q')
    (hex : ∀ (B : Scheme.{u}ᵒᵖ) (t : B.unop ⟶ G.left) (y : B.unop ⟶ U),
      t ≫ G.hom = ((Y.toBase.app ⟨B⟩).toFunctor.obj
        ((a.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).down.as →
      ∃ q : B.unop ⟶ Z,
        ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as = t ∧ q ≫ b = y) :
    IsTwoCartesian w (HodgeAtoms.schemeStackMap b)
      (groupSchemeActionProjectionPseudofunctor G Y) a := by
  refine ⟨{ apex := (schemeStack Z).toSchPseudofunctor
            fst := w
            snd := HodgeAtoms.schemeStackMap b
            comm := cell
            isGroupoidValued_source := (groupSchemeActionProduct G Y).X.isGroupoid
            isGroupoidValued_target := Y.X.isGroupoid
            isGroupoidValued_base := (schemeStack U).isGroupoid
            isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  intro B
  -- the comparison isomorphism in the fibre of `Y`
  let σ : ∀ q : B.unop ⟶ Z,
      ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).snd ≅
        (a.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (q ≫ b))) := fun q =>
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨B⟩)).app (ULift.up (Discrete.mk q))
  refine { faithful := ⟨fun _ => Discrete.hom_eq⟩, full := ⟨fun {x y} k => ?_⟩, essSurj := ⟨fun z => ?_⟩ }
  · obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    have hxy : x = y := hinj B x y (Discrete.eq_of_hom k.fst.fst) (Discrete.eq_of_hom k.snd)
    subst hxy
    refine ⟨𝟙 _, ?_⟩
    have hk : k.snd = 𝟙 _ := Discrete.hom_eq
    have hw : k.fst.snd ≫ (σ x).hom =
        (σ x).hom ≫ (a.app ⟨B⟩).toFunctor.map k.snd := k.w
    have hk1 : k.fst.snd = 𝟙 _ := by
      rw [hk] at hw
      refine (cancel_mono (σ x).hom).mp (hw.trans ?_)
      refine (congrArg ((σ x).hom ≫ ·) ((a.app ⟨B⟩).toFunctor.map_id _)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    refine CategoricalPullback.hom_ext ?_ Discrete.hom_eq
    refine CategoricalPullback.hom_ext Discrete.hom_eq ?_
    refine Eq.trans ?_ hk1.symm
    exact congrArg CategoricalPullback.Hom.snd ((w.app ⟨B⟩).toFunctor.map_id _)
  · obtain ⟨q, hq1, hq2⟩ := hex B z.fst.fst.down.as z.snd.down.as
      ((Discrete.eq_of_hom z.fst.iso.hom).trans
        (Discrete.eq_of_hom ((Y.toBase.app ⟨B⟩).toFunctor.map z.iso.hom)))
    refine ⟨ULift.up (Discrete.mk q), ⟨?_⟩⟩
    let ζ : (ULift.up (Discrete.mk (q ≫ b)) : (schemeStack U).toSchPseudofunctor.obj ⟨B⟩) ≅
      z.snd := eqToIso (ULift.ext (Discrete.ext hq2))
    let β : ((w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).snd ≅ z.fst.snd :=
      (σ q ≪≫ (a.app ⟨B⟩).toFunctor.mapIso ζ) ≪≫ z.iso.symm
    let ε : (w.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q)) ≅ z.fst :=
      CategoricalPullback.mkIso (eqToIso (ULift.ext (Discrete.ext hq1))) β Discrete.hom_eq
    refine CategoricalPullback.mkIso ε ζ ?_
    have h : (((σ q).hom ≫ (a.app ⟨B⟩).toFunctor.map ζ.hom) ≫ z.iso.inv) ≫ z.iso.hom =
        (σ q).hom ≫ (a.app ⟨B⟩).toFunctor.map ζ.hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h

end HodgeAtoms.Stack
