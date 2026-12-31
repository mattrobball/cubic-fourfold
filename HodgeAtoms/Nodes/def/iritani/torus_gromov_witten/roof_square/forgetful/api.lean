module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.lift_restriction
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.lift_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import HodgeAtoms.Nodes.def.stack_layer.lift_strong_trans_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A compatible family of curve identifications induces the prescribed
comparison of the forgetful transformations. -/
theorem stableMapSliceForgetfulIso {S B Y Z₀ : Scheme.{0}}
    {p : Y ⟶ B} (b : B ⟶ S) {q : Z₀ ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor p n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor q n).ObjectProperty) [Q.IsClosedUnderMapObj] :
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    let K := (Over.map b).op.toPseudofunctor
    ∀ (α : A ⟶ K.comp D)
      (e : ∀ T (x : A.obj ⟨op T⟩),
        ((α.app ⟨op T⟩).toFunctor.obj x).obj.of.obj.curve ≅ x.obj.of.obj.curve),
      (∀ (T : Over B) {x y : A.obj ⟨op T⟩} (f : x ⟶ y),
        ((α.app ⟨op T⟩).toFunctor.map f).hom.iso.hom.hom.curve.hom ≫ (e T y).hom.hom =
          (e T x).hom.hom ≫ f.hom.iso.hom.hom.curve.hom) →
      (∀ {V T : Over B} (a : V ⟶ T) (x : A.obj ⟨op T⟩),
        ((α.naturality a.op.toLoc).hom.toNatTrans.app x).hom.iso.hom.hom.curve.hom ≫
            pullback.fst ((α.app ⟨op T⟩).toFunctor.obj x).obj.of.obj.curve.toBase a.left ≫
              (e T x).hom.hom =
          (e V ((A.map a.op.toLoc).toFunctor.obj x)).hom.hom ≫
            pullback.fst x.obj.of.obj.curve.toBase a.left) →
      ∃ z : liftStrongTrans.{1} α ≫ reindexLiftedRestriction b (forgetfulMorphismOn Q) ≅ forgetfulMorphismOn P,
        ∀ T (x : A.obj ⟨op T⟩),
        HEq ((z.hom.as.app ⟨op T⟩).toNatTrans.app x).hom.iso.hom.1.left.hom
          (yoneda.map (e T x).hom.hom) := by
  intro A D K α e hv hc
  let L := liftStrongTrans.{1} α
  let R := reindexLiftedRestriction b (forgetfulMorphismOn Q)
  let E (T : LocallyDiscrete (Over B)ᵒᵖ) (x : A.obj T) :
      ((L ≫ R).app T).toFunctor.obj x ≅ ((forgetfulMorphismOn P).app T).toFunctor.obj x :=
    ObjectProperty.isoMk _ (Core.isoMk
      ((MarkedCurveFamily.ofPointedFunctor _ n).mapIso (e T.as.unop x)))
  have nat (T : LocallyDiscrete (Over B)ᵒᵖ) {x y : (A.comp catULift.{1}).obj T} (f : x ⟶ y) :
      ((L ≫ R).app T).toFunctor.map f ≫ (E T y).hom =
        (E T x).hom ≫ ((forgetfulMorphismOn P).app T).toFunctor.map f := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply MarkedCurveFamily.hom_ext
    exact (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (hv T.as.unop f.down)).trans
      (yoneda.map_comp _ _))
  let I (T) : (L ≫ R).app T ≅ (forgetfulMorphismOn P).app T :=
    Cat.Hom.isoMk (NatIso.ofComponents (E T) (fun f => nat T f))
  refine ⟨Pseudofunctor.StrongTrans.isoMk I ?_, fun T x => HEq.rfl⟩
  intro T V f
  let a := f.as.unop
  apply Cat.Hom₂.ext
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  let m := (((L.naturality f).hom.toNatTrans.app x).down).hom.iso.hom.hom.curve
  have hm : m ≫ PointedPrestableFamily.pullbackMap a.left (e T.as.unop x).hom =
      (e V.as.unop ((A.map f).toFunctor.obj x)).hom := by
    apply PointedPrestableFamily.hom_ext
    apply pullback.hom_ext
    · change (m.hom ≫ (PointedPrestableFamily.pullbackMap a.left (e _ x).hom).hom) ≫ _ = _
      rw [Category.assoc, PointedPrestableFamily.pullbackMap_hom, pullback.map, pullback.lift_fst]
      unfold m L
      rw [liftStrongTrans_naturality_hom_down]
      exact hc a x
    · exact (PointedPrestableFamily.Hom.hom_comp_toBase _).trans
        (PointedPrestableFamily.Hom.hom_comp_toBase _).symm
  have h := ofPointedPullback_natural a.left (e T.as.unop x).hom
  let G := MarkedCurveFamily.ofPointedFunctor V.as.unop.left n
  symm
  exact (Category.assoc (G.map m) _ _).trans
    ((congrArg (G.map m ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((G.map_comp _ _).symm.trans (congrArg G.map hm)))))

end HodgeAtoms.Stack
