module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local irreducible] sliceExtension
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the absolute target on a point presented by a slice map,
a section, and the given gluing square. -/
theorem forgettingEvaluationAtPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
      let S := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M := (degreeStableMapProperty Y n β).fullsubcategory
      let B := prestableCurveStack n S
      let C := (universalPrestableCurve.{0} n).over S
      let A := (Over.forget S).op.toPseudofunctor
      ∀ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨T⟩))
        (hBS : B.IsStack (Scheme.fppfTopology.over S))
        (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨T⟩))
        (hCS : C.IsStack (Scheme.fppfTopology.over S))
        (p : sliceExtension M ⟶ sliceExtension B)
        (q : sliceExtension C ⟶ sliceExtension B)
        (iM : M ⟶ A.comp (sliceExtension M))
        (iB : B ⟶ A.comp (sliceExtension B)) (iC : C ⟶ A.comp (sliceExtension C))
        (p₀ : M ⟶ B)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism Y n β)
        (ip : iM ≫ A.whiskerLeft p ≅ p₀ ≫ iB)
        (iq : iC ≫ A.whiskerLeft q ≅ (universalPrestableCurve.{0} n).projectionOver S ≫ iB),
        let B' := StackOver.ofSlice B hBG hBS
        let C' := StackOver.ofSlice C hCG hCS
        let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B'.X := p
        let qC : StackInGroupoids.Hom C'.X B'.X := q
          let U := (tautologicalCurve Y n β).1
          let V := TauCeti.Stack.twoFiberProduct p q
          let fst := TauCeti.Stack.twoFiberProduct.fst p q
          let snd := TauCeti.Stack.twoFiberProduct.snd p q
          let r := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
            (degreeForgetfulMorphism Y n β)
            (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
              markedCurveStackLiftToFamilies n S)
          ∀ (iU : U ⟶ A.comp (sliceExtension U)) (E : sliceExtension U ⟶ V.comp catULift.{1})
            (eπ : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} fst)).app T ≅
              ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
            (ep : ∀ T, (iU ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} snd)).app T ≅
              (r ≫ liftStrongTrans.{1} iC).app T),
            (∀ (T : Over S) (x : U.obj ⟨op T⟩),
                      let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
                      let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
                      let y : V.obj b := (E.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
                      ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (((universalPrestableCurve.{0} n).projectionOver S).app t).toFunctor.obj x.snd,
                        ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
                          (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
                        ((twoFibreProductComm p q).hom.as.app b).toNatTrans.app y ≫
                            (q.app b).toFunctor.map ((ep t).hom.toNatTrans.app x).down ≫
                            (iq.hom.as.app t).toNatTrans.app x.snd =
                          (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
                            (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom) →
            ∀ (F : StackInGroupoids.Hom (twoFibreProductStack pM qC) (schemeStack Y.scheme)),
            IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β pM qC iU E F →
            ∀ (T : Over S),
              let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
              let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
              ∀ (z : V.obj t) (u : M.obj s) (o : C.obj s)
                (m : (p₀.app s).toFunctor.obj u ≅
                  (((universalPrestableCurve.{0} n).projectionOver S).app s).toFunctor.obj o)
                (l : z.fst ≅ (iM.app s).toFunctor.obj u)
                (b : z.snd ≅ (iC.app s).toFunctor.obj o),
                (p.app t).toFunctor.map l.hom ≫ (ip.hom.as.app s).toNatTrans.app u ≫
                  (iB.app s).toFunctor.map m.hom =
                  z.iso.hom ≫ (q.app t).toFunctor.map b.hom ≫ (iq.hom.as.app s).toNatTrans.app o →
                yoneda.map (((F.app t).toFunctor.obj z).down.as) =
                  o.val.section_.hom ≫ (MarkedCurveSections.familyHom m.inv).left.hom ≫
                    ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom.1.left.hom ≫
                    yoneda.map (u.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) := by
  intro S M B C A hBG hBS hCG hCS p q iM iB iC p₀ mp ip iq B' C' pM qC U V fst snd r
    iU E eπ ep cell F hon T s t z u o m l b hz
  let L := ((markedCurveStackLiftToFamilies n S).app s).toFunctor
  let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp s)).app u
  let x : U.obj s := ⟨u, o, j.symm ≪≫ L.mapIso (ULiftHom.up.mapIso m)⟩
  have hm : L.map (ULiftHom.up.map m.hom) =
      (mp.hom.as.app s).toNatTrans.app x.fst ≫ x.iso.hom := by
    change _ = (mp.hom.as.app s).toNatTrans.app u ≫ j.inv ≫ L.map (ULiftHom.up.map m.hom)
    have hj : j.hom = (mp.hom.as.app s).toNatTrans.app u := by
      simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [← hj, Iso.hom_inv_id_assoc]
  obtain ⟨m', h₁, h₂⟩ := cell T x
  have hfaith := markedCurveStackLiftToFamilies_faithful n S s
  have hm' : m' = m := by
    apply Iso.ext
    have : L.Faithful := hfaith
    exact congrArg ULift.down (L.map_injective (h₁.trans hm.symm))
  rw [hm'] at h₂
  let y : V.obj t := (E.app t).toFunctor.obj ((iU.app s).toFunctor.obj x)
  let l' : y.fst ≅ (iM.app s).toFunctor.obj u :=
    (ULiftHom.down : ULiftHom.{1} ((sliceExtension M).obj t) ⥤ _).mapIso
      ((Cat.Hom.toNatIso (eπ s)).app x)
  let b' : y.snd ≅ (iC.app s).toFunctor.obj o :=
    (ULiftHom.down : ULiftHom.{1} ((sliceExtension C).obj t) ⥤ _).mapIso
      ((Cat.Hom.toNatIso (ep s)).app x)
  have hy : y.iso.hom ≫ (q.app t).toFunctor.map b'.hom ≫ (iq.hom.as.app s).toNatTrans.app o =
      (p.app t).toFunctor.map l'.hom ≫ (ip.hom.as.app s).toNatTrans.app u ≫
        (iB.app s).toFunctor.map m.hom := h₂
  have aux {A B D : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} D]
      {P : A ⥤ D} {Q : B ⥤ D} (z y : CategoricalPullback P Q) {a : A} {b : B} {d : D}
      (l : z.fst ≅ a) (r : z.snd ≅ b) (l' : y.fst ≅ a) (r' : y.snd ≅ b)
      (i : P.obj a ⟶ d) (j : Q.obj b ≅ d)
      (hz : P.map l.hom ≫ i = z.iso.hom ≫ Q.map r.hom ≫ j.hom)
      (hy : y.iso.hom ≫ Q.map r'.hom ≫ j.hom = P.map l'.hom ≫ i) :
      Nonempty (z ≅ y) := by
    refine ⟨CategoricalPullback.mkIso (l ≪≫ l'.symm) (r ≪≫ r'.symm) ?_⟩
    apply (cancel_mono (Q.map r'.hom ≫ j.hom)).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
    rw [hy, ← Category.assoc (P.map l'.inv), ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, hz, ← Category.assoc (Q.map r'.inv),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  let j' := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq s)).app o
  have hj' : j'.hom = (iq.hom.as.app s).toNatTrans.app o := by
    simp only [j', Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  obtain ⟨w⟩ := aux (P := (p.app t).toFunctor) (Q := (q.app t).toFunctor) z y l b l' b'
    ((ip.hom.as.app s).toNatTrans.app u ≫ (iB.app s).toFunctor.map m.hom) j'
    (by rw [hj']; exact hz) (by rw [hj']; exact hy)
  have hval := (schemeStack_point_eq_of_iso (X := twoFibreProductStack pM qC) F w).trans
    (onComparison_point_eq Y n β pM qC iU E F hon s x)
  have := degreeStableMapProperty_isClosed Y n β
  have hh := universalTarget_point_eq_smallCurveMap_of_hCell Y n β p₀ mp T.hom x m hm
  have he := hval.trans hh
  rw [smallCurveMap_def] at he
  erw [he]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, yoneda_map_app]
  exact Category.id_comp (show T.left ⟶ Y.scheme from
    (o.val.section_.hom ≫ (MarkedCurveSections.familyHom m.inv).left.hom ≫
      ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom.1.left.hom ≫
      yoneda.map (u.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom)).app (op T.left) (𝟙 T.left))

end HodgeAtoms.Stack
