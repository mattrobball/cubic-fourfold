module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_chart_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open MarkedCurveSections TauCeti.Stack.twoFiberProduct
attribute [local irreducible] sliceExtension
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- In the section coordinates on a common scheme chart, the map on represented
points is precisely the family contraction. -/
theorem forgettingChartContraction (S : Scheme.{0}) (n : ℕ) :
    let abs := (Over.forget S).op.toPseudofunctor
    let F := (universalPrestableCurve.{0} (n+1)).over S
    let G := (universalPrestableCurve.{0} n).over S
    let B := prestableCurveStack n S
    let B' := prestableCurveStack (n+1) S
    let c := (universalPrestableCurve.{0} n).projectionOver S
    let c' := (universalPrestableCurve.{0} (n+1)).projectionOver S
    ∀ (q : sliceExtension G ⟶ sliceExtension B) (q' : sliceExtension F ⟶ sliceExtension B')
      (i : sliceExtension G ⟶ sliceExtension B')
      (a : G ⟶ B')
      (iC : G ⟶ abs.comp (sliceExtension G)) (iC' : F ⟶ abs.comp (sliceExtension F))
      (iB : B ⟶ abs.comp (sliceExtension B)) (iB' : B' ⟶ abs.comp (sliceExtension B'))
      (b : sliceExtension B ⟶ markedCurveStack n)
      (_ib : iB ≫ abs.whiskerLeft b ≅ 𝟙 B)
      (b' : sliceExtension B' ⟶ markedCurveStack (n+1))
      (_ib' : iB' ≫ abs.whiskerLeft b' ≅ 𝟙 B')
      (iq : iC ≫ abs.whiskerLeft q ≅ c ≫ iB)
      (iq' : iC' ≫ abs.whiskerLeft q' ≅ c' ≫ iB')
      (ai : iC ≫ abs.whiskerLeft i ≅ a ≫ iB'),
    IsSliceInclusion.{1,0,0,1} G iC →
    IsSliceInclusion.{1,0,0,1} F iC' → IsSliceInclusion.{1,0,0,1} B iB →
    IsSliceInclusion.{1,0,0,1} B' iB' →
    ∀ contract : ∀ (T : Over S) (x : G.obj ⟨op T⟩),
        (familyOf ((a.app ⟨op T⟩).toFunctor.obj x)).space ⟶ (familyOf x.obj).space,
      (∀ (T U : Over S) (f : U ⟶ T) (x : G.obj ⟨op T⟩),
        let z := (G.map f.op.toLoc).toFunctor.obj x
        let l := (a.naturality f.op.toLoc).inv.toNatTrans.app x
        (familyHom l).left.hom ≫ (contract U z).left.hom ≫
            pullback.fst (familyOf x.obj).space.hom.hom (yoneda.map f.left) =
          pullback.fst (familyOf ((a.app ⟨op T⟩).toFunctor.obj x)).space.hom.hom (yoneda.map f.left) ≫
            (contract T x).left.hom) →
    ∀ (R : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q)
      (π : R ≫ fst q q ≅ snd q' i),
      (∀ (T : Over S) (o : G.obj ⟨op T⟩),
        let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        ∀ (z : (TauCeti.Stack.twoFiberProduct q' i).obj t) (b₀ : z.snd ≅ (iC.app s).toFunctor.obj o),
        let w := (R.app t).toFunctor.obj z
        ∃ (u : F.obj s) (ε : u.obj ≅ (a.app s).toFunctor.obj o)
          (l : z.fst ≅ (iC'.app s).toFunctor.obj u),
          (q'.app t).toFunctor.map l.hom ≫ (iq'.hom.as.app s).toNatTrans.app u ≫
            (iB'.app s).toFunctor.map ε.hom =
            z.iso.hom ≫ (i.app t).toFunctor.map b₀.hom ≫ (ai.hom.as.app s).toNatTrans.app o ∧
          ∃ (A : (TauCeti.Stack.twoFiberProduct c c).obj s) (ho : A.fst = o)
            (k : w.snd ≅ (iC.app s).toFunctor.obj A.snd),
            A.snd.obj = o.obj ∧ HEq A.iso (Iso.refl o.obj) ∧
            HEq A.snd.val.section_
              (((sections (n+1) T.left).map ε.hom u.val).section_ ≫ (contract T o).left) ∧
            (q.app t).toFunctor.map ((π.hom.as.app t).toNatTrans.app z ≫
              b₀.hom ≫ eqToHom (congrArg (iC.app s).toFunctor.obj ho.symm)) ≫
              (iq.hom.as.app s).toNatTrans.app A.fst ≫ (iB.app s).toFunctor.map A.iso.hom =
              w.iso.hom ≫ (q.app t).toFunctor.map k.hom ≫ (iq.hom.as.app s).toNatTrans.app A.snd) →
    ∀ (T : Over S) (H : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension G)
      (x : G.obj ⟨op T⟩)
      (_σ : (H.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩ ≅ (iC.app ⟨op T⟩).toFunctor.obj x)
      (L : SpaceRep q (H ≫ q)) (L' : SpaceRep q' (H ≫ i)),
    let X := familyOf x.obj
    let X' := familyOf ((a.app ⟨op T⟩).toFunctor.obj x)
    ∃ (e : L.space ≅ X.space.left.obj) (e' : L'.space ≅ X'.space.left.obj),
      e.hom ≫ X.space.hom.hom = L.toBase ∧ e'.hom ≫ X'.space.hom.hom = L'.toBase ∧
      ∀ (W : Scheme.{0}),
        let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        ∀ (z : (TauCeti.Stack.twoFiberProduct q' i).obj t)
          (v : (schemeStack T.left).toSchPseudofunctor.obj t)
          (δ : z.snd ≅ (H.app t).toFunctor.obj v),
          let w := (R.app t).toFunctor.obj z
          let πz := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp π t)).app z
          (contract T x).left.hom.app (op W) (e'.hom.app (op W)
            (L'.pointOf ⟨z.fst, v, z.iso ≪≫ (i.app t).toFunctor.mapIso δ⟩)) =
          e.hom.app (op W) (L.pointOf ⟨w.snd, v, w.iso.symm ≪≫
            (q.app t).toFunctor.mapIso (πz ≪≫ δ)⟩) := by
  intro abs F G B B' c c' q q' i a iC iC' iB iB' b ib b' ib' iq iq' ai hiC hiC' hiB hiB'
    contract hp R π action T H x σ L L' X X'
  refine (forgettingChartPointValue iC iB q b ib iq hiC hiB c iC q iq T H x σ L).elim fun e h => h.elim fun he ev => ?_
  refine (forgettingChartPointValue iC' iB' q' b' ib' iq' hiC' hiB' a iC i ai T H x σ L').elim fun e' h => h.elim fun he' ev' => ?_
  refine ⟨e, e', he, he', ?_⟩
  intro W t z v δ w πz
  let U : Over S := Over.mk (v.down.as ≫ T.hom)
  let f : U ⟶ T := Over.homMk v.down.as rfl
  let s := (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)
  let o := (G.map f.op.toLoc).toFunctor.obj x
  have hw : ((schemeStack T.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
      ⟨⟨𝟙 T.left⟩⟩ = v := by
    exact ULift.ext (Discrete.ext (Category.comp_id v.down.as))
  let τ := (H.app t).toFunctor.mapIso (eqToIso hw.symm) ≪≫
    (Cat.Hom.toNatIso (H.naturality f.left.op.toLoc)).app ⟨⟨𝟙 T.left⟩⟩ ≪≫
    ((sliceExtension G).map f.left.op.toLoc).toFunctor.mapIso σ ≪≫
    ((Cat.Hom.toNatIso (iC.naturality f.op.toLoc)).app x).symm
  let b₀ := δ ≪≫ τ
  refine (action U o z b₀).elim fun u h => h.elim fun ε h => h.elim fun l h =>
    h.elim fun hn h => h.elim fun A h => h.elim fun ho h => h.elim fun k h =>
    h.elim fun hobj h => h.elim fun hA h => h.elim fun hs hk => ?_
  have hn' := ev' U f ⟨z.fst, v, z.iso ≪≫ (i.app t).toFunctor.mapIso δ⟩ rfl hw u l ε
    (by
      refine hn.trans ?_
      change z.iso.hom ≫ (i.app t).toFunctor.map (δ.hom ≫ τ.hom) ≫ (ai.hom.as.app s).toNatTrans.app o =
        (z.iso.hom ≫ (i.app t).toFunctor.map δ.hom) ≫ (i.app t).toFunctor.map τ.hom ≫ (ai.hom.as.app s).toNatTrans.app o
      erw [(i.app t).toFunctor.map_comp, Category.assoc, Category.assoc])
  let Q := (q.app t).toFunctor
  let C := (iC.app s).toFunctor
  let J := (iB.app s).toFunctor
  have ht (y : G.obj s) (Z : B.obj s) (j : (c.app s).toFunctor.obj y ≅ Z)
      (hy : y = o) (hZ : Z = o.obj) (hj : HEq j (Iso.refl o.obj)) :
      Q.map (eqToHom (congrArg C.obj hy.symm)) ≫
        (iq.hom.as.app s).toNatTrans.app y ≫ J.map j.hom =
        (iq.hom.as.app s).toNatTrans.app o ≫ J.map (eqToHom hZ.symm) := by
    subst y Z
    rw [eq_of_heq hj]
    erw [eqToHom_refl, Q.map_id, Category.id_comp]
    rfl
  have hπ : πz.hom = (π.hom.as.app t).toNatTrans.app z := by
    simp only [πz, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have ho' := ev U f ⟨w.snd, v, w.iso.symm ≪≫ Q.mapIso (πz ≪≫ δ)⟩ rfl hw A.snd k (eqToIso hobj)
    (by
      have ht₀ := ht A.fst A.snd.obj A.iso ho hobj hA
      erw [← hπ, Q.map_comp, Q.map_comp b₀.hom, Category.assoc, Category.assoc, ht₀] at hk
      change Q.map k.hom ≫ (iq.hom.as.app s).toNatTrans.app A.snd ≫ J.map (eqToHom hobj) =
        (w.iso.inv ≫ Q.map (πz.hom ≫ δ.hom)) ≫ Q.map τ.hom ≫ (iq.hom.as.app s).toNatTrans.app o
      erw [Category.assoc, Iso.eq_inv_comp]
      change Q.map πz.hom ≫ Q.map (δ.hom ≫ τ.hom) ≫ (iq.hom.as.app s).toNatTrans.app o ≫ J.map (eqToHom hobj.symm) = _ at hk
      erw [Q.map_comp (πz.hom), Category.assoc, ← Q.map_comp_assoc δ.hom,
        ← Category.assoc (Q.map k.hom), ← Category.assoc w.iso.hom, ← hk]
      simp only [Category.assoc]
      erw [← J.map_comp, eqToHom_trans, eqToHom_refl, J.map_id, Category.comp_id])
  have hc : (familyHom ((c.naturality f.op.toLoc).hom.toNatTrans.app x)).left.hom =
      𝟙 (familyOf o.obj).space.left.obj := familyHom_id_left_hom_aux o.obj
  have hsec (Z : Family n W) (v₀ : _ ⟶ (familyOf Z).space.left) (hZ : Z = o.obj)
      (hh : HEq v₀ (((sections (n+1) W).map ε.hom u.val).section_ ≫ (contract U o).left)) :
      v₀.hom ≫ (familyHom (eqToHom hZ)).left.hom =
        u.val.section_.hom ≫ (familyHom ε.hom).left.hom ≫ (contract U o).left.hom := by
    subst Z
    erw [eq_of_heq hh, eqToHom_refl, familyHom_id_left_hom_aux, Category.comp_id]
  let α := (Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app x
  have hi : (familyHom ((a.naturality f.op.toLoc).hom.toNatTrans.app x)).left.hom ≫
      (familyHom ((a.naturality f.op.toLoc).inv.toNatTrans.app x)).left.hom = 𝟙 _ := by
    have hα : α.hom = (a.naturality f.op.toLoc).hom.toNatTrans.app x := by
      simp only [α, Iso.app_hom, Cat.Hom.toNatIso_hom]
    have hβ : α.inv = (a.naturality f.op.toLoc).inv.toNatTrans.app x := by
      simp only [α, Iso.app_inv, Cat.Hom.toNatIso_inv]
    erw [← hα, ← hβ, ← familyHom_comp_left_hom, α.hom_inv_id, familyHom_id_left_hom_aux]
  erw [hn', ho', hc, Category.id_comp, eqToIso.hom, ← Category.assoc A.snd.val.section_.hom,
    hsec A.snd.obj A.snd.val.section_ hobj hs]
  have hp₀ := hp T U f x
  have hh := congrArg (fun g => (familyHom ((a.naturality f.op.toLoc).hom.toNatTrans.app x)).left.hom ≫ g) hp₀
  erw [← Category.assoc, hi, Category.id_comp] at hh
  have hfinal := congrArg (fun g => u.val.section_.hom ≫ (familyHom ε.hom).left.hom ≫ g) hh.symm
  simp only [Category.assoc] at hfinal ⊢
  exact congrArg (fun g => g.app (op W) (𝟙 W)) hfinal

end HodgeAtoms.Stack
