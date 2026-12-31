module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match.api
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)


set_option quotPrecheck false
local notation "rep(" J "," B ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj B)

private theorem markedSlicePointEval {A : Type (u+1)} [SmallCategory A]
    {L : GrothendieckTopology A} {X : Sheaf L (Type (u+1))} {B : A} (x : X.obj.obj (op B)) :
    (((sheafificationAdjunction L (Type (u+1))).homEquiv _ _).symm
      (yonedaEquiv.symm x)).hom.app (op B) ((toSheafify L (yoneda.obj B)).app (op B) (𝟙 B)) = x := by
  have h := (Equiv.apply_symm_apply ((sheafificationAdjunction L (Type (u+1))).homEquiv
    (yoneda.obj B) X) (yonedaEquiv.symm x))
  have hh := (congrArg (fun f => yonedaEquiv f) h).trans (yonedaEquiv.apply_symm_apply x)
  rw [Adjunction.homEquiv_unit, yonedaEquiv_comp] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem markedSliceProjection (B : Over U) :
    ((sheafificationAdjunction (J.over U) (Type (u+1))).homEquiv _ _).symm
      (yonedaEquiv.symm (sliceIdentityPoint R U rEt eEt B)) =
      chartSliceYonedaProjection J B ≫ eEt.inv.app rep(J,B.left) := by
  apply (cancel_mono (eEt.hom.app rep(J,B.left))).mp
  rw [Category.assoc, eEt.inv_hom_id_app, Category.comp_id]
  apply ((sheafificationAdjunction (J.over U) (Type (u+1))).homEquiv _ _).injective
  apply yonedaEquiv.injective
  rw [Adjunction.homEquiv_unit, yonedaEquiv_comp, Adjunction.homEquiv_unit, yonedaEquiv_comp]
  refine Eq.trans ?_ (chartSliceYonedaProjection_eval J B).symm
  exact (congrArg (fun x => (eEt.hom.app rep(J,B.left)).hom.app (op B) x)
    (markedSlicePointEval (sliceIdentityPoint R U rEt eEt B))).trans
      (sliceIdentityPoint_spec R U rEt eEt B)

set_option backward.isDefEq.respectTransparency false in
/-- A compatible point on each test of a chart determines the image of its tautological section. -/
@[blueprint "HodgeAtoms.Stack.markedSliceSectionImage"]
theorem markedSliceSectionImage (B : Over U)
    (P : (v.geometric.L.obj rep(J,U)).obj.obj (op V))
    (hp : ∀ W : Over V, ∃ (p : (v.geometric.L.obj rep(J,B.left)).obj.obj (op W.left))
        (q : (vSlice.geometric.L.obj rep(J.over U,B)).obj.obj (op W)),
      (v.geometric.L.map ((presheafToSheaf J (Type (u+1))).map (yoneda.map B.hom))).hom.app (op W.left) p =
        (v.geometric.L.obj rep(J,U)).obj.map W.hom.op P ∧
      ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl (B := B) (W := W) p q)
    (t : ⊤_ (Sheaf (J.over U) (Type (u+1))) ⟶ (J.overPullback (Type (u+1)) U).obj rep(J,U))
    (ht : ∀ (A : Over U) x, t.hom.app (op A) x =
      ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj U)).app (op A.left) A.hom)
    (W : Over V) (x : (vSlice.geometric.L.obj (⊤_ _)).obj.obj (op W)) :
    (vSlice.geometric.L.map (t ≫ eEt.inv.app rep(J,U)) ≫
      square.toGeometricIso.alpha.hom.app rep(J,U) ≫ eFl.hom.app (v.geometric.L.obj rep(J,U))).hom.app
        (op W) x = (v.geometric.L.obj rep(J,U)).obj.map W.hom.op P := by
  obtain ⟨p,q,hp',h⟩ := hp W
  have hm := (chartPointsMatch_iff U V R T v rEt rFl vSlice square eEt eFl
    (B := B) (W := W) p q).mp h
  rw [markedSliceProjection U R rEt eEt B] at hm
  let k := (presheafToSheaf J (Type (u+1))).map (yoneda.map B.hom)
  let l := ((sheafificationAdjunction K (Type (u+1))).homEquiv _ _).symm (yonedaEquiv.symm p)
  have hT : PreservesFiniteLimits vSlice.geometric.L := vSlice.geometric.preservesFiniteLimits
  have hterm := isLimitOfHasTerminalOfPreservesLimit vSlice.geometric.L
  have he : x = (vSlice.geometric.L.map (terminal.from rep(J.over U,B))).hom.app (op W) q := by
    let E := ((sheafificationAdjunction (K.over V) (Type (u+1))).homEquiv (yoneda.obj W)
      (vSlice.geometric.L.obj (⊤_ _))).trans yonedaEquiv
    exact E.symm.injective (hterm.hom_ext _ _)
  have hw : terminal.from rep(J.over U,B) ≫ t ≫ eEt.inv.app rep(J,U) =
      (chartSliceYonedaProjection J B ≫ eEt.inv.app rep(J,B.left)) ≫ rEt.geometric.L.map k := by
    rw [Category.assoc, ← eEt.inv.naturality, ← Category.assoc (chartSliceYonedaProjection J B),
      (chartSliceYonedaProjection_isPullback J B t ht).w, Category.assoc]
  have hn : rFl.geometric.L.map l ≫ rFl.geometric.L.map (v.geometric.L.map k) ≫
      eFl.hom.app (v.geometric.L.obj rep(J,U)) =
      eFl.hom.app rep(K,W.left) ≫ (K.overPullback (Type (u+1)) V).map l ≫
        (K.overPullback (Type (u+1)) V).map (v.geometric.L.map k) := by
    rw [eFl.hom.naturality, ← Category.assoc, eFl.hom.naturality, Category.assoc]
  rw [he, ← hp']
  let y := sliceIdentityPoint T V rFl eFl W
  have hnat : vSlice.geometric.L.map (rEt.geometric.L.map k) ≫
      square.toGeometricIso.alpha.hom.app rep(J,U) =
      square.toGeometricIso.alpha.hom.app rep(J,B.left) ≫ rFl.geometric.L.map (v.geometric.L.map k) :=
    square.toGeometricIso.alpha.hom.naturality k
  let b := eFl.hom.app (v.geometric.L.obj rep(J,U))
  change (vSlice.geometric.L.map (terminal.from rep(J.over U,B)) ≫
    vSlice.geometric.L.map (t ≫ eEt.inv.app rep(J,U)) ≫
    square.toGeometricIso.alpha.hom.app rep(J,U) ≫ b).hom.app (op W) q = _
  rw [← Category.assoc, ← Functor.map_comp, hw, Functor.map_comp, Category.assoc,
    ← Category.assoc (vSlice.geometric.L.map (rEt.geometric.L.map k)), hnat, Category.assoc]
  refine (congrArg (fun z => (rFl.geometric.L.map (v.geometric.L.map k) ≫ b).hom.app (op W) z) hm).trans ?_
  change (rFl.geometric.L.map l ≫ rFl.geometric.L.map (v.geometric.L.map k) ≫
    eFl.hom.app (v.geometric.L.obj rep(J,U))).hom.app (op W) y = _
  rw [hn]
  exact congrArg (fun z => (v.geometric.L.map k).hom.app (op W.left) z)
    ((congrArg (fun z => l.hom.app (op W.left) z)
      (sliceIdentityPoint_spec T V rFl eFl W)).trans (markedSlicePointEval p))

end HodgeAtoms.Stack
