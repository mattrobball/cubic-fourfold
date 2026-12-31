module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasSquare
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory AlgebraicGeometry Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
set_option backward.isDefEq.respectTransparency false in
/-- A change of embedding charts gives a square of presentations once its ambient map
is lifted and the first chart uses the Cartesian lift of the closed immersion. -/
theorem chartChangePresentationSquare {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (mc : ∀ {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y),
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from schemeStackMap (f ≫ g)) ≅ schemeStackMap f ≫ schemeStackMap g)
    (u v : RelativeConeEmbeddingChart p) (k : NormalSheafChartChange p mc v u)
    (A : RelativeDmCotangentPresentation u.toTarget)
    (B : RelativeDmCotangentPresentation (u.toSource.vcomp p))
    (C : RelativeDmCotangentPresentation v.toTarget)
    (D : RelativeDmCotangentPresentation (v.toSource.vcomp p)) :
    let b := 𝟙 S.toSchPseudofunctor
    let m {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := schemeStackMap f
    let a := k.ambient
    let ei := u.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack u.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (u.toSource.vcomp p)).symm
    let ej := v.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    let eg := a.overTarget ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.P).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) v.toTarget).symm
    let eh := (Bicategory.associator (B := SchPseudofunctor.{0}) (m a.chartMap) u.toSource p).symm ≪≫
      whiskerRightIso k.sourceCell.symm p ≪≫ (Bicategory.rightUnitor (a := (schemeStack v.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (v.toSource.vcomp p)).symm
    ∀ (I : RelativeDmCotangentPresentationMap A B (m u.i) b ei)
      (J : RelativeDmCotangentPresentationMap C D (m v.i) b ej)
      (G : RelativeDmCotangentPresentationMap A C (m a.ambientMap) b eg),
    IsIso I.baseMap →
    IsTwoCartesian B.source.map (m I.sourceMap) (m u.i) A.source.map →
    ∃ H : RelativeDmCotangentPresentationMap B D (m a.chartMap) b eh,
      H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap ∧
      H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap ∧
      ∀ hS : IsAlgebraicStack S,
      let idS := 𝟙 S.toSchPseudofunctor
      let hs := stackIdentity_isRepresentable S
      relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) B.base D.base H.baseMap H.baseComm ≫
        relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) A.base B.base I.baseMap I.baseComm =
      relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) C.base D.base J.baseMap J.baseComm ≫
        relativeCechSquareSourceMap hS hS idS idS hs hs idS idS (unitCell idS) A.base C.base G.baseMap G.baseComm := by
  intro b m a ei ej eg eh I J G hI hc
  let r := (mc v.i a.ambientMap).symm ≪≫ eqToIso (congrArg m a.commutingSquare) ≪≫ mc a.chartMap u.i
  refine cartesianPresentationSquare u.i v.i (m a.ambientMap) (m a.chartMap) eh I J G r.symm ?_ hc
  intro W t
  let x := (ev W (m v.i)).obj t
  let y := (ev W (m a.chartMap)).obj t
  let g := (cell W a.overTarget).app x
  let q := (ev W u.toTarget).mapIso ((cell W r).app t)
  let i := (cell W u.overTarget).app y
  let j := (cell W v.overTarget).app t
  let s := (ev W p).mapIso ((cell W k.sourceCell).app t)
  have hj : j.hom = g.inv ≫ 𝟙 _ ≫ q.hom ≫ 𝟙 _ ≫ i.hom ≫ 𝟙 _ ≫ s.inv := by
    have co := congrArg (fun (e : _ ≅ _) => (e.hom.as.app ⟨W⟩).toNatTrans.app t) k.coherent
    simp only [j, g, q, i, s, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      Pseudofunctor.StrongTrans.isoApp_hom]
    exact co
  have e : (i.hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ s.inv ≫ 𝟙 _ = q.inv ≫ (g.hom ≫ 𝟙 _) ≫ j.hom ≫ 𝟙 _ := by
    rw [hj]
    simp only [Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc]
  simpa only [j, g, q, i, s, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_inv,
    Pseudofunctor.StrongTrans.isoApp_hom] using! e
end HodgeAtoms.Stack.CotangentLocal
