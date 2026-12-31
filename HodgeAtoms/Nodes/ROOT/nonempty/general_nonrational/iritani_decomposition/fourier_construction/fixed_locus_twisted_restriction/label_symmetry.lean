module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A fixing arrow over a label is a pointed automorphism on the source.
The target label is inverted since the arrow goes to the translated map. -/
theorem bigJFixed_label_symmetry {S Y : Scheme.{0}} {sY : Y ⟶ S}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction sY G)
    {n : ℕ} (U : Over S) (g : G.obj (op U)) (ξ : MarkedMapObject sY U.hom n)
    (a : ξ ⟶ (markedMapPostcompAct A n U g).obj ((markedMapPull sY n (𝟙 U)).obj ξ)) :
    ∃ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act U g⁻¹).hom ∧
      φ.hom.hom = a.iso.hom.hom.curve.hom ≫ pullback.fst ξ.of.obj.curve.toBase (𝟙 U.left) := by
  let e := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso a.iso
  let φ : ξ.of.obj.curve ≅ ξ.of.obj.curve := e ≪≫ ξ.of.obj.curve.pullbackIdIso
  let f : ξ.of.obj.curve ⟶ ξ.of.obj.curve.pullback (𝟙 U.left) := a.iso.hom.hom.curve
  let j : ξ.of.obj.curve.total ⟶ pullback ξ.of.obj.curve.toBase (𝟙 U.left) := f.hom
  have hc : φ.hom.hom =
      j ≫ pullback.fst ξ.of.obj.curve.toBase (𝟙 U.left) := by
    change (f ≫ ξ.of.obj.curve.pullbackIdIso.hom).hom = _
    exact (PointedPrestableFamily.comp_hom f ξ.of.obj.curve.pullbackIdIso.hom).trans
      (congrArg (j ≫ ·) (PointedPrestableFamily.pullbackIdIso_hom_hom ξ.of.obj.curve))
  refine ⟨φ,?_,hc⟩
  have hpb : pullback.fst ξ.of.obj.curve.toBase (𝟙 U.left) ≫ ξ.of.obj.map =
      ((markedMapPull sY n (𝟙 U)).obj ξ).of.obj.map := by
    have h := ((markedMapPullId sY n U).hom.app ξ).iso.hom.hom.hom_comp_map
    have he : ((markedMapPullId sY n U).hom.app ξ).iso.hom.hom.curve =
        ξ.of.obj.curve.pullbackIdIso.hom := by
      simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    rw [he, PointedPrestableFamily.pullbackIdIso_hom_hom] at h
    exact h
  have ha : j ≫
      ((markedMapPull sY n (𝟙 U)).obj ξ).of.obj.map ≫ (A.act U g).hom = ξ.of.obj.map :=
    a.iso.hom.hom.hom_comp_map
  rw [hc,Category.assoc,hpb]
  apply (cancel_mono (A.act U g).hom).mp
  refine ((Category.assoc j _ _).trans ha).trans ?_
  rw [Category.assoc, ← A.act_mul, mul_inv_cancel, A.act_one, Category.comp_id]

end HodgeAtoms
