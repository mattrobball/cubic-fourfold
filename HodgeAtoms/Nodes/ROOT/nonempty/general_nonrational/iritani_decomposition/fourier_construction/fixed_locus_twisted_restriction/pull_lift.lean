module
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pull a pointed symmetry intertwining a target label back to an
arbitrary test, keeping its comparison with the full family. -/
theorem bigJFixed_pull_lift {S Y : Scheme.{0}} {f : Y ⟶ S}
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{0}} (A : TargetPresheafAction f G)
    {U V : Over S} {n : ℕ} (F : MarkedMapObject f U.hom n)
    (s : V ⟶ U) (g : G.obj (op U)) (e : F.of.obj.curve ≅ F.of.obj.curve)
    (he : e.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫ (A.act U g).hom) :
    let ξ := (markedMapPull f n s).obj F
    let j := pullback.fst F.of.obj.curve.toBase s.left
    ∃ d : ξ.of.obj.curve ≅ ξ.of.obj.curve, d.hom.hom ≫ j = j ≫ e.hom.hom ∧
      d.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act V (G.map s.op g)).hom := by
  intro ξ j
  let d := (PointedPrestableFamily.pullbackFunctor s.left).mapIso e
  have hd : d.hom.hom ≫ j = j ≫ e.hom.hom := by
    dsimp only [d,j,CategoryTheory.Functor.mapIso_hom]
    erw [PointedPrestableFamily.pullbackFunctor_map,PointedPrestableFamily.pullbackMap_hom,pullback.lift_fst]
  refine ⟨d,hd,?_⟩
  let p := pullback.map (pullback.snd f U.hom) s.left f V.hom
    (pullback.fst f U.hom) (𝟙 V.left) U.hom (by simp [pullback.condition]) (by simp)
  let m := (F.of.obj.pullback s.left).map
  let a := pullback.map (pullback.snd f U.hom) s.left (pullback.snd f U.hom) s.left
    (A.act U g).hom (𝟙 V.left) (𝟙 U.left) (by simp [A.act_snd]) (by simp)
  have ha : a ≫ p = p ≫ (A.act V (G.map s.op g)).hom := A.act_pullback s g
  have hm : m ≫ pullback.fst _ _ = j ≫ F.of.obj.map := by
    simp [m,j]
  change d.hom.hom ≫ m ≫ p = (m ≫ p) ≫ _
  rw [Category.assoc,← ha,← Category.assoc,← Category.assoc]
  apply congrArg (· ≫ p)
  apply pullback.hom_ext
  · dsimp only [a]
    rw [Category.assoc,hm,← Category.assoc,hd,Category.assoc,he,Category.assoc,
      pullback.lift_fst,← Category.assoc m,hm,Category.assoc]
  · dsimp only [a]
    rw [Category.assoc,Category.assoc,pullback.lift_snd,Category.comp_id]
    erw [(F.of.obj.pullback s.left).w]
    exact d.hom.hom_comp_toBase
end HodgeAtoms
