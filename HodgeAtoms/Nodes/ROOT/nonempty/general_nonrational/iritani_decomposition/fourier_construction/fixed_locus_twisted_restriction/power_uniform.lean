module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_pull
import TauCeti.AlgebraicGeometry.Noetherian
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- Test the lifting condition once on the universal label. -/
theorem bigJFixed_power_uniform {Y : Scheme.{0}} {f : Y ⟶ S} {T : Grp (Over S)}
    [LocallyOfFiniteType T.X.hom] [QuasiCompact T.X.hom]
    (A : TargetPresheafAction f (yonedaGrp.obj T))
    {U : Over S} [IsNoetherian U.left] {n : ℕ} (F : MarkedMapObject f U.hom n)
    (h : BigJFixedPowerSymmetry A F) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ (W : Over S) (π : W ⟶ U) (g : W ⟶ T.X),
      let G := (markedMapPull f n π).obj F
      ∃ z : G.of.obj.curve ≅ G.of.obj.curve,
        z.hom.hom ≫ G.of.obj.map = G.of.obj.map ≫ (A.act W (g ^ r)).hom := by
  let V := Over.mk (pullback.fst U.hom T.X.hom ≫ U.hom)
  let v : V ⟶ U := Over.homMk (pullback.fst _ _) rfl
  let t : V ⟶ T.X := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have : IsNoetherian V.left := isNoetherian_of_finiteType (pullback.fst U.hom T.X.hom)
  obtain ⟨r,hr,z,hz⟩ := h.lift V v t
  refine ⟨r,hr,?_⟩
  intro W π g G
  let j : W ⟶ V := Over.homMk (pullback.lift π.left g.left
    ((Over.w π).trans (Over.w g).symm)) (by
      change _ ≫ pullback.fst _ _ ≫ U.hom = _
      rw [pullback.lift_fst_assoc,Over.w])
  have jv : j ≫ v = π := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have jt : j ≫ t = g := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  let D := (markedMapPull f n v).obj F
  let B := (markedMapPull f n j).obj D
  obtain ⟨σ,-,hs⟩ := bigJFixed_pull_lift A D j (t ^ r) z hz
  have eq : ((yonedaGrp.obj T).map j.op).hom (t ^ r) = g ^ r := by
    rw [map_pow]
    exact congrArg (· ^ r) jt
  change σ.hom.hom ≫ B.of.obj.map = B.of.obj.map ≫
    (A.act W (((yonedaGrp.obj T).map j.op).hom (t ^ r))).hom at hs
  rw [eq] at hs
  have ar : Nonempty (B ⟶ G) := by
    change Nonempty (B ⟶ (markedMapPull f n π).obj F)
    rw [← jv]
    exact ⟨(markedMapPullComp f n v j).inv.app F⟩
  obtain ⟨l⟩ := ar
  let k := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso l.iso
  refine ⟨k.symm ≪≫ σ ≪≫ k,?_⟩
  have h₁ : k.hom.hom ≫ G.of.obj.map = B.of.obj.map := l.iso.hom.hom.hom_comp_map
  have h₂ : k.inv.hom ≫ B.of.obj.map = G.of.obj.map := l.iso.inv.hom.hom_comp_map
  change σ.hom.hom ≫ B.of.obj.map = B.of.obj.map ≫ _ at hs
  simp only [Iso.trans_hom,Iso.symm_hom,PointedPrestableFamily.comp_hom,Category.assoc,h₁,hs]
  rw [← Category.assoc,h₂]
end HodgeAtoms
