module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_lift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

variable {Y : Scheme.{0}} {f : Y ⟶ S} {T : Grp (Over S)}
    (A : TargetPresheafAction f (yonedaGrp.obj T))
    {U V : Over S} {n : ℕ} (F : MarkedMapObject f U.hom n)

/-- Powers may depend on the test scheme and label. -/
structure BigJFixedPowerSymmetry : Prop where
  lift :
    ∀ (W : Over S) [IsNoetherian W.left] (π : W ⟶ U) (g : W ⟶ T.X),
      let G := (markedMapPull f n π).obj F
      ∃ r : ℕ, r ≠ 0 ∧ ∃ z : G.of.obj.curve ≅ G.of.obj.curve,
        z.hom.hom ≫ G.of.obj.map = G.of.obj.map ≫ (A.act W (g ^ r)).hom

theorem bigJFixed_power_pull (v : V ⟶ U) (h : BigJFixedPowerSymmetry A F) :
    BigJFixedPowerSymmetry A ((markedMapPull f n v).obj F) := by
  constructor
  intro W _ π g G
  let B := (markedMapPull f n (π ≫ v)).obj F
  obtain ⟨r,hr,σ,hs⟩ := h.lift W (π ≫ v) g
  let l : B ⟶ G := (markedMapPullComp f n v π).hom.app F
  let k := (ObjectProperty.ι _ ⋙ PrestableMap.toCurve).mapIso l.iso
  refine ⟨r,hr,k.symm ≪≫ σ ≪≫ k,?_⟩
  have h₁ : k.hom.hom ≫ G.of.obj.map = B.of.obj.map := l.iso.hom.hom.hom_comp_map
  have h₂ : k.inv.hom ≫ B.of.obj.map = G.of.obj.map := l.iso.inv.hom.hom_comp_map
  change σ.hom.hom ≫ B.of.obj.map = B.of.obj.map ≫ _ at hs
  simp only [Iso.trans_hom,Iso.symm_hom,PointedPrestableFamily.comp_hom,Category.assoc,h₁,hs]
  rw [← Category.assoc,h₂]
end HodgeAtoms
