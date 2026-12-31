module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_specialization
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
set_option backward.isDefEq.respectTransparency false

/-- The periodic lift condition used for a family cut is inherited by
each marked piece on the new chart and can be used for the next cut. -/
theorem bigJFixed_periodic_pieces (Y U B : Over S) [ModObj (T).X Y]
    {n : ℕ} (F : MarkedMapObject Y.hom U.hom n) (v : B ⟶ U)
    {m : Fin 2 → ℕ} (P : ∀ w, MarkedMapObject Y.hom B.hom (m w + 1)) :
    let A := TargetPresheafAction.ofModObj T Y
    let fam := fun {k} (M : MarkedMapObject Y.hom B.hom k) =>
      (⟨B,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom k))
    let ξ := (markedMapPull Y.hom n v).obj F
    let periodic := fun (D : Over S) {k} (M : MarkedMapObject Y.hom D.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act D (SemiCartesianMonoidalCategory.toUnit D ≫ g)).hom
    ∀ [IsNoetherian ξ.of.obj.curve.total]
      {e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n}
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ)),
      d.baseLeft = Iso.refl B → d.baseRight = Iso.refl B →
      periodic U F → ∀ w, periodic B (P w) := by
  intro A fam ξ periodic _ e d bl br lift
  let G := yonedaGrp.obj T
  let r := G.map (SemiCartesianMonoidalCategory.toUnit B).op
  let a : (Over.mk (𝟙 S) ⟶ (T).X) →* End (pullback Y.hom B.hom) := {
    toFun := fun g => End.of (A.act B (r g)).hom
    map_one' := by
      apply End.ext
      change (A.act B (r 1)).hom = 𝟙 _
      rw [map_one,A.act_one]
    map_mul' := by
      intro g h
      apply End.ext
      change (A.act B (r (g * h))).hom = (A.act B (r h)).hom ≫ (A.act B (r g)).hom
      rw [map_mul,A.act_mul] }
  refine bigJFixed_glued_period ξ P d bl br a ?_
  intro g hg
  obtain ⟨z,hz,hm⟩ := lift g hg
  obtain ⟨b,hb,h⟩ := bigJFixed_pull_period A F v _ z hz hm
  have eq : G.map v.op (show G.obj (op U) from SemiCartesianMonoidalCategory.toUnit U ≫ g) = r g := by
    change v ≫ SemiCartesianMonoidalCategory.toUnit U ≫ g =
      SemiCartesianMonoidalCategory.toUnit B ≫ g
    rw [← Category.assoc,SemiCartesianMonoidalCategory.comp_toUnit]
  rw [eq] at h
  exact ⟨b,hb,h⟩
end HodgeAtoms
