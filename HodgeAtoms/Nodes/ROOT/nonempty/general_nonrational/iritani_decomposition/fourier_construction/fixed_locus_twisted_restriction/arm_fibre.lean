module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_fibre
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits
/-- Identification of marked arms after transporting along equality of input counts. -/
theorem bigJFixed_arm_fibre {Y U V : Over S}
    {inputs slots slots₂ : ℕ} (G : MarkedMapObject Y.hom U.hom (inputs+1)) (H : MarkedMapObject Y.hom V.hom (inputs+1))
    (A : MarkedMapObject Y.hom U.hom (slots+1)) (B : MarkedMapObject Y.hom V.hom (slots₂+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ H.of.obj.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase)
    (hb : b ≫ H.of.obj.curve.toBase = B.of.obj.curve.toBase)
    (ma : a ≫ G.of.obj.map ≫ pullback.fst _ _ = A.of.obj.map ≫ pullback.fst _ _)
    (mb : b ≫ H.of.obj.map ≫ pullback.fst _ _ = B.of.obj.map ≫ pullback.fst _ _)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (p : (markedMapPull Y.hom (inputs+1) v).obj G ⟶ (markedMapPull Y.hom (inputs+1) w).obj H) :
    let M := (markedMapPull Y.hom (inputs+1) v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := IsLocalRing.closedPoint ℂ
    q ⁻¹' Set.range a = (f ≫ r) ⁻¹' Set.range b →
    ∀ (h : slots₂ = slots) (l : Fin slots → Fin inputs) (r' : Fin slots₂ → Fin inputs),
    (∀ t, r' (Fin.cast h.symm t) = l t) →
    (∀ t, A.of.obj.curve.marking (Fin.castSucc t) ≫ a = G.of.obj.curve.marking (l t).castSucc) →
    (∀ t, B.of.obj.curve.marking (Fin.castSucc t) ≫ b = H.of.obj.curve.marking (r' t).castSucc) →
    (∃ z : M.of.obj.curve.total, q z = (A.of.obj.curve.marking (Fin.last slots) ≫ a) (v.left y) ∧
      (f ≫ r) z = (B.of.obj.curve.marking (Fin.last slots₂) ≫ b) (w.left y)) →
    Nonempty ((markedMapPull Y.hom (slots+1) v).obj A ⟶
      (h ▸ (markedMapPull Y.hom (slots₂+1) w).obj B : MarkedMapObject Y.hom (𝟙 S) (slots+1))) := by
  intro M f q r y hr h l r' he hl hr' tip
  subst slots₂
  refine bigJFixed_piece_fibre_iso (𝟙 Y) G H A B a b ha hb ?_ ?_ v w p hr ?_
  · change _ = _ ≫ _ ≫ 𝟙 _
    rw [Category.comp_id,ma]
  · change _ = _ ≫ _ ≫ 𝟙 _
    rw [Category.comp_id,mb]
  · intro j
    refine Fin.lastCases tip (fun t => ?_) j
    have e : r' t = l t := he t
    rw [hl,hr',e]
    exact bigJFixed_common_mark G H v w p (l t).castSucc
end HodgeAtoms
