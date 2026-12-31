module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_fibre
import TauCeti.GroupTheory.Perm.Fin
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
/-- The attachment correspondence lifts to a marking permutation of the centre.
It fixes the output and every free input slot. -/
theorem bigJFixed_centre_permutation {Y W U V : Over S} (inc : W ⟶ Y) [Mono inc.left]
    {inputs slots : ℕ} (G : MarkedMapObject Y.hom U.hom (inputs+1)) (H : MarkedMapObject Y.hom V.hom (inputs+1))
    (A : MarkedMapObject W.hom U.hom (slots+1)) (B : MarkedMapObject W.hom V.hom (slots+1))
    (a : A.of.obj.curve.total ⟶ G.of.obj.curve.total)
    (b : B.of.obj.curve.total ⟶ H.of.obj.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ G.of.obj.curve.toBase = A.of.obj.curve.toBase)
    (hb : b ≫ H.of.obj.curve.toBase = B.of.obj.curve.toBase)
    (ma : a ≫ G.of.obj.map ≫ pullback.fst _ _ = A.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (mb : b ≫ H.of.obj.map ≫ pullback.fst _ _ = B.of.obj.map ≫ pullback.fst _ _ ≫ inc.left)
    (v : Over.mk (𝟙 S) ⟶ U) (w : Over.mk (𝟙 S) ⟶ V)
    (p : (markedMapPull Y.hom (inputs+1) v).obj G ⟶ (markedMapPull Y.hom (inputs+1) w).obj H) :
    let M := (markedMapPull Y.hom (inputs+1) v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := IsLocalRing.closedPoint ℂ
    q ⁻¹' Set.range a = (f ≫ r) ⁻¹' Set.range b →
    ∀ {n : ℕ} (u : Fin n ↪ Fin slots) (π : Equiv.Perm (Fin n)),
    (∀ i : Fin slots, i ∉ Set.range u → ∃ j : Fin inputs,
      A.of.obj.curve.marking i.castSucc ≫ a = G.of.obj.curve.marking j.castSucc ∧
      B.of.obj.curve.marking i.castSucc ≫ b = H.of.obj.curve.marking j.castSucc) →
    (∀ j, ∃ z : M.of.obj.curve.total, q z = (A.of.obj.curve.marking (u j).castSucc ≫ a) (v.left y) ∧
      (f ≫ r) z = (B.of.obj.curve.marking (u (π j)).castSucc ≫ b) (w.left y)) →
    A.of.obj.curve.marking (Fin.last slots) ≫ a = G.of.obj.curve.marking (Fin.last inputs) →
    B.of.obj.curve.marking (Fin.last slots) ≫ b = H.of.obj.curve.marking (Fin.last inputs) →
    ∃ ρ : Equiv.Perm (Fin (slots+1)),
      let B' : MarkedMapObject W.hom V.hom (slots+1) :=
        ⟨⟨B.of.obj.reindex ρ.toEmbedding,B.of.property⟩⟩
      Nonempty ((markedMapPull W.hom (slots+1) v).obj A ⟶ (markedMapPull W.hom (slots+1) w).obj B') := by
  intro M f q r y hr n u π free node oa ob
  let e := Equiv.ofInjective u u.injective
  let τ := π.extendDomain e
  let ρ := Equiv.Perm.snocFin (Fin.last slots) τ
  let B' : MarkedMapObject W.hom V.hom (slots+1) :=
    ⟨⟨B.of.obj.reindex ρ.toEmbedding,B.of.property⟩⟩
  refine ⟨ρ,bigJFixed_centre_fibre inc G H A B' a b ha hb ma mb v w p hr ?_ oa ?_⟩
  · intro i
    have hi : B'.of.obj.curve.marking i.castSucc = B.of.obj.curve.marking (τ i).castSucc := by
      change B.of.obj.curve.marking (ρ i.castSucc) = _
      simp [ρ]
    rw [hi]
    by_cases h : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      rw [show τ (u j) = u (π j) from Equiv.Perm.extendDomain_apply_image π e j]
      exact Or.inr (node j)
    · rw [show τ i = i from Equiv.Perm.extendDomain_apply_not_subtype π e h]
      exact Or.inl (free i h)
  · change B.of.obj.curve.marking (ρ (Fin.last slots)) ≫ b = _
    rw [Equiv.Perm.snocFin_last]
    exact ob
end HodgeAtoms
