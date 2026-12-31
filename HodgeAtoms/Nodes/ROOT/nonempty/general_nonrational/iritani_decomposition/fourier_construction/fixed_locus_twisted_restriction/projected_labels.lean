module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_ranges
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Limits IsLocalRing Opposite
/-- A geometric comparison of projected stars only permutes unlabelled arms. -/
theorem bigJFixed_projected_labels (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {U : Over S} {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G)
    (v : Over.mk (𝟙 S) ⟶ U)
    (thin : ∀ j, let Q := (markedMapPull Y.over.hom _ v).obj (d.arm j)
                 let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                 connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    {V : Over S} (H : MarkedMapObject Y.over.hom V.hom (m+1))
    (e : BigJFixedStarFamily i (B := V) H)
    (w : Over.mk (𝟙 S) ⟶ V)
    (thin₂ : ∀ j, let Q := (markedMapPull Y.over.hom _ w).obj (e.arm j)
                  let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                  connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    {n s : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
    (l : Fin n ≃ d.I) (k : Fin n ≃ e.I)
    (hl : ∀ j b, σ b = u j ↔ ∃ t : Fin (d.count (l j)),
      (d.arm (l j)).of.obj.curve.marking t.castSucc ≫ d.right (l j) =
        G.of.obj.curve.marking b.castSucc)
    (hk : ∀ j b, σ b = u j ↔ ∃ t : Fin (e.count (k j)),
      (e.arm (k j)).of.obj.curve.marking t.castSucc ≫ e.right (k j) =
        H.of.obj.curve.marking b.castSucc)
    (p : (markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H) :
    let M := (markedMapPull Y.over.hom _ v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := closedPoint ℂ
    q ⁻¹' Set.range d.left = (f ≫ r) ⁻¹' Set.range e.left ∧
    ∃ π : Equiv.Perm (Fin n), (∀ b j, σ b = u j → π j = j) ∧
      ∀ j, q ⁻¹' Set.range (d.right (l j)) = (f ≫ r) ⁻¹' Set.range (e.right (k (π j))) ∧
        ∃ z : M.of.obj.curve.total,
          q z = (d.centre.of.obj.curve.marking (d.slot (l j)).castSucc ≫ d.left) (v.left y) ∧
          (f ≫ r) z =
            (e.centre.of.obj.curve.marking (e.slot (k (π j))).castSucc ≫ e.left) (w.left y) := by
  intro M f q r y
  obtain ⟨cd,dd,md,_⟩ := bigJFixed_star_ranges d
  obtain ⟨ce,de,me,_⟩ := bigJFixed_star_ranges e
  obtain ⟨centre,a,ha,t,ht⟩ := bigJFixed_reference_labels Y F i G d cd dd md v thin H e ce de me w thin₂ p
  let π := (l.trans t).trans k.symm
  have hπ (j) : k (π j) = t (l j) := k.apply_symm_apply _
  refine ⟨centre,π,?_,?_⟩
  · intro b j h
    apply u.injective
    refine Eq.trans (Eq.symm ((hk (π j) b).mpr ?_)) h
    rw [hπ]
    exact ((ht (l j)).2.2 b).mp ((hl j b).mp h)
  · intro j
    rw [hπ]
    exact ⟨(ht (l j)).1,a (l j),ha _,(ht (l j)).2.1⟩
end HodgeAtoms
