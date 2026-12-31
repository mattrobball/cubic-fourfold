module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_compare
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
/-- The matching of arms on isomorphic complex fibres preserves all original input labels. -/
theorem bigJFixed_reference_labels (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    {U : Over S} {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
    (d : BigJFixedStarFamily i (B := U) G)
    (cover : ∀ z, z ∈ Set.range d.left ∨ ∃ j, z ∈ Set.range (d.right j))
    (dis : ∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k)))
    (meet : ∀ j, Set.range (d.right j) ∩ Set.range d.left =
      Set.range (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left))
    (v : Over.mk (𝟙 S) ⟶ U)
    (thin : ∀ j, let Q := (markedMapPull Y.over.hom _ v).obj (d.arm j)
                 let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                 connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    {V : Over S} (H : MarkedMapObject Y.over.hom V.hom (m+1))
    (e : BigJFixedStarFamily i (B := V) H)
    (cover₂ : ∀ z, z ∈ Set.range e.left ∨ ∃ j, z ∈ Set.range (e.right j))
    (dis₂ : ∀ j k, j ≠ k → Disjoint (Set.range (e.right j)) (Set.range (e.right k)))
    (meet₂ : ∀ j, Set.range (e.right j) ∩ Set.range e.left =
      Set.range (e.centre.of.obj.curve.marking (e.slot j).castSucc ≫ e.left))
    (w : Over.mk (𝟙 S) ⟶ V)
    (thin₂ : ∀ j, let Q := (markedMapPull Y.over.hom _ w).obj (e.arm j)
                  let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                  connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z})
    (p : (markedMapPull Y.over.hom _ v).obj G ⟶ (markedMapPull Y.over.hom _ w).obj H) :
    let M := (markedMapPull Y.over.hom _ v).obj G
    let f := p.iso.hom.hom.curve.hom
    let q := pullback.fst G.of.obj.curve.toBase v.left
    let r := pullback.fst H.of.obj.curve.toBase w.left
    let y := closedPoint ℂ
    q ⁻¹' Set.range d.left = (f ≫ r) ⁻¹' Set.range e.left ∧
    ∃ a : d.I → M.of.obj.curve.total,
      (∀ j, q (a j) = (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left) (v.left y)) ∧
      ∃ π : d.I ≃ e.I, ∀ j,
        q ⁻¹' Set.range (d.right j) = (f ≫ r) ⁻¹' Set.range (e.right (π j)) ∧
        (f ≫ r) (a j) = (e.centre.of.obj.curve.marking (e.slot (π j)).castSucc ≫ e.left) (w.left y) ∧
        (∀ b : Fin m,
          (∃ t : Fin (d.count j), (d.arm j).of.obj.curve.marking t.castSucc ≫ d.right j =
            G.of.obj.curve.marking b.castSucc) ↔
          ∃ t : Fin (e.count (π j)), (e.arm (π j)).of.obj.curve.marking t.castSucc ≫ e.right (π j) =
            H.of.obj.curve.marking b.castSucc) := by
  intro M f q r y
  have member {T : Over S} (L : MarkedMapObject Y.over.hom T.hom (m+1))
      (c : BigJFixedStarFamily i (B := T) L)
      (sep : ∀ j k, j ≠ k → Disjoint (Set.range (c.right j)) (Set.range (c.right k)))
      (node : ∀ j, Set.range (c.right j) ∩ Set.range c.left =
        Set.range (c.centre.of.obj.curve.marking (c.slot j).castSucc ≫ c.left))
      (x : T.left) (j : c.I) (b : Fin m) :
      (∃ t : Fin (c.count j), (c.arm j).of.obj.curve.marking t.castSucc ≫ c.right j =
        L.of.obj.curve.marking b.castSucc) ↔
        L.of.obj.curve.marking b.castSucc x ∈ Set.range (c.right j) := by
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact ⟨_, rfl⟩
    · intro hx
      obtain ⟨s, hs, eq⟩ | ⟨k, t, eq⟩ := (c.inputs _).mp ⟨b, rfl⟩
      · rw [← eq] at hx
        have inter : (c.centre.of.obj.curve.marking s.castSucc ≫ c.left) x ∈
            Set.range (c.right j) ∩ Set.range c.left := ⟨hx, _, rfl⟩
        rw [node] at inter
        obtain ⟨z, hz⟩ := inter
        have := c.closed
        exact False.elim (Set.disjoint_left.mp
          (c.centre.of.obj.curve.pairwise_disjoint_range
            (fun h => hs ⟨j, Fin.castSucc_injective _ h⟩))
          ⟨z, rfl⟩ ⟨x, (c.left.isClosedEmbedding.injective hz).symm⟩)
      · by_cases jk : j = k
        · subst k
          exact ⟨t, eq⟩
        · rw [← eq] at hx
          exact False.elim (Set.disjoint_left.mp (sep j k jk) hx ⟨_, rfl⟩)
  obtain ⟨hc, a, ha, π, hπ⟩ := bigJFixed_reference_compare Y F i G d cover dis meet v thin
    H e cover₂ dis₂ meet₂ w thin₂ p
  refine ⟨hc, a, ha, π, fun j => ⟨(hπ j).1, (hπ j).2, ?_⟩⟩
  intro b
  rw [member G d dis meet (v.left y), member H e dis₂ meet₂ (w.left y)]
  let N := (markedMapPull Y.over.hom _ w).obj H
  have hq : M.of.obj.curve.marking b.castSucc ≫ q = v.left ≫ G.of.obj.curve.marking b.castSucc :=
    G.of.obj.curve.pullback_marking_fst _ _
  have hr : N.of.obj.curve.marking b.castSucc ≫ r = w.left ≫ H.of.obj.curve.marking b.castSucc :=
    H.of.obj.curve.pullback_marking_fst _ _
  have hf : M.of.obj.curve.marking b.castSucc ≫ f = N.of.obj.curve.marking b.castSucc :=
    p.iso.hom.hom.curve.marking_comp_hom _
  have h := Set.ext_iff.mp (hπ j).1 (M.of.obj.curve.marking b.castSucc y)
  change (M.of.obj.curve.marking b.castSucc ≫ q) y ∈ Set.range (d.right j) ↔
    (M.of.obj.curve.marking b.castSucc ≫ f ≫ r) y ∈ Set.range (e.right (π j)) at h
  rw [hq, ← Category.assoc, hf, hr] at h
  exact h

end HodgeAtoms
