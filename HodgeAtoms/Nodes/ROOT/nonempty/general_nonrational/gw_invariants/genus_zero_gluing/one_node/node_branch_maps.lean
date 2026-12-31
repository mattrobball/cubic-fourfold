module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ B₁ : MarkedCurveFamily S n₁}
  {A₂ B₂ : MarkedCurveFamily S n₂} {A B : MarkedCurveFamily S k}


theorem OneNodeCurveGlued.branchMaps (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A)
    (H : OneNodeCurveGlued i₁ i₂ e B₁ B₂ B) (φ : A.space.left.obj ≅ B.space.left.obj)
    (base : φ.hom ≫ B.space.hom.hom = A.space.hom.hom)
    {Z : Scheme.{0}} (i : Z ⟶ S) (hi : Surjective i)
    (pres : (∀ (W : Scheme.{0}) (t : W ⟶ Z) (a : yoneda.obj W ⟶ B₁.space.left.obj),
      a ≫ B₁.space.hom.hom = yoneda.map t ≫ yoneda.map i →
      ∃ a' : yoneda.obj W ⟶ A₁.space.left.obj, a ≫ H.left.left.hom ≫ φ.inv = a' ≫ G.left.left.hom) ∧
    (∀ (W : Scheme.{0}) (t : W ⟶ Z) (a : yoneda.obj W ⟶ B₂.space.left.obj),
      a ≫ B₂.space.hom.hom = yoneda.map t ≫ yoneda.map i →
      ∃ a' : yoneda.obj W ⟶ A₂.space.left.obj, a ≫ H.right.left.hom ≫ φ.inv = a' ≫ G.right.left.hom)) :
    ∃ (l : A₁.space.left.obj ⟶ B₁.space.left.obj) (r : A₂.space.left.obj ⟶ B₂.space.left.obj),
      G.left.left.hom ≫ φ.hom = l ≫ H.left.left.hom ∧ G.right.left.hom ≫ φ.hom = r ≫ H.right.left.hom := by
  obtain ⟨U, hU⟩ := G.etaleLocally
  obtain ⟨V, hV⟩ := H.etaleLocally
  let W := fun jk : U.I₀ × V.I₀ => pullback (V.f jk.2) (U.f jk.1 ≫ 𝟙 S)
  let w : ∀ jk, W jk ⟶ S := fun jk => pullback.snd _ _ ≫ U.f jk.1
  have cover : Sieve.ofArrows W w ∈ Scheme.fppfTopology S := refinedCover_sieve_mem (𝟙 S) U V
  have gw (jk : U.I₀ × V.I₀) :
      pullback.fst (V.f jk.2) (U.f jk.1 ≫ 𝟙 S) ≫ V.f jk.2 = w jk := by
    exact pullback.condition.trans (congrArg (pullback.snd _ _ ≫ ·) (Category.comp_id _))
  have glue {n : ℕ} {X Y : MarkedCurveFamily S n}
      (l : Y.space ⟶ B.space) (ml : Mono l.left.hom)
      (f : X.space.left.obj ⟶ B.space.left.obj) (hf : f ≫ B.space.hom.hom = X.space.hom.hom)
      (loc : ∀ jk, ∃ p : pullback X.space.hom.hom (yoneda.map (w jk)) ⟶ Y.space.left.obj,
        p ≫ l.left.hom = pullback.fst _ _ ≫ f) :
      ∃ p : X.space.left.obj ⟶ Y.space.left.obj, f = p ≫ l.left.hom := by
    choose p hp using loc
    have hl : l.left.hom ≫ B.space.hom.hom = Y.space.hom.hom := congrArg (·.hom) (Over.w l)
    obtain ⟨q, ⟨hq, eq⟩, _⟩ := sheafHomGlue w cover
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf Y.space.left.property)
      X.space.hom.hom Y.space.hom.hom p
      (fun j => by rw [← hl, ← Category.assoc, hp, Category.assoc, hf, pullback.condition])
      (fun _ _ _ _ _ _ _ _ => by
        apply (cancel_mono l.left.hom).mp
        rw [Category.assoc, Category.assoc, hp, hp, pullback.lift_fst_assoc, pullback.lift_fst_assoc])
    refine ⟨q, curveTotal_eq_of_local (𝟙 S) w cover
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf B.space.left.property)
      X.space.hom.hom B.space.hom.hom ?_ ?_ (fun j => ?_)⟩
    · rw [hf, yoneda.map_id, Category.comp_id]
    · rw [Category.assoc, hl, hq, yoneda.map_id, Category.comp_id]
    · rw [← Category.assoc _ q, eq, hp]
  have avoid {n m : ℕ} {X : MarkedCurveFamily S n} {Y Y' : MarkedCurveFamily S m}
      (j : Fin n) (k' : Fin m) (l : X.space ⟶ A.space) (r : Y.space ⟶ A.space)
      (r' : Y'.space ⟶ B.space)
      (pb : IsPullback (X.marking j).hom (Y.marking k').hom l.left.hom r.left.hom)
      (pr : ∀ (D : Scheme.{0}) (t : D ⟶ Z) (a : yoneda.obj D ⟶ Y'.space.left.obj),
        a ≫ Y'.space.hom.hom = yoneda.map t ≫ yoneda.map i →
        ∃ a' : yoneda.obj D ⟶ Y.space.left.obj, a ≫ r'.left.hom ≫ φ.inv = a' ≫ r.left.hom)
      (D : Scheme.{0}) (t : D ⟶ Z) (x : yoneda.obj D ⟶ X.space.left.obj)
      (y : yoneda.obj D ⟶ Y'.space.left.obj) (hx : x ≫ X.space.hom.hom = yoneda.map t ≫ yoneda.map i)
      (h : x ≫ l.left.hom ≫ φ.hom = y ≫ r'.left.hom) :
      x = x ≫ X.space.hom.hom ≫ (X.marking j).hom := by
    have hl : l.left.hom ≫ A.space.hom.hom = X.space.hom.hom := congrArg (·.hom) (Over.w l)
    have hr : r'.left.hom ≫ B.space.hom.hom = Y'.space.hom.hom := congrArg (·.hom) (Over.w r')
    obtain ⟨y', hy⟩ := pr D t y (by
      rw [← hr, ← Category.assoc, ← h, Category.assoc, Category.assoc, base, hl, hx])
    have hxy : x ≫ l.left.hom = y' ≫ r.left.hom := by
      rw [← Category.assoc] at hy
      rw [← hy, ← h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have he : pb.lift x y' hxy ≫ (X.marking j).hom = x := pb.lift_fst _ _ _
    rw [← he, Category.assoc, ← Category.assoc (X.marking j).hom,
      show (X.marking j).hom ≫ X.space.hom.hom = 𝟙 _ from
        congrArg InducedCategory.Hom.hom (X.marking_comp_hom j), Category.id_comp]
  have hl : G.left.left.hom ≫ A.space.hom.hom = A₁.space.hom.hom := congrArg (·.hom) (Over.w G.left)
  have hr : G.right.left.hom ≫ A.space.hom.hom = A₂.space.hom.hom := congrArg (·.hom) (Over.w G.right)
  obtain ⟨l, el⟩ := glue (X := A₁) (Y := B₁) H.left H.mono_legs.1 (G.left.left.hom ≫ φ.hom)
    (by rw [Category.assoc, base, hl]) (by
      intro jk
      obtain ⟨P, _, _, c, _, _, _, _, ch, _⟩ := hU jk.1
      obtain ⟨c', hc, hm, _⟩ := chart_pullback A₁ _ P c ch.1.toBase ch.1.marking
        (pullback.snd (V.f jk.2) (U.f jk.1 ≫ 𝟙 S))
      obtain ⟨X, Y, Q, dx, dy, d, a, b, _, hp, hx, hy, _⟩ := hV jk.2
      exact markedBranchChartFactor (A := A₁) (L := B₁) (R := B₂) (B := B)
        i₁ (w jk) _ _ (gw jk) _ c' ⟨hc, hm⟩ _ _ hp d
        (dx.inv ≫ pullback.fst _ _) (dy.inv ≫ pullback.fst _ _)
        (by rw [Category.assoc]; exact hx) (by rw [Category.assoc]; exact hy)
        _ (by rw [Category.assoc, base, hl]) i hi
        (avoid (X := A₁) (Y := A₂) (Y' := B₂) i₁ i₂ G.left G.right H.right G.intersection pres.2))
  obtain ⟨r, er⟩ := glue (X := A₂) (Y := B₂) H.right H.mono_legs.2 (G.right.left.hom ≫ φ.hom)
    (by rw [Category.assoc, base, hr]) (by
      intro jk
      obtain ⟨_, P, _, _, c, _, _, _, ch, _⟩ := hU jk.1
      obtain ⟨c', hc, hm, _⟩ := chart_pullback A₂ _ P c ch.2.1.toBase ch.2.1.marking
        (pullback.snd (V.f jk.2) (U.f jk.1 ≫ 𝟙 S))
      obtain ⟨X, Y, Q, dx, dy, d, a, b, _, hp, hx, hy, _⟩ := hV jk.2
      exact markedBranchChartFactor (A := A₂) (L := B₂) (R := B₁) (B := B)
        i₂ (w jk) _ _ (gw jk) _ c' ⟨hc, hm⟩ _ _ hp.flip d
        (dy.inv ≫ pullback.fst _ _) (dx.inv ≫ pullback.fst _ _)
        (by rw [Category.assoc]; exact hy) (by rw [Category.assoc]; exact hx)
        _ (by rw [Category.assoc, base, hr]) i hi
        (avoid (X := A₂) (Y := A₁) (Y' := B₁) i₂ i₁ G.right G.left H.left G.intersection.flip pres.1))
  exact ⟨l, r, el, er⟩

end HodgeAtoms
