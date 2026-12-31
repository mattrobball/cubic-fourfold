module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ B₁ : MarkedCurveFamily S n₁}
  {A₂ B₂ : MarkedCurveFamily S n₂} {A B : MarkedCurveFamily S k}


theorem OneNodeCurveGlued.intersection (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) :
    IsPullback (A₁.marking i₁).hom (A₂.marking i₂).hom G.left.left.hom G.right.left.hom := by
  obtain ⟨U, hU⟩ := G.etaleLocally
  have ext {F : SchemePresheaf.{0}} {n : ℕ} (B : MarkedCurveFamily S n)
      (f g : F ⟶ B.space.left.obj) (hg : g ≫ B.space.hom.hom = f ≫ B.space.hom.hom)
      (localEq : ∀ i, pullback.fst (f ≫ B.space.hom.hom) (yoneda.map (U.f i)) ≫ f =
        pullback.fst (f ≫ B.space.hom.hom) (yoneda.map (U.f i)) ≫ g) : f = g := by
    refine curveTotal_eq_of_local (𝟙 S) U.f (cover_sieve_mem_fppf U)
      (IsAlgebraicSpace.isSheaf B.space.left.property) (f ≫ B.space.hom.hom)
      B.space.hom.hom ?_ ?_ localEq
    · rw [yoneda.map_id, Category.comp_id]
    · rw [yoneda.map_id, Category.comp_id, hg]
  have sec {n : ℕ} (B : MarkedCurveFamily S n) (i : Fin n) :
      (B.marking i).hom ≫ B.space.hom.hom = 𝟙 (AlgSpace.ofScheme.obj S).obj :=
    congrArg (fun m => m.hom) (B.marking_comp_hom i)
  have wl : G.left.left.hom ≫ A.space.hom.hom = A₁.space.hom.hom :=
    congrArg (fun m => m.hom) (Over.w G.left)
  have wr : G.right.left.hom ≫ A.space.hom.hom = A₂.space.hom.hom :=
    congrArg (fun m => m.hom) (Over.w G.right)
  have w : (A₁.marking i₁).hom ≫ G.left.left.hom = (A₂.marking i₂).hom ≫ G.right.left.hom := by
    refine curveTotal_eq_of_local (𝟙 S) U.f (cover_sieve_mem_fppf U)
      (IsAlgebraicSpace.isSheaf A.space.left.property) (𝟙 (yoneda.obj S))
      A.space.hom.hom ?_ ?_ ?_
    · rw [Category.assoc, wl, sec, yoneda.map_id, Category.id_comp]; rfl
    · rw [Category.assoc, wr, sec, yoneda.map_id, Category.id_comp]; rfl
    intro i
    obtain ⟨P,Q,R,d,e',c,a,b,⟨hd,he,_⟩,po,ha,hb,_,_⟩ := hU i
    have localW : yoneda.map (U.f i) ≫ (A₁.marking i₁).hom ≫ G.left.left.hom =
        yoneda.map (U.f i) ≫ (A₂.marking i₂).hom ≫ G.right.left.hom := by
      rw [← Category.assoc, ← hd.marking, Category.assoc, Category.assoc d.inv, ← ha,
        ← Category.assoc (yoneda.map (P.marking i₁)), ← yoneda.map_comp, po.w,
        yoneda.map_comp, Category.assoc, hb, ← Category.assoc e'.inv,
        ← Category.assoc (yoneda.map (Q.marking i₂)), he.marking, Category.assoc]
    have hf := pullback.condition (f := 𝟙 (yoneda.obj S)) (g := yoneda.map (U.f i))
    rw [Category.comp_id] at hf
    rw [hf, Category.assoc, Category.assoc, localW]
  refine IsPullback.mk' w ?_ ?_
  · intro T a b h _
    have hh := congrArg (· ≫ A₁.space.hom.hom) h
    simpa only [Category.assoc, sec, Category.comp_id] using hh
  intro F f g h
  let π := f ≫ A₁.space.hom.hom
  have hg : g ≫ A₂.space.hom.hom = π := by
    unfold π
    rw [← wr, ← wl, ← Category.assoc, ← Category.assoc, h]
  have hf : f = π ≫ (A₁.marking i₁).hom := by
    apply ext A₁
    · rw [Category.assoc, sec, Category.comp_id]
    intro i
    obtain ⟨P,Q,R,d,e',c,a,b,⟨hd,_,_⟩,po,ha,hb,ha',hb'⟩ := hU i
    let r := pullback.fst π (yoneda.map (U.f i))
    let s := pullback.snd π (yoneda.map (U.f i))
    let x := pullback.lift (r ≫ f) s (show (r ≫ f) ≫ A₁.space.hom.hom = s ≫ yoneda.map (U.f i) by
      rw [Category.assoc]; exact pullback.condition)
    let y := pullback.lift (r ≫ g) s (show (r ≫ g) ≫ A₂.space.hom.hom = s ≫ yoneda.map (U.f i) by
      rw [Category.assoc, hg]; exact pullback.condition)
    have xy : (x ≫ d.hom) ≫ yoneda.map a = (y ≫ e'.hom) ≫ yoneda.map b := by
      apply (cancel_mono c.inv).mp
      apply pullback.hom_ext
      · simp only [Category.assoc, ha, hb, Iso.hom_inv_id_assoc, x, y, pullback.lift_fst_assoc, h]
      · simp only [Category.assoc, ha', hb', Iso.hom_inv_id_assoc, x, y, pullback.lift_snd]
    have pb := yoneda.map_isPullback (pushoutBasic_A4 (S := S) po).2.2.1
    obtain ⟨l, hl, _⟩ := pb.exists_lift _ _ xy
    have ls : l = s := by
      have hh := congrArg (· ≫ yoneda.map P.toBase) hl
      simpa only [Category.assoc, ← yoneda.map_comp, P.marking_comp_toBase, yoneda.map_id,
        Category.comp_id, hd.toBase, x, pullback.lift_snd] using hh
    have hl' := congrArg (· ≫ d.inv ≫ pullback.fst _ _) hl
    rw [ls, Category.assoc, hd.marking, Category.assoc, Iso.hom_inv_id_assoc] at hl'
    change r ≫ f = r ≫ π ≫ (A₁.marking i₁).hom
    rw [← Category.assoc, show r ≫ π = s ≫ yoneda.map (U.f i) from pullback.condition, Category.assoc]
    exact (pullback.lift_fst _ _ _).symm.trans hl'.symm
  refine ⟨π, hf.symm, ?_⟩
  have := G.mono_legs.2
  apply (cancel_mono G.right.left.hom).mp
  rw [Category.assoc, ← w, ← Category.assoc, ← hf, h]

end HodgeAtoms
