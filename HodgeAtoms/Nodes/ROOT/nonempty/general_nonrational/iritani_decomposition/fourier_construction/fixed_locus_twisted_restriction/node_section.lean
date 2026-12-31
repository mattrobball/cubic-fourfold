module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_node
public import Mathlib.Analysis.Complex.Polynomial.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Choose a chart point over the prescribed geometric fibre so that
the two node sections project to the prescribed geometric node. -/
theorem bigJFixed_node_section {Y : Scheme.{0}} {f : Y ⟶ S}
    {U V : Over S} {m n k : ℕ} {a : Fin m} {b : Fin n}
    {e : OneNodeMarks a b ≃ Fin k}
    (P : MarkedMapObject f V.hom m) (Q : MarkedMapObject f V.hom n)
    (F : MarkedMapObject f U.hom k) (v : V ⟶ U) [LocallyOfFiniteType v.left]
    (r : Over.mk (𝟙 S) ⟶ U) :
    let fam := fun {j} (M : MarkedMapObject f V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let G := (markedMapPull f k v).obj F
    let π := F.of.obj.curve.toBase
    let p := pullback.fst π v.left
    ∀ (d : OneNodeGlued a b e (fam P) (fam Q) (fam G)),
    d.baseLeft = Iso.refl V → d.baseRight = Iso.refl V →
    ∀ (x : S ⟶ F.of.obj.curve.total), x ≫ π = r.left →
    x (IsLocalRing.closedPoint ℂ) ∈ p '' (Set.range d.left ∩ Set.range d.right) →
    ∃ s : Over.mk (𝟙 S) ⟶ V, s ≫ v = r ∧
      s.left ≫ P.of.obj.curve.marking a ≫ d.left ≫ p = x ∧
      s.left ≫ Q.of.obj.curve.marking b ≫ d.right ≫ p = x := by
  intro fam G π p d bl br x hx hit
  let i := P.of.obj.curve.marking a
  let j := Q.of.obj.curve.marking b
  have po : IsPushout i j d.left d.right := by
    have h := d.isPushout
    rw [bl,br] at h
    change IsPushout (𝟙 _ ≫ i) (𝟙 _ ≫ j) _ _ at h
    rwa [Category.id_comp,Category.id_comp] at h
  have ci : IsClosedImmersion i :=
    i.isClosedImmersion_of_comp_eq_id (P.of.obj.curve.marking_comp_toBase _)
  have cj : IsClosedImmersion j :=
    j.isClosedImmersion_of_comp_eq_id (Q.of.obj.curve.marking_comp_toBase _)
  obtain ⟨cl,cr,pb,_⟩ := pushoutBasic_A4 («S» := S) po
  obtain ⟨l,t,hlt,hl⟩ := bigJFixed_chart_node p d.left d.right x hit
  let u := pb.lift l t hlt
  have hu : u ≫ i = l := pb.lift_fst _ _ _
  have eq : u ≫ i ≫ d.left ≫ p = x := by rw [← Category.assoc,hu,hl]
  have hi : d.left ≫ G.of.obj.curve.toBase = P.of.obj.curve.toBase := by
    have h := d.left_base
    rw [bl] at h
    exact h.trans (Category.comp_id _)
  have hv : u ≫ v.left = r.left := by
    have hw : p ≫ π = G.of.obj.curve.toBase ≫ v.left := pullback.condition
    have hs : i ≫ P.of.obj.curve.toBase = 𝟙 _ := P.of.obj.curve.marking_comp_toBase _
    rw [← hx,← eq,Category.assoc,Category.assoc,Category.assoc,hw,
      ← Category.assoc d.left,hi,← Category.assoc i,hs,Category.id_comp]
  have uw : u ≫ V.hom = 𝟙 _ := by
    rw [← v.w,← Category.assoc,hv]
    exact r.w
  refine ⟨Over.homMk u uw,Over.OverMorphism.ext hv,eq,?_⟩
  change u ≫ j ≫ d.right ≫ p = x
  rw [← Category.assoc j,← po.w,Category.assoc,eq]
end HodgeAtoms
