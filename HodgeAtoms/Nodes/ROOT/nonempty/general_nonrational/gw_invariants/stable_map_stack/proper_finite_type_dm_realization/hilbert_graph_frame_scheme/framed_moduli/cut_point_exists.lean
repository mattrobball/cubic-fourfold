module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_curve_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.stable_trivial_point

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} {D : Loci w s I n qB O1 q hq}
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  {Y : Over B} {r : W ⟶ Y.left} {hr : r ≫ Y.hom = w} {H : InvertibleSheaf Y.left}

/-- A stable map of degree `d` whose curve is the pullback of the universal embedded family along a
framed point of the Hilbert scheme, and whose polarization is the pullback of the line bundle of the
frame space, is the pullback of the universal stable map along a point of the rigidified locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_exists"]
theorem exists_cut_point {d : ℕ} (cut : HilbertGraphRigidifiedCut D Y r hr H d)
    (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
    {T : Scheme.{0}} (t₀ : T ⟶ B) (v : Stack.MarkedMapObject Y.hom t₀ n)
    (hv : PrestableMap.IsStableMap v.of.obj)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ T),
      fiberEulerDegree v.of.obj.curve.toBase (v.of.obj.map ≫ pullback.fst Y.hom t₀) H K y = (d : ℤ))
    (a₀ : T ⟶ S) (ha₀ : a₀ ≫ s = t₀)
    (hfr : isFramedNodalPullback qB O1 (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w ≫ q) s
      (graph_comm w s I qB q hq) a₀)
    (γ : v.of.obj.curve.total ⟶ I.subscheme)
    (hγ : IsPullback γ v.of.obj.curve.toBase (πΓ(I, s, w)) a₀)
    (jP : v.of.obj.curve.total ⟶ Q) (hjP : γ ≫ I.subschemeι ≫ pullback.snd s w ≫ q = jP)
    (hjY : γ ≫ I.subschemeι ≫ pullback.snd s w ≫ r = v.of.obj.map ≫ pullback.fst Y.hom t₀)
    (θ : (InvertibleSheaf.pullback jP).obj O1 ≅
      stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst Y.hom t₀) H) :
    ∃ (a₁ : T ⟶ cut.space) (_ : a₁ ≫ testBase D cut.toMarked = t₀)
      (t : v.of.obj.curve.total ⟶ U.F.curve.total),
      IsPullback t v.of.obj.curve.toBase U.F.curve.toBase a₁ ∧
      (∀ i, v.of.obj.curve.marking i ≫ t = a₁ ≫ U.F.curve.marking i) ∧
      t ≫ U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) =
        v.of.obj.map ≫ pullback.fst Y.hom t₀ ∧
      t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D = jP := by
  obtain ⟨a, ha, c, hc, hcγ, hσ⟩ := exists_markedScheme_point D a₀ hfr v.of.obj.curve.toBase γ hγ
    v.of.obj.curve.marking v.of.obj.curve.marking_comp_toBase v.of.obj.curve.pairwise_disjoint_range
    v.of.obj.curve.range_marking_subset_smoothLocus
  obtain rfl : t₀ = testBase D a := by
    rw [testBase_def, ← ha₀, ← ha, Category.assoc]
  have hcγ' : ∀ {Z : Scheme.{0}} (g : I.subscheme ⟶ Z),
      c ≫ pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ≫
        pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫ g = γ ≫ g := by
    intro Z g
    rw [← hcγ]
    simp only [Category.assoc]
  have hcP : c ≫ projToP D = jP := by
    rw [projToP_eq, hcγ', hjP]
  have hcY := (hcγ' (I.subschemeι ≫ pullback.snd s w ≫ r)).trans hjY
  subst hcP
  have hF := nonempty_fiberwiseStableTrivial D Y r hr H a v hv c hc hσ hcY θ
  obtain ⟨e, he⟩ := cut.yoneda_factors T
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : T ⟶ cut.space, a₁ ≫ cut.toMarked = a := by
    refine ⟨e.symm ⟨a, hF, fun K _ _ y => ?_⟩, ?_⟩
    · exact (fiberEulerDegree_of_isPullback D Y r hr H a _ c hc _ hcY K y).trans (hdeg K y)
    · refine (he _).symm.trans ?_
      rw [e.apply_symm_apply]
  have sq := U.isPullback_curve
  have hw : c ≫ curveToMarked D = (v.of.obj.curve.toBase ≫ a₁) ≫ cut.toMarked := by
    rw [Category.assoc, ha₁]
    exact hc.w
  let t : v.of.obj.curve.total ⟶ U.F.curve.total := sq.lift c (v.of.obj.curve.toBase ≫ a₁) hw
  have ht₁ : t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked = c := sq.lift_fst _ _ _
  have ht₂ : t ≫ U.F.curve.toBase = v.of.obj.curve.toBase ≫ a₁ := sq.lift_snd _ _ _
  have ht₁' : ∀ {Z : Scheme.{0}} (g : markedCurve D ⟶ Z),
      t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ g = c ≫ g := by
    intro Z g
    rw [← ht₁]
    simp only [Category.assoc]
  refine ⟨a₁, ?_, t, ?_, fun i => ?_, ?_, ht₁' _⟩
  · rw [testBase_def, testBase_def, ← Category.assoc, ha₁]
  · refine IsPullback.of_right ?_ ht₂ sq
    rw [ht₁, ha₁]
    exact hc
  · refine sq.hom_ext ?_ ?_
    · have h1 : U.F.curve.marking i ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked =
          cut.toMarked ≫ D.marked.sectionAt i := by
        rw [← pulledSection_fst D cut.toMarked i, ← U.iso_mark i]
        exact (Category.assoc _ _ _).symm
      simp only [Category.assoc, ht₁, h1, hσ i]
      exact (congrArg (· ≫ D.marked.sectionAt i) ha₁.symm).trans
        (Category.assoc a₁ cut.toMarked (D.marked.sectionAt i))
    · rw [Category.assoc, Category.assoc, ht₂, ← Category.assoc,
        PointedPrestableFamily.marking_comp_toBase, PointedPrestableFamily.marking_comp_toBase,
        Category.id_comp, Category.comp_id]
  · rw [U.iso_map, marked_projToY_eq, ht₁']
    exact hcY

end HodgeAtoms.HilbertGraph
