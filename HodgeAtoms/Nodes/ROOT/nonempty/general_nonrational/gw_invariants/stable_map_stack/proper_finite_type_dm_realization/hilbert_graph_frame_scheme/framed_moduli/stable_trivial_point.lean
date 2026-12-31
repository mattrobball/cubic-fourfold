module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_curve_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w) (H : InvertibleSheaf Y.left)

/-- A stable marked map whose curve is cartesian over the universal marked curve, compatibly with
markings and maps, and whose polarization is the pullback of the line bundle of the frame space, is
a fibrewise stable and trivial package over the marked graph locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.stable_trivial_point"]
theorem nonempty_fiberwiseStableTrivial {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (v : Stack.MarkedMapObject Y.hom (testBase D a) n)
    (hv : PrestableMap.IsStableMap v.of.obj) (c : v.of.obj.curve.total ⟶ markedCurve D)
    (hc : IsPullback c v.of.obj.curve.toBase (curveToMarked D) a)
    (hmark : ∀ i, v.of.obj.curve.marking i ≫ c = a ≫ D.marked.sectionAt i)
    (hmap : c ≫ pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ≫
      pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫ I.subschemeι ≫ pullback.snd s w ≫ r =
      v.of.obj.map ≫ pullback.fst Y.hom (testBase D a))
    (θ : (InvertibleSheaf.pullback (c ≫ projToP D)).obj O1 ≅
      stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst Y.hom (testBase D a)) H) :
    Nonempty (FiberwiseStableTrivial D Y r hr H a) := by
  let ι : v.of.obj.curve.total ≅ pullback (curveToMarked D) a := hc.isoPullback
  have hι₁ : ι.hom ≫ pullback.fst (curveToMarked D) a = c := hc.isoPullback_hom_fst
  have hι₂ : ι.hom ≫ pullback.snd (curveToMarked D) a = v.of.obj.curve.toBase :=
    hc.isoPullback_hom_snd
  have hP : ι.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D = c ≫ projToP D := by
    rw [← hι₁]
    exact (Category.assoc _ _ _).symm
  refine ⟨
    { F := v.of.obj
      iso := ι
      iso_toBase := hι₂
      iso_mark := fun i => ?_
      iso_map := ?_
      stable_object := ⟨v, hv⟩
      stable_object_eq := rfl
      trivial_fiber := fun K _ _ t => ?_ }⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hι₁, hmark i, pulledSection_fst]
    · rw [Category.assoc, hι₂, pulledSection_snd, PointedPrestableFamily.marking_comp_toBase]
  · rw [marked_projToY_eq, ← hmap, ← hι₁]
    exact Category.assoc _ _ _
  · have e : comparisonSheaf v.of.obj
        (ι.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
        (v.of.obj.map ≫ pullback.fst Y.hom (testBase D a)) O1 H ≅
        InvertibleSheaf.trivial v.of.obj.curve.total := by
      rw [hP, comparisonSheaf_eq]
      exact InvertibleSheaf.tensorProductCongrLeft θ ≪≫ InvertibleSheaf.tensorDualIso _
    exact ⟨(InvertibleSheaf.pullback _).mapIso e ≪≫ InvertibleSheaf.pullbackTrivialIso _⟩

/-- The degree of a marked map whose curve is cartesian over the universal marked curve is the
degree of the universal curve at the image point. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point_degree"]
theorem fiberEulerDegree_of_isPullback {T C : Scheme.{0}} (a : T ⟶ markedScheme D) (πC : C ⟶ T)
    (c : C ⟶ markedCurve D) (hc : IsPullback c πC (curveToMarked D) a) (f : C ⟶ Y.left)
    (hmap : c ≫ pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget ≫
      pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫ I.subschemeι ≫ pullback.snd s w ≫ r = f)
    (K : Type) [Field K] (t : Spec (.of K) ⟶ T) :
    fiberEulerDegree (curveToMarked D)
      ((pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion D.marked.forget).hom ≫
        projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) H K (t ≫ a) =
      fiberEulerDegree πC f H K t := by
  let ι : C ≅ pullback (curveToMarked D) a := hc.isoPullback
  have hι₁ : ι.hom ≫ pullback.fst (curveToMarked D) a = c := hc.isoPullback_hom_fst
  have hι₂ : ι.hom ≫ pullback.snd (curveToMarked D) a = πC := hc.isoPullback_hom_snd
  rw [← fiberEulerDegree_pullback, marked_projToY_eq]
  refine (fiberEulerDegree_of_iso_total ι _ _ H K t).symm.trans ?_
  rw [hι₂, ← hmap, ← hι₁]
  simp only [Category.assoc]

end HodgeAtoms.HilbertGraph
