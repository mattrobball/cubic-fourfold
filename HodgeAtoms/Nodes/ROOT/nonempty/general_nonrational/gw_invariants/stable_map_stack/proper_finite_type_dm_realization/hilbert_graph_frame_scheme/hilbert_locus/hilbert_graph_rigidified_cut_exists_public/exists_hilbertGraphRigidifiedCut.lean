module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.universalPrestableMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialStable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveO1_veryAmple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import TauCeti.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
import StacksFrontier.AlgebraicGeometry.Segre.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph



local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w


local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "P" e => relativeProjectiveE Base e

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left) (d : ℕ)











end General

/-- The graph of the universal marked curve, pulled back along any morphism to the
marked incidence space, is a closed immersion. -/
theorem exists_isClosedImmersion_pullback_markedGraph {B W S Q : Scheme.{0}} {w : W ⟶ B}
    {s : S ⟶ B} {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B}
    {L : InvertibleSheaf Q} {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion)]
    [IsSeparated w] [PrestableFamily (curveToMarked D)] {Tspace : Scheme.{0}}
    (toMarked : Tspace ⟶ markedScheme D) :
    ∃ φ : pullback (curveToMarked D) toMarked ⟶
        pullback (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w)
          toMarked,
      IsClosedImmersion φ ∧
      φ ≫ pullback.fst (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w)
          toMarked =
        pullback.fst (curveToMarked D) toMarked ≫ D.markedGraph ∧
      φ ≫ pullback.snd (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w)
          toMarked =
        pullback.snd (curveToMarked D) toMarked := by
  have hmg : D.markedGraph ≫
      pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w =
      curveToMarked D := by
    calc D.markedGraph ≫
          pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w
        = (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
            D.unmarked.inclusion D.marked.forget).hom ≫
            pullback.snd (I.subschemeι ≫ pullback.fst s w)
              (markedToHilbert D.marked D.unmarked.inclusion) := by
          exact congrArg (fun f => (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
            D.unmarked.inclusion D.marked.forget).hom ≫ f) (pullback.lift_fst _ _ _)
      _ = pullback.snd (pullback.snd (I.subschemeι ≫ pullback.fst s w)
            D.unmarked.inclusion) D.marked.forget := by
          show (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
              D.unmarked.inclusion D.marked.forget).hom ≫
              pullback.snd (I.subschemeι ≫ pullback.fst s w)
                (D.marked.forget ≫ D.unmarked.inclusion) = _
          exact pullbackLeftPullbackSndIso_hom_snd _ _ _
      _ = curveToMarked D := rfl
  let φ := pullback.lift (pullback.fst (curveToMarked D) toMarked ≫ D.markedGraph)
    (pullback.snd (curveToMarked D) toMarked) (by
      rw [Category.assoc, hmg, pullback.condition])
  have hφfst : φ ≫ pullback.fst
      (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w) toMarked =
      pullback.fst (curveToMarked D) toMarked ≫ D.markedGraph :=
    pullback.lift_fst _ _ _
  have hφsnd : φ ≫ pullback.snd
      (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w) toMarked =
      pullback.snd (curveToMarked D) toMarked :=
    pullback.lift_snd _ _ _
  haveI : IsClosedImmersion D.markedGraph := D.isClosedImmersion_markedGraph
  have hmono : Mono φ := by
    refine ⟨fun {Z} f g h => ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono D.markedGraph).mp
      have h2 := congrArg (· ≫ pullback.fst _ _) h
      simpa only [Category.assoc, hφfst] using h2
    · have h2 := congrArg (· ≫ pullback.snd _ _) h
      simpa only [Category.assoc, hφsnd] using h2
  haveI := hmono
  refine ⟨φ, ?_, hφfst, hφsnd⟩
  exact Stacks.AlgebraicGeometry.isClosedImmersion_of_mono_of_isProper_of_comp
    (pullback.snd (curveToMarked D) toMarked)
    (pullback.snd (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w)
      toMarked)
    φ hφsnd

/-- Automorphisms of a fiberwise stable, trivial marked map that fix its graph are
trivial, and the stable locus inclusion is fully faithful on automorphisms. -/
theorem aut_retained_of_fiberwiseTrivial {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq) (Y : Over B) (r : W ⟶ Y.left)
    (hr : r ≫ Y.hom = w) (H : InvertibleSheaf Y.left) {Tspace : Scheme.{0}}
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion)]
    (toMarked : Tspace ⟶ markedScheme D) {T : Scheme.{0}} (a : T ⟶ Tspace)
    (Fdata : FiberwiseStableTrivial D Y r hr H (a ≫ toMarked)) :
    Function.Bijective
      ((ObjectProperty.ι (fun ξ : HodgeAtoms.Stack.MarkedMapObject Y.hom (testBase D (a ≫ toMarked)) n =>
          PrestableMap.IsStableMap ξ.of.obj)).mapAut Fdata.stable_object) ∧
    ∀ α : Aut Fdata.stable_object.obj,
      α.asIso.hom.iso.hom.hom.curve.hom ≫
        ((eqToIso (congrArg (fun G : PrestableMap (pullback.snd Y.hom (testBase D (a ≫ toMarked))) n =>
          G.curve.total) Fdata.stable_object_eq) ≪≫ Fdata.iso).hom ≫
          pullback.fst (curveToMarked D) (a ≫ toMarked) ≫ D.markedGraph) =
        ((eqToIso (congrArg (fun G : PrestableMap (pullback.snd Y.hom (testBase D (a ≫ toMarked))) n =>
          G.curve.total) Fdata.stable_object_eq) ≪≫ Fdata.iso).hom ≫
          pullback.fst (curveToMarked D) (a ≫ toMarked) ≫ D.markedGraph) →
      α = 1 := by
  refine ⟨?_, ?_⟩
  · exact ((ObjectProperty.fullyFaithfulι
      (fun ξ : HodgeAtoms.Stack.MarkedMapObject Y.hom (testBase D (a ≫ toMarked)) n =>
        PrestableMap.IsStableMap ξ.of.obj)).autMulEquivOfFullyFaithful
      Fdata.stable_object).toEquiv.bijective
  · intro α hα
    haveI : IsClosedImmersion D.markedGraph := D.isClosedImmersion_markedGraph
    set cγ : Fdata.stable_object.obj.of.obj.curve.total ≅
        pullback (curveToMarked D) (a ≫ toMarked) :=
      eqToIso (congrArg (fun G : PrestableMap (pullback.snd Y.hom (testBase D (a ≫ toMarked))) n =>
        G.curve.total) Fdata.stable_object_eq) ≪≫ Fdata.iso with hcγ
    have hγ : α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom ≫
        pullback.fst (curveToMarked D) (a ≫ toMarked) =
        cγ.hom ≫ pullback.fst (curveToMarked D) (a ≫ toMarked) := by
      apply (cancel_mono D.markedGraph).mp
      simpa only [hcγ, Category.assoc] using hα
    have hcγsnd : cγ.hom ≫ pullback.snd (curveToMarked D) (a ≫ toMarked) =
        Fdata.stable_object.obj.of.obj.curve.toBase := by
      have h1 : cγ.hom ≫ pullback.snd (curveToMarked D) (a ≫ toMarked) =
          (eqToHom (congrArg (fun G : PrestableMap (pullback.snd Y.hom
            (testBase D (a ≫ toMarked))) n => G.curve.total)
            Fdata.stable_object_eq)) ≫ Fdata.F.curve.toBase := by
        simp [hcγ, Fdata.iso_toBase]
      rw [h1]
      apply eq_of_heq
      exact (eqToHom_comp_heq ..).trans (by rw [Fdata.stable_object_eq])
    have hbase : α.asIso.hom.iso.hom.hom.curve.hom ≫
        Fdata.stable_object.obj.of.obj.curve.toBase =
        Fdata.stable_object.obj.of.obj.curve.toBase :=
      α.asIso.hom.iso.hom.hom.curve.hom_comp_toBase
    have hβfst : (cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom) ≫
        pullback.fst (curveToMarked D) (a ≫ toMarked) =
        pullback.fst (curveToMarked D) (a ≫ toMarked) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hγ]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hβsnd : (cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom) ≫
        pullback.snd (curveToMarked D) (a ≫ toMarked) =
        pullback.snd (curveToMarked D) (a ≫ toMarked) := by
      calc (cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom) ≫
            pullback.snd (curveToMarked D) (a ≫ toMarked)
          = cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫
              (cγ.hom ≫ pullback.snd (curveToMarked D) (a ≫ toMarked)) := by
            simp only [Category.assoc]
        _ = cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫
              Fdata.stable_object.obj.of.obj.curve.toBase := by rw [hcγsnd]
        _ = cγ.inv ≫ Fdata.stable_object.obj.of.obj.curve.toBase := by rw [hbase]
        _ = cγ.inv ≫ (cγ.hom ≫ pullback.snd (curveToMarked D) (a ≫ toMarked)) := by
            rw [hcγsnd]
        _ = pullback.snd (curveToMarked D) (a ≫ toMarked) := by
            simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hβ : cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom =
        𝟙 (pullback (curveToMarked D) (a ≫ toMarked)) :=
      pullback.hom_ext hβfst hβsnd
    have hcurve : α.asIso.hom.iso.hom.hom.curve.hom =
        𝟙 Fdata.stable_object.obj.of.obj.curve.total := by
      have h2 : α.asIso.hom.iso.hom.hom.curve.hom =
          cγ.hom ≫ (cγ.inv ≫ α.asIso.hom.iso.hom.hom.curve.hom ≫ cγ.hom) ≫ cγ.inv := by
        simp [Category.assoc]
      rw [h2, hβ]
      simp
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    show α.asIso.hom = 𝟙 _
    apply CategoryTheory.Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    exact hcurve

/-- The frame map on a geometric fibre of a pullback of the universal prestable map
is a closed immersion into the fibre of the ambient projective bundle, and the
pullback of the Serre twist along it is the frame twist. -/
theorem exists_frame_isClosedImmersion {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} [IsSeparated qB] (D : Loci w s I n qB L q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion)]
    (Y : Over B)
    (hVA : ∀ (K : Type 0) [Field K] (sq : Spec (.of K) ⟶ B),
      @IsVeryAmple K _ (pullback qB sq) ⟨pullback.snd qB sq⟩ ((InvertibleSheaf.pullback (pullback.fst qB sq)).obj L))
    {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
    (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
    (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
    (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T) :
    ∃ (c : pullback F'.curve.toBase t ⟶ pullback qB (t ≫ testBase D a))
      (M : InvertibleSheaf (pullback qB (t ≫ testBase D a))),
      IsClosedImmersion c ∧
      (c ≫ pullback.fst qB (t ≫ testBase D a)) =
        pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          projToP D ∧
      @IsVeryAmple K _ _ ⟨pullback.snd qB (t ≫ testBase D a)⟩ M ∧
      Nonempty ((InvertibleSheaf.pullback c).obj M ≅
        (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
          pullback.fst (curveToMarked D) a ≫ projToP D)).obj L) ∧
        (c ≫ pullback.snd qB (t ≫ testBase D a)) = pullback.snd F'.curve.toBase t := by
  have haKfr : isFramedNodalPullback qB L (I.subschemeι ≫ pullback.fst s w)
      (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
      (((t ≫ a) ≫ D.marked.forget) ≫ D.unmarked.inclusion) :=
    (D.unmarked.factors_iff _ _).mp ⟨(t ≫ a) ≫ D.marked.forget, rfl⟩
  obtain ⟨hgclosed, -, -⟩ := isFramedNodalPullback_components qB L
    (I.subschemeι ≫ pullback.fst s w) (I.subschemeι ≫ pullback.snd s w ≫ q) s
    (graph_comm w s I qB q hq) (((t ≫ a) ≫ D.marked.forget) ≫ D.unmarked.inclusion) haKfr
  set aK' := ((t ≫ a) ≫ D.marked.forget) ≫ D.unmarked.inclusion with haK'
  have hbaseeq : (aK' ≫ s) = t ≫ testBase D a := by
    simp [haK', testBase_eq, Category.assoc, markedToHilbert_def]
  have sqC : IsPullback (pullback.fst (curveToMarked D) a)
      (pullback.snd (curveToMarked D) a) (curveToMarked D) a :=
    IsPullback.of_hasPullback _ _
  have sqA : IsPullback (iso.hom ≫ pullback.fst (curveToMarked D) a) F'.curve.toBase
      (curveToMarked D) a :=
    sqC.of_iso iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Category.assoc]) (by simp [Category.assoc, ← iso_toBase]) (by simp) (by simp)
  have sq2 : IsPullback iso.hom F'.curve.toBase (pullback.snd (curveToMarked D) a) (𝟙 T) :=
    sqA.of_right (h₂₁ := 𝟙 T) (h₂₂ := a) (by rw [iso_toBase, Category.comp_id]) sqC
  have sq1 : IsPullback (pullback.fst F'.curve.toBase t) (pullback.snd F'.curve.toBase t)
      F'.curve.toBase t := IsPullback.of_hasPullback _ _
  have R1 : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom)
      (pullback.snd F'.curve.toBase t) (pullback.snd (curveToMarked D) a) t := by
    simpa using sq1.paste_horiz sq2
  have R2 : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
        pullback.fst (curveToMarked D) a) (pullback.snd F'.curve.toBase t)
      (curveToMarked D) (t ≫ a) :=
    R1.paste_horiz sqC
  have R3 : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
        pullback.fst (curveToMarked D) a ≫
        pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
          D.marked.forget)
      (pullback.snd F'.curve.toBase t)
      (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
      ((t ≫ a) ≫ D.marked.forget) :=
    R2.paste_horiz (IsPullback.of_hasPullback _ _)
  have S1c : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
        pullback.fst (curveToMarked D) a ≫
        pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
      (pullback.snd F'.curve.toBase t) (I.subschemeι ≫ pullback.fst s w)
      (((t ≫ a) ≫ D.marked.forget) ≫ D.unmarked.inclusion) :=
    R3.paste_horiz (IsPullback.of_hasPullback _ _)
  let θc := S1c.isoIsPullback (X := I.subscheme) (Y := Spec (.of K))
    (IsPullback.of_hasPullback (I.subschemeι ≫ pullback.fst s w) aK')
  have hθfst : θc.hom ≫ pullback.fst (I.subschemeι ≫ pullback.fst s w) aK' =
      pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a ≫
        pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion := by
    simp [θc]
  have hθsnd : θc.hom ≫ pullback.snd (I.subschemeι ≫ pullback.fst s w) aK' =
      pullback.snd F'.curve.toBase t := by
    simp [θc]
  haveI hgraphmono : Mono (graphPullback (I.subschemeι ≫ pullback.fst s w)
      (I.subschemeι ≫ pullback.snd s w ≫ q) s qB (graph_comm w s I qB q hq) aK') := by
    haveI := hgclosed
    infer_instance
  set c' : pullback (I.subschemeι ≫ pullback.fst s w) aK' ⟶ pullback qB (t ≫ testBase D a) :=
    pullback.lift (graphPullback (I.subschemeι ≫ pullback.fst s w)
        (I.subschemeι ≫ pullback.snd s w ≫ q) s qB (graph_comm w s I qB q hq) aK' ≫
      pullback.snd (aK' ≫ s) qB)
    (pullback.snd (I.subschemeι ≫ pullback.fst s w) aK') (by
      calc (graphPullback (I.subschemeι ≫ pullback.fst s w)
              (I.subschemeι ≫ pullback.snd s w ≫ q) s qB (graph_comm w s I qB q hq) aK' ≫
            pullback.snd (aK' ≫ s) qB) ≫ qB
          = pullback.fst (I.subschemeι ≫ pullback.fst s w) aK' ≫
              (I.subschemeι ≫ pullback.snd s w ≫ q) ≫ qB := by
            simp [graphPullback, Category.assoc]
        _ = pullback.snd (I.subschemeι ≫ pullback.fst s w) aK' ≫ (t ≫ testBase D a) := by
            rw [← hbaseeq,
              ← Category.assoc (pullback.snd (I.subschemeι ≫ pullback.fst s w) aK') aK' s,
              ← pullback.condition,
              graph_comm w s I qB q hq, ← Category.assoc]) with hc'def
  set c : pullback F'.curve.toBase t ⟶ pullback qB (t ≫ testBase D a) :=
    θc.hom ≫ c' with hcdef
  have hcfst : c ≫ pullback.fst qB (t ≫ testBase D a) =
      pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a ≫
        projToP D := by
    calc c ≫ pullback.fst qB (t ≫ testBase D a)
        = θc.hom ≫ pullback.fst (I.subschemeι ≫ pullback.fst s w) aK' ≫
            (I.subschemeι ≫ pullback.snd s w ≫ q) := by
          simp [hcdef, hc'def, graphPullback, Category.assoc, pullback.lift_fst,
            pullback.lift_snd]
      _ = pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a ≫
            projToP D := by
          have htail : pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w)
                D.unmarked.inclusion) D.marked.forget ≫
              pullback.fst (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion ≫
                I.subschemeι ≫ pullback.snd s w =
            (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion
                D.marked.forget).hom ≫
              graphPullback (I.subschemeι ≫ pullback.fst s w) (I.subschemeι ≫ pullback.snd s w) s w
                (by simp only [Category.assoc, ← pullback.condition])
                (markedToHilbert D.marked D.unmarked.inclusion) ≫
              pullback.snd (markedToHilbert D.marked D.unmarked.inclusion ≫ s) w := by
            calc pullback.fst (pullback.snd (I.subschemeι ≫ pullback.fst s w)
                    D.unmarked.inclusion) D.marked.forget ≫
                  pullback.fst (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion ≫
                    I.subschemeι ≫ pullback.snd s w
                = ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
                      D.unmarked.inclusion D.marked.forget).hom ≫
                    pullback.fst (I.subschemeι ≫ pullback.fst s w)
                      (D.marked.forget ≫ D.unmarked.inclusion)) ≫
                    (I.subschemeι ≫ pullback.snd s w) := by
                  rw [pullbackLeftPullbackSndIso_hom_fst]
                  simp only [Category.assoc]
              _ = (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
                      D.unmarked.inclusion D.marked.forget).hom ≫
                    (pullback.fst (I.subschemeι ≫ pullback.fst s w)
                      (D.marked.forget ≫ D.unmarked.inclusion) ≫
                      (I.subschemeι ≫ pullback.snd s w)) :=
                  Category.assoc _ _ _
              _ = (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
                      D.unmarked.inclusion D.marked.forget).hom ≫
                    graphPullback (I.subschemeι ≫ pullback.fst s w)
                      (I.subschemeι ≫ pullback.snd s w) s w
                      (by simp only [Category.assoc, ← pullback.condition])
                      (markedToHilbert D.marked D.unmarked.inclusion) ≫
                    pullback.snd (markedToHilbert D.marked D.unmarked.inclusion ≫ s) w := by
                  congr 1
                  rw [graphPullback]
                  exact (pullback.lift_snd _ _ _).symm
          simp only [← Category.assoc]
          rw [hθfst]
          have h2 := congrArg (· ≫ q) (congrArg (fun φ => (pullback.fst F'.curve.toBase t ≫
            iso.hom ≫ pullback.fst (curveToMarked D) a) ≫ φ) htail)
          simp only [projToP, Loci.markedGraph, Category.assoc] at h2 ⊢
          exact h2
  have hmono : Mono c := by
    have hmono' : Mono c' := by
      refine ⟨fun {Z} f g h => ?_⟩
      have hfst := congrArg (· ≫ pullback.fst qB (t ≫ testBase D a)) h
      have hsnd := congrArg (· ≫ pullback.snd qB (t ≫ testBase D a)) h
      simp only [hc'def, Category.assoc, pullback.lift_fst, pullback.lift_snd] at hfst hsnd
      apply (cancel_mono (graphPullback (I.subschemeι ≫ pullback.fst s w)
        (I.subschemeι ≫ pullback.snd s w ≫ q) s qB (graph_comm w s I qB q hq) aK')).mp
      apply pullback.hom_ext
      · simpa only [Category.assoc, graphPullback, pullback.lift_fst] using hsnd
      · simpa only [Category.assoc, graphPullback, pullback.lift_snd] using hfst
    haveI := hmono'
    rw [hcdef]
    infer_instance
  haveI : IsSeparated (pullback.snd qB (t ≫ testBase D a)) := by infer_instance
  refine ⟨c, (InvertibleSheaf.pullback (pullback.fst qB (t ≫ testBase D a))).obj L, ?_,
    hcfst, hVA K (t ≫ testBase D a), ?_, ?_⟩
  · haveI := hmono
    exact Stacks.AlgebraicGeometry.isClosedImmersion_of_mono_of_isProper_of_comp
      (pullback.snd F'.curve.toBase t)
      (pullback.snd qB (t ≫ testBase D a))
      c (by simp [hcdef, hc'def, Category.assoc, pullback.lift_snd, hθsnd])
  · exact ⟨(InvertibleSheaf.pullbackComp c
        (pullback.fst qB (t ≫ testBase D a))).app L ≪≫
      eqToIso (congrArg (fun φ : pullback F'.curve.toBase t ⟶ Q =>
        (InvertibleSheaf.pullback φ).obj L) hcfst)⟩
  · simp [hcdef, hc'def, Category.assoc, pullback.lift_snd, hθsnd]
/-- The stable-map polarization is unchanged when the map to the target is factored
through a projection, with the polarization on the factored target pulled back along it. -/
@[no_expose] noncomputable def stableMapPolarization_comp_fst_congr {S Y Z : Scheme.{0}} {n : ℕ}
    (C' : PointedPrestableFamily S n) (H : InvertibleSheaf Y) (fC : C'.total ⟶ Z)
    (g : Z ⟶ Y) :
    stableMapPolarization C' (fC ≫ g) H ≅
      stableMapPolarization C' fC ((InvertibleSheaf.pullback g).obj H) := by
  show InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct
          (schemeNodalDualizingDescent (𝟙 S) C'.toBase C'.toBase
            (Category.comp_id C'.toBase)).1
          (InvertibleSheaf.dual
            C'.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf))
        ((InvertibleSheaf.pullback _).obj
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H)) ≅
      InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct
          (schemeNodalDualizingDescent (𝟙 S) C'.toBase C'.toBase
            (Category.comp_id C'.toBase)).1
          (InvertibleSheaf.dual
            C'.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf))
        ((InvertibleSheaf.pullback _).obj
          (InvertibleSheaf.tensorProduct
            (InvertibleSheaf.tensorProduct
              ((InvertibleSheaf.pullback g).obj H) ((InvertibleSheaf.pullback g).obj H))
            ((InvertibleSheaf.pullback g).obj H)))
  exact InvertibleSheaf.tensorProductCongrRight
    (((InvertibleSheaf.pullbackComp fC g).app _).symm ≪≫
      (InvertibleSheaf.pullback fC).mapIso
        (InvertibleSheaf.pullbackTensorProductIso _ _ _ ≪≫
          InvertibleSheaf.tensorProductCongrLeft
            (InvertibleSheaf.pullbackTensorProductIso _ _ _)))

/-- The polarization identification on a fibre: fibrewise triviality of the comparison
sheaf identifies the pullback of the frame twist with the fibre polarization. -/
theorem exists_polarization_iso_of_fiberwise_trivial {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    (Y : Over B) (H : InvertibleSheaf Y.left)
    {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
    (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
    (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
    (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T)
    {c : pullback F'.curve.toBase t ⟶ pullback qB (t ≫ testBase D a)}
    {M : InvertibleSheaf (pullback qB (t ≫ testBase D a))}
    (hcM : Nonempty ((InvertibleSheaf.pullback c).obj M ≅
      (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
        pullback.fst (curveToMarked D) a ≫ projToP D)).obj Lrel))
    (htrivKt : Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
          (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
      InvertibleSheaf.trivial (pullback F'.curve.toBase t))) :
    Nonempty ((InvertibleSheaf.pullback c).obj M ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom (t ≫ testBase D a))).obj H)) := by
  obtain ⟨kiso⟩ := hcM
  obtain ⟨htrivKt⟩ := htrivKt
  have hcomp : (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
          (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
          ((InvertibleSheaf.pullback (iso.hom ≫ pullback.fst (curveToMarked D) a ≫
            projToP D)).obj Lrel))
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback
            (pullback.fst F'.curve.toBase t)).obj
          (stableMapPolarization F'.curve
            (F'.map ≫ pullback.fst Y.hom (testBase D a)) H))) := by
    simp only [comparisonSheaf_eq]
    exact InvertibleSheaf.pullbackTensorProductIso _ _ _ ≪≫
      InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso _ _)
  have htrivAB : InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
          ((InvertibleSheaf.pullback (iso.hom ≫ pullback.fst (curveToMarked D) a ≫
            projToP D)).obj Lrel))
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback
            (pullback.fst F'.curve.toBase t)).obj
          (stableMapPolarization F'.curve
            (F'.map ≫ pullback.fst Y.hom (testBase D a)) H))) ≅
      InvertibleSheaf.trivial (pullback F'.curve.toBase t) :=
    hcomp.symm ≪≫ htrivKt
  have hAB : ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        ((InvertibleSheaf.pullback (iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          projToP D)).obj Lrel)) ≅
      ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (stableMapPolarization F'.curve
          (F'.map ≫ pullback.fst Y.hom (testBase D a)) H)) :=
    (InvertibleSheaf.tensorTrivialRightIso _).symm ≪≫
      InvertibleSheaf.tensorProductCongrRight
        ((InvertibleSheaf.tensorProductComm _ _ ≪≫ InvertibleSheaf.tensorDualIso _).symm) ≪≫
      (InvertibleSheaf.tensorProductAssoc _ _ _).symm ≪≫
      InvertibleSheaf.tensorProductCongrLeft htrivAB ≪≫
      InvertibleSheaf.tensorTrivialLeftIso _
  have hpol : ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (stableMapPolarization F'.curve
          (F'.map ≫ pullback.fst Y.hom (testBase D a)) H)) ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H :=
    Stack.stableMapPolarizationPullbackIso F'.curve (F'.pullback t).curve
      (IsPullback.of_hasPullback _ _)
      (fun i => F'.curve.pullback_marking_fst t i)
      (by simp only [PrestableMap.pullback_map_fst_assoc]; exact (Category.assoc _ _ _).symm) H
  have hfC : ((F'.pullback t).map ≫
        (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom) ≫
      pullback.snd Y.hom (t ≫ testBase D a) = (F'.pullback t).curve.toBase := by
    rw [Category.assoc ((F'.pullback t).map)
        (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom
        (pullback.snd Y.hom (t ≫ testBase D a)), pullbackLeftPullbackSndIso_hom_snd]
    exact (F'.pullback t).w
  have hpol2 : stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫
          (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom (t ≫ testBase D a))).obj H) := by
    have hfst : ((F'.pullback t).map ≫
          (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom) ≫
        pullback.fst Y.hom (t ≫ testBase D a) =
      (F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
        pullback.fst Y.hom (testBase D a) := by
      rw [Category.assoc ((F'.pullback t).map)
          (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom
          (pullback.fst Y.hom (t ≫ testBase D a)), pullbackLeftPullbackSndIso_hom_fst]
    rw [← hfst]
    exact stableMapPolarization_comp_fst_congr _ _ _ _
  have hiso : Nonempty ((InvertibleSheaf.pullback c).obj M ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫
          (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom (t ≫ testBase D a))).obj H)) :=
    ⟨kiso ≪≫
      ((InvertibleSheaf.pullbackComp (pullback.fst F'.curve.toBase t)
        (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)).app Lrel).symm ≪≫
      hAB ≪≫ hpol ≪≫ hpol2⟩
  exact hiso

/-- A prestable map to the universal curve whose comparison sheaf is fibrewise trivial
is stable: fibrewise triviality gives the polarization identification needed for child C. -/
theorem isStableMap_of_fiberwiseTrivial {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} [IsSeparated qB] (D : Loci w s I n qB Lrel q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    (Y : Over B) [IsGrothendieckProjective Y.hom] [LocallyOfFinitePresentation Y.hom]
    (H : InvertibleSheaf Y.left)
    (hgenusCurve : Stack.GenusZero (curveToMarked D))
    (hframeData : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      ∃ (c : pullback F'.curve.toBase t ⟶ pullback qB (t ≫ testBase D a))
        (M : InvertibleSheaf (pullback qB (t ≫ testBase D a))),
        IsClosedImmersion c ∧
        (c ≫ pullback.fst qB (t ≫ testBase D a)) =
          pullback.fst F'.curve.toBase t ≫ iso.hom ≫
            pullback.fst (curveToMarked D) a ≫ projToP D ∧
        @IsVeryAmple K _ _ ⟨pullback.snd qB (t ≫ testBase D a)⟩ M ∧
        Nonempty ((InvertibleSheaf.pullback c).obj M ≅
          (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
            pullback.fst (curveToMarked D) a ≫ projToP D)).obj Lrel) ∧
        (c ≫ pullback.snd qB (t ≫ testBase D a)) =
          pullback.snd F'.curve.toBase t)
    {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
    (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
    (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
    (htriv : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
          (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
            (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
        InvertibleSheaf.trivial (pullback F'.curve.toBase t))) :
    PrestableMap.IsStableMap F' := by
  have hgenusF' : Stack.GenusZero F'.curve.toBase := by
    have hsq : IsPullback iso.hom F'.curve.toBase (pullback.snd (curveToMarked D) a) (𝟙 T) :=
      IsPullback.of_horiz_isIso (CommSq.mk (by rw [iso_toBase, Category.comp_id]))
    exact Stack.GenusZero.of_isPullback hsq
      (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgenusCurve)
  rw [isStableMap_iff_of_genusZero F' hgenusF']
  intro K _ _ t E hE
  obtain ⟨c, M, hcclosed, hcfst, hVA_M, hcM, hcsnd⟩ := hframeData a F' iso iso_toBase K t
  obtain ⟨htrivKt⟩ := htriv K t
  have hiso := exists_polarization_iso_of_fiberwise_trivial D Y H a F' iso iso_toBase K t hcM ⟨htrivKt⟩
  have hfC : ((F'.pullback t).map ≫
        (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom) ≫
      pullback.snd Y.hom (t ≫ testBase D a) = (F'.pullback t).curve.toBase := by
    rw [Category.assoc ((F'.pullback t).map)
        (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom
        (pullback.snd Y.hom (t ≫ testBase D a)), pullbackLeftPullbackSndIso_hom_snd]
    exact (F'.pullback t).w
  letI : (pullback Y.hom (t ≫ testBase D a)).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  letI : (pullback qB (t ≫ testBase D a)).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  haveI : IsSeparated (pullback Y.hom (t ≫ testBase D a) ↘ Spec (.of K)) :=
    (inferInstance : IsSeparated (pullback.snd Y.hom (t ≫ testBase D a)))
  haveI : LocallyOfFiniteType (pullback Y.hom (t ≫ testBase D a) ↘ Spec (.of K)) :=
    (inferInstance : LocallyOfFiniteType (pullback.snd Y.hom (t ≫ testBase D a)))
  haveI : IsClosedImmersion c := hcclosed
  exact @specialPoints_ge_three_of_polarization_pullback_isVeryAmple _ _ _ _ _ _ _ _ _ n
    (F'.pullback t).curve
    (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgenusF')
    ((F'.pullback t).map ≫ (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom) hfC
    ((InvertibleSheaf.pullback (pullback.fst Y.hom (t ≫ testBase D a))).obj H)
    c hcsnd hcclosed M hVA_M hiso E hE.mem_irreducibleComponents
    (by
      refine Iff.mpr (PrestableMap.isContractedComponent_iff (F := ⟨(F'.pullback t).curve, (F'.pullback t).map ≫ (pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom, hfC⟩)) ⟨hE.mem_irreducibleComponents, ?_⟩
      have himg := hE.subsingleton_image.image (⇑(pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom)
      show ((⇑(pullbackLeftPullbackSndIso Y.hom (testBase D a) t).hom ∘
        ⇑(F'.pullback t).map) '' E).Subsingleton
      rw [Set.image_comp]
      exact himg)

/-- Triviality of a line bundle is detected after pullback along an isomorphism. -/
theorem trivial_pullback_iff_of_iso {X Y : Scheme.{0}} (θ : X ≅ Y) (A : InvertibleSheaf X)
    (B : InvertibleSheaf Y) (Ψ : A ≅ (InvertibleSheaf.pullback θ.hom).obj B) :
    Nonempty (A ≅ InvertibleSheaf.trivial X) ↔ Nonempty (B ≅ InvertibleSheaf.trivial Y) := by
  have htrivPull : ∀ {X' Z : Scheme.{0}} (φ : X' ⟶ Z),
      (InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial Z) ≅
        InvertibleSheaf.trivial X' :=
    fun φ => ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj φ _) ≪≫
      InvertibleSheaf.pullbackTrivialObjIso φ)
  constructor
  · rintro ⟨h⟩
    exact ⟨((InvertibleSheaf.pullbackId _).app _).symm ≪≫
      eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj _) θ.inv_hom_id.symm) ≪≫
      ((InvertibleSheaf.pullbackComp θ.inv θ.hom).app _).symm ≪≫
      (InvertibleSheaf.pullback θ.inv).mapIso Ψ.symm ≪≫
      (InvertibleSheaf.pullback θ.inv).mapIso h ≪≫ htrivPull θ.inv⟩
  · rintro ⟨h⟩
    exact ⟨Ψ ≪≫ (InvertibleSheaf.pullback θ.hom).mapIso h ≪≫ htrivPull θ.hom⟩

/-- The comparison sheaf pullback along the fibre identification is the pullback of
the universal comparison sheaf along the identification of the fibres. -/
@[no_expose] noncomputable def comparisonSheaf_pullback_iso {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    (Y : Over B) (H : InvertibleSheaf Y.left) (e : ℕ) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
    (F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n)
    (eF : F.curve.total ≅ markedCurve D)
    {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
    (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
    (K : Type 0) [Field K] (t : Spec (.of K) ⟶ T)
    {θ : pullback F'.curve.toBase t ≅ pullback F.curve.toBase (t ≫ a)}
    (hθfst : θ.hom ≫ (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) =
      pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a)
    (hpol' : (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (stableMapPolarization F'.curve (F'.map ≫ pullback.fst Y.hom (testBase D a)) H) ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H)
    (hpolF : (InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
        (stableMapPolarization F.curve
          (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H) ≅
      stableMapPolarization (F.pullback (t ≫ a)).curve
        ((F.pullback (t ≫ a)).map ≫
          pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a) ≫
          pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H)
    (hpolθ : (InvertibleSheaf.pullback θ.hom).obj
        (stableMapPolarization (F.pullback (t ≫ a)).curve
          ((F.pullback (t ≫ a)).map ≫
            pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a) ≫
            pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H) ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H)
     :
    (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
          (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
      (InvertibleSheaf.pullback θ.hom).obj
        ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
          (comparisonSheaf F (eF.hom ≫ projToP D)
            (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))
            Lrel H)) := by
  have hfirst : (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        ((InvertibleSheaf.pullback (iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          projToP D)).obj Lrel) ≅
      (InvertibleSheaf.pullback θ.hom).obj
        ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
          ((InvertibleSheaf.pullback (eF.hom ≫ projToP D)).obj
            Lrel)) :=
    ((InvertibleSheaf.pullbackComp (pullback.fst F'.curve.toBase t)
        (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)).app
          Lrel) ≪≫
      eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj
        Lrel)
        (by simpa only [Category.assoc] using congrArg (· ≫ projToP D) hθfst.symm)) ≪≫
      ((InvertibleSheaf.pullbackComp θ.hom
        (pullback.fst F.curve.toBase (t ≫ a) ≫ (eF.hom ≫ projToP D))).app
          Lrel).symm ≪≫
      (InvertibleSheaf.pullback θ.hom).mapIso
        ((InvertibleSheaf.pullbackComp (pullback.fst F.curve.toBase (t ≫ a))
          (eF.hom ≫ projToP D)).app Lrel).symm
  have hsecond : (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (stableMapPolarization F'.curve (F'.map ≫ pullback.fst Y.hom (testBase D a)) H) ≅
      (InvertibleSheaf.pullback θ.hom).obj
        ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
          (stableMapPolarization F.curve
            (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H)) :=
    hpol' ≪≫ hpolθ.symm ≪≫ ((InvertibleSheaf.pullback θ.hom).mapIso hpolF).symm
  simp only [comparisonSheaf_eq]
  exact (InvertibleSheaf.pullbackTensorProductIso (pullback.fst F'.curve.toBase t) _ _ ≪≫
        InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso _ _)) ≪≫
      (InvertibleSheaf.tensorProductCongrLeft hfirst ≪≫
        InvertibleSheaf.tensorProductCongrRight
          (InvertibleSheaf.dualCongr hsecond ≪≫
            (InvertibleSheaf.pullbackDualIso _ _).symm)) ≪≫
      (InvertibleSheaf.pullbackTensorProductIso θ.hom _ _).symm ≪≫
      ((InvertibleSheaf.pullback θ.hom).mapIso
        (InvertibleSheaf.pullbackTensorProductIso (pullback.fst F.curve.toBase (t ≫ a)) _ _ ≪≫
          InvertibleSheaf.tensorProductCongrRight
            (InvertibleSheaf.pullbackDualIso _ _)).symm)
/-- The marking compatibility of the fibre identification of prestable maps. -/
theorem marking_comp_theta {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
  [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
  (Y : Over B) {T : Scheme.{0}} (a : T ⟶ markedScheme D)
  (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
  (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
  (F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n)
  (eF : F.curve.total ≅ markedCurve D)
  (K : Type 0) [Field K] (t : Spec (.of K) ⟶ T)
  (θ : pullback F'.curve.toBase t ≅ pullback F.curve.toBase (t ≫ a))
  (hθfst : θ.hom ≫ (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) =
    pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a)
  (hθsnd : θ.hom ≫ pullback.snd F.curve.toBase (t ≫ a) =
    pullback.snd F'.curve.toBase t)
  (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
  (heFmark : ∀ i, F.curve.marking i ≫ eF.hom = D.marked.sectionAt i) :
  ∀ i, (F'.pullback t).curve.marking i ≫ θ.hom =
    (𝟙 (Spec (.of K))) ≫ (F.pullback (t ≫ a)).curve.marking i := by
  intro i
  apply pullback.hom_ext
  · apply (cancel_mono eF.hom).mp
    calc (((F'.pullback t).curve.marking i ≫ θ.hom) ≫
          pullback.fst F.curve.toBase (t ≫ a)) ≫ eF.hom
        = ((F'.pullback t).curve.marking i ≫ θ.hom) ≫
            (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) :=
          Category.assoc _ _ _
      _ = (F'.pullback t).curve.marking i ≫
            (θ.hom ≫ (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom)) :=
          Category.assoc _ _ _
      _ = (F'.pullback t).curve.marking i ≫
            (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
              pullback.fst (curveToMarked D) a) :=
          congrArg _ hθfst
      _ = ((F'.pullback t).curve.marking i ≫ pullback.fst F'.curve.toBase t) ≫
            iso.hom ≫ pullback.fst (curveToMarked D) a :=
          (Category.assoc ((F'.pullback t).curve.marking i)
            (pullback.fst F'.curve.toBase t)
            (iso.hom ≫ pullback.fst (curveToMarked D) a)).symm.trans
          (Category.assoc ((F'.pullback t).curve.marking i ≫ pullback.fst F'.curve.toBase t)
            iso.hom (pullback.fst (curveToMarked D) a)).symm
      _ = (t ≫ F'.curve.marking i) ≫ iso.hom ≫
            pullback.fst (curveToMarked D) a :=
          congrArg (fun φ => φ ≫ iso.hom ≫ pullback.fst (curveToMarked D) a)
            (F'.curve.pullback_marking_fst t i)
      _ = (t ≫ (F'.curve.marking i ≫ iso.hom)) ≫
            pullback.fst (curveToMarked D) a :=
          congrArg (· ≫ pullback.fst (curveToMarked D) a) (Category.assoc t (F'.curve.marking i) iso.hom).symm
      _ = (t ≫ pulledSection D a i) ≫ pullback.fst (curveToMarked D) a :=
          congrArg (· ≫ pullback.fst (curveToMarked D) a)
            (congrArg (t ≫ ·) (iso_mark i))
      _ = t ≫ (pulledSection D a i ≫ pullback.fst (curveToMarked D) a) :=
          Category.assoc _ _ _
      _ = t ≫ (a ≫ D.marked.sectionAt i) :=
          congrArg (t ≫ ·) (pulledSection_fst D a i)
      _ = (t ≫ a) ≫ D.marked.sectionAt i := (Category.assoc _ _ _).symm
      _ = ((t ≫ a) ≫ F.curve.marking i) ≫ eF.hom := by
          rw [Category.assoc (t ≫ a) (F.curve.marking i) eF.hom, heFmark i]
      _ = ((F.pullback (t ≫ a)).curve.marking i ≫
            pullback.fst F.curve.toBase (t ≫ a)) ≫ eF.hom :=
          congrArg (· ≫ eF.hom) (F.curve.pullback_marking_fst (t ≫ a) i).symm
      _ = (((𝟙 (Spec (.of K))) ≫ (F.pullback (t ≫ a)).curve.marking i) ≫
            pullback.fst F.curve.toBase (t ≫ a)) ≫ eF.hom := by
          simp only [Category.id_comp]
  · calc ((F'.pullback t).curve.marking i ≫ θ.hom) ≫
          pullback.snd F.curve.toBase (t ≫ a)
        = (F'.pullback t).curve.marking i ≫
            (θ.hom ≫ pullback.snd F.curve.toBase (t ≫ a)) :=
          Category.assoc _ _ _
      _ = (F'.pullback t).curve.marking i ≫ pullback.snd F'.curve.toBase t :=
          congrArg _ hθsnd
      _ = ((𝟙 (Spec (.of K))) ≫ (F.pullback (t ≫ a)).curve.marking i) ≫
            pullback.snd F.curve.toBase (t ≫ a) := by
          simp only [Category.id_comp]
          exact ((F'.pullback t).curve.marking_comp_toBase i).trans
            ((F.pullback (t ≫ a)).curve.marking_comp_toBase i).symm

/-- The map compatibility of the fibre identification of prestable maps. -/
theorem map_comp_theta {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
  [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
  (Y : Over B) (H : InvertibleSheaf Y.left) (e : ℕ) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n)
  (eF : F.curve.total ≅ markedCurve D)
  (heFmap : F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))) =
    eF.hom ≫ (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫
      projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)
  {T : Scheme.{0}} (a : T ⟶ markedScheme D)
  (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
  (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
  (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
    iso.hom ≫ pullback.fst (curveToMarked D) a ≫
      (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
        D.unmarked.inclusion D.marked.forget).hom ≫
        projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)
  (K : Type 0) [Field K] (t : Spec (.of K) ⟶ T)
  (θ : pullback F'.curve.toBase t ≅ pullback F.curve.toBase (t ≫ a))
  (hθfst : θ.hom ≫ (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) =
    pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a) :
  θ.hom ≫ ((F.pullback (t ≫ a)).map ≫
      pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a) ≫
      pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) =
    (F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
      pullback.fst Y.hom (testBase D a) := (congrArg (θ.hom ≫ ·) (Category.assoc ((F.pullback (t ≫ a)).map) (pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a)) (pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))).symm).trans
  ((congrArg (θ.hom ≫ ·) (congrArg (· ≫ (pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))) (F.pullback_map_fst (t ≫ a)))).trans
  ((congrArg (θ.hom ≫ ·) (Category.assoc (pullback.fst F.curve.toBase (t ≫ a)) F.map (pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))))).trans
  ((congrArg (θ.hom ≫ pullback.fst F.curve.toBase (t ≫ a) ≫ ·) heFmap).trans
  ((congrArg (θ.hom ≫ ·) (Category.assoc (pullback.fst F.curve.toBase (t ≫ a)) eF.hom ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫ projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)).symm).trans
  (((Category.assoc θ.hom (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫ projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)).symm).trans
  ((congrArg (· ≫ ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫ projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)) hθfst).trans
  ((Category.assoc (pullback.fst F'.curve.toBase t) (iso.hom ≫ pullback.fst (curveToMarked D) a) ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫ projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)).trans
  ((congrArg (pullback.fst F'.curve.toBase t ≫ ·) (Category.assoc iso.hom (pullback.fst (curveToMarked D) a) ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
      D.unmarked.inclusion D.marked.forget).hom ≫ projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr))).trans
  ((congrArg (pullback.fst F'.curve.toBase t ≫ ·) iso_map.symm).trans
  ((Category.assoc (pullback.fst F'.curve.toBase t) F'.map (pullback.fst Y.hom (testBase D a))).symm.trans
  ((congrArg (· ≫ (pullback.fst Y.hom (testBase D a))) (F'.pullback_map_fst t).symm).trans
  (Category.assoc ((F'.pullback t).map) (pullback.fst (pullback.snd Y.hom (testBase D a)) t) (pullback.fst Y.hom (testBase D a))))))))))))))

/-- Fibrewise triviality of the comparison sheaf transports along the identification
of a prestable map over the marked incidence space with the pulled-back universal curve,
by base change of the universal prestable map. -/
theorem fiberTrivial_pullback_iff {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    (Y : Over B) (H : InvertibleSheaf Y.left) (e : ℕ) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
    (F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n)
    (eF : F.curve.total ≅ markedCurve D)
    (heFbase : eF.hom ≫ curveToMarked D = F.curve.toBase)
    (heFmark : ∀ i, F.curve.marking i ≫ eF.hom = D.marked.sectionAt i)
    (heFmap : F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))) =
      eF.hom ≫ (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
        D.unmarked.inclusion D.marked.forget).hom ≫
        projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) :
    ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
    (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
    (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
    (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
    (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
    (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
      iso.hom ≫ pullback.fst (curveToMarked D) a ≫
        (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
          D.unmarked.inclusion D.marked.forget).hom ≫
        projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y
          (r) hr)
    (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
    Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
          (F'.map ≫ pullback.fst Y.hom (testBase D a))
          Lrel H) ≅
      InvertibleSheaf.trivial (pullback F'.curve.toBase t)) ↔
    Nonempty ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
        (comparisonSheaf F (eF.hom ≫ projToP D)
          (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))
          Lrel H) ≅
      InvertibleSheaf.trivial (pullback F.curve.toBase (t ≫ a))) := by
  intro T a F' iso iso_toBase iso_mark iso_map K _ _ t
  have sqC : IsPullback (pullback.fst (curveToMarked D) a)
      (pullback.snd (curveToMarked D) a) (curveToMarked D) a :=
    IsPullback.of_hasPullback _ _
  have sqA : IsPullback (iso.hom ≫ pullback.fst (curveToMarked D) a) F'.curve.toBase
      (curveToMarked D) a :=
    sqC.of_iso iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Category.assoc]) (by simp [Category.assoc, ← iso_toBase]) (by simp) (by simp)
  have sq2 : IsPullback iso.hom F'.curve.toBase (pullback.snd (curveToMarked D) a) (𝟙 T) :=
    sqA.of_right (h₂₁ := 𝟙 T) (h₂₂ := a) (by rw [iso_toBase, Category.comp_id]) sqC
  have sqF : IsPullback eF.hom F.curve.toBase (curveToMarked D) (𝟙 (markedScheme D)) :=
    IsPullback.of_horiz_isIso (CommSq.mk (by rw [heFbase, Category.comp_id]))
  have sq1 : IsPullback (pullback.fst F'.curve.toBase t) (pullback.snd F'.curve.toBase t)
      F'.curve.toBase t := IsPullback.of_hasPullback _ _
  have R1 : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom)
      (pullback.snd F'.curve.toBase t) (pullback.snd (curveToMarked D) a) t := by
    simpa using sq1.paste_horiz sq2
  have R1F : IsPullback (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom)
      (pullback.snd F.curve.toBase (t ≫ a)) (curveToMarked D) (t ≫ a) := by
    simpa using (IsPullback.of_hasPullback F.curve.toBase (t ≫ a)).paste_horiz sqF
  have R2 : IsPullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
        pullback.fst (curveToMarked D) a) (pullback.snd F'.curve.toBase t)
      (curveToMarked D) (t ≫ a) :=
    R1.paste_horiz sqC
  let θ := R2.isoIsPullback (X := markedCurve D) (Y := Spec (.of K)) R1F
  have hθfst : θ.hom ≫ (pullback.fst F.curve.toBase (t ≫ a) ≫ eF.hom) =
      pullback.fst F'.curve.toBase t ≫ iso.hom ≫ pullback.fst (curveToMarked D) a := by
    simp [θ]
  have hθsnd : θ.hom ≫ pullback.snd F.curve.toBase (t ≫ a) =
      pullback.snd F'.curve.toBase t := by
    simp [θ]
  have hpol' : (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
        (stableMapPolarization F'.curve (F'.map ≫ pullback.fst Y.hom (testBase D a)) H) ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H :=
    Stack.stableMapPolarizationPullbackIso F'.curve (F'.pullback t).curve
      (IsPullback.of_hasPullback _ _) (fun i => F'.curve.pullback_marking_fst t i)
      (by simp only [PrestableMap.pullback_map_fst_assoc]; exact (Category.assoc _ _ _).symm) H
  have hpolF : (InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
        (stableMapPolarization F.curve
          (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H) ≅
      stableMapPolarization (F.pullback (t ≫ a)).curve
        ((F.pullback (t ≫ a)).map ≫
          pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a) ≫
          pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H :=
    Stack.stableMapPolarizationPullbackIso F.curve (F.pullback (t ≫ a)).curve
      (IsPullback.of_hasPullback _ _) (fun i => F.curve.pullback_marking_fst (t ≫ a) i)
      (by simp only [PrestableMap.pullback_map_fst_assoc]; exact (Category.assoc _ _ _).symm) H
  have hsqθ : IsPullback θ.hom (F'.pullback t).curve.toBase
      (F.pullback (t ≫ a)).curve.toBase (𝟙 (Spec (.of K))) :=
    IsPullback.of_horiz_isIso (CommSq.mk (by
      show θ.hom ≫ pullback.snd F.curve.toBase (t ≫ a) =
        pullback.snd F'.curve.toBase t ≫ 𝟙 (Spec (.of K))
      rw [hθsnd, Category.comp_id]))
  have hmarkθ := marking_comp_theta D Y a F' iso F eF K t θ hθfst hθsnd iso_mark heFmark
  have hfθ := map_comp_theta D Y H e r hr F eF heFmap a F' iso iso_map K t θ hθfst
  have hpolθ : (InvertibleSheaf.pullback θ.hom).obj
        (stableMapPolarization (F.pullback (t ≫ a)).curve
          ((F.pullback (t ≫ a)).map ≫
            pullback.fst (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) (t ≫ a) ≫
            pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) H) ≅
      stableMapPolarization (F'.pullback t).curve
        ((F'.pullback t).map ≫ pullback.fst (pullback.snd Y.hom (testBase D a)) t ≫
          pullback.fst Y.hom (testBase D a)) H :=
    Stack.stableMapPolarizationPullbackIso (F.pullback (t ≫ a)).curve (F'.pullback t).curve
      hsqθ hmarkθ hfθ H
  exact trivial_pullback_iff_of_iso θ _ _
    (comparisonSheaf_pullback_iso D Y H e r hr F eF a F' iso K t hθfst hpol' hpolF hpolθ)
/-- The representing space of the rigidified cut: maps to the open locus of the marked
incidence space where the universal comparison sheaf is fibrewise trivial correspond to
morphisms to the marked incidence space carrying a fibrewise stable trivial structure. -/
theorem exists_yoneda_equiv {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
    {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {Lrel : InvertibleSheaf Q}
    {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB Lrel q hq)
    [LocallyOfFinitePresentation (pullback.snd (I.subschemeι ≫ pullback.fst s w) D.unmarked.inclusion)]
    (Y : Over B) (H : InvertibleSheaf Y.left) (e : ℕ) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
    (d : ℕ)
    (F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n)
    (eF : F.curve.total ≅ markedCurve D)
    (U : (markedScheme D).Opens)
    (hU : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ markedScheme D),
      (∀ x : Spec (.of K), t x ∈ U) ↔
        Nonempty ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase t)).obj
            (comparisonSheaf F (eF.hom ≫ projToP D)
              (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) Lrel H) ≅
          InvertibleSheaf.trivial (pullback F.curve.toBase t)))
    (htrans : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
      (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
        iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
            D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)
      (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
          (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
            (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
        InvertibleSheaf.trivial (pullback F'.curve.toBase t)) ↔
      Nonempty ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
          (comparisonSheaf F (eF.hom ≫ projToP D)
            (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D)))) Lrel H) ≅
        InvertibleSheaf.trivial (pullback F.curve.toBase (t ≫ a))))
    (hFa : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D),
      ∃ F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n,
        F'.curve = F.curve.pullback a ∧
        (∃ e' : F'.curve.total ≅ pullback (curveToMarked D) a,
          e'.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase ∧
          (∀ i, F'.curve.marking i ≫ e'.hom = pulledSection D a i) ∧
          F'.map ≫ pullback.fst Y.hom (testBase D a) =
            e'.hom ≫ pullback.fst (curveToMarked D) a ≫
              (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
                D.unmarked.inclusion D.marked.forget).hom ≫
              projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr))
    (hstable : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
      (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
        iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
            D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr)
      (htriv : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
            (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
              (F'.map ≫ pullback.fst Y.hom (testBase D a)) Lrel H) ≅
          InvertibleSheaf.trivial (pullback F'.curve.toBase t))),
      PrestableMap.IsStableMap F')
    (hdeg : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ T),
      fiberEulerDegree (curveToMarked D)
        ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
          D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) H K (t ≫ a) =
        (d : ℤ))
    (hgenusF : Stack.GenusZero F.curve.toBase) :
    ∀ (T : Scheme.{0}),
      ∃ e : (yoneda.obj U.toScheme).obj (op T) ≃
          { a : T ⟶ markedScheme D //
            Nonempty (FiberwiseStableTrivial D Y r hr H a) ∧
            ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
              fiberEulerDegree (curveToMarked D)
                ((pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst s w)
                  D.unmarked.inclusion D.marked.forget).hom ≫
                  projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) H K
                (t ≫ a) = (d : ℤ) },
        ∀ f : (yoneda.obj U.toScheme).obj (op T), (e f).1 = f ≫ U.ι := by
  intro T
  refine ⟨⟨fun f => ⟨f ≫ U.ι, ?_, ?_⟩, fun q => ?_, ?_, ?_⟩, fun f => rfl⟩
  · obtain ⟨F', hcurve, e', he'base, he'mark, he'map⟩ := hFa (f ≫ U.ι)
    have htrivF' : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
            (comparisonSheaf F'
              (e'.hom ≫ pullback.fst (curveToMarked D) (f ≫ U.ι) ≫ projToP D)
              (F'.map ≫ pullback.fst Y.hom (testBase D (f ≫ U.ι)))
              Lrel H) ≅
          InvertibleSheaf.trivial (pullback F'.curve.toBase t)) := by
      intro K _ _ t
      exact (htrans (f ≫ U.ι) F' e' he'base he'mark he'map K t).mpr
        ((hU K (t ≫ (f ≫ U.ι))).mp (fun x => by
          simp only [Scheme.Hom.comp_apply]
          exact ((t ≫ f) x).2))
    have hgenusF' : Stack.GenusZero F'.curve.toBase := by
      rw [hcurve]
      exact Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgenusF
    exact ⟨⟨F', e', he'base, he'mark, he'map,
      ⟨⟨⟨F', hgenusF'⟩⟩,
        hstable (f ≫ U.ι) F' e' he'base he'mark he'map htrivF'⟩,
      rfl, htrivF'⟩⟩
  · intro K _ _ t
    exact hdeg (f ≫ U.ι) K t
  · obtain ⟨a, h1, -⟩ := q
    let Fdata := Classical.choice h1
    refine AlgebraicGeometry.IsOpenImmersion.lift U.ι a (fun z hz => ?_)
    obtain ⟨y, rfl⟩ := hz
    set K := AlgebraicClosure (T.residueField y) with hKdef
    set t' : Spec (.of K) ⟶ T :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.residueField y) K)) ≫ T.fromSpecResidueField y with ht'def
    have hmem : ∀ x : Spec (.of K), (t' ≫ a) x ∈ U := by
      intro x
      exact ((hU K (t' ≫ a)).mpr
        ((htrans a Fdata.F Fdata.iso Fdata.iso_toBase Fdata.iso_mark
          Fdata.iso_map K t').mp (Fdata.trivial_fiber K t'))) x
    have hx := hmem (default : Spec (.of K))
    have hpoint : t' (default : Spec (.of K)) = y :=
      Scheme.fromSpecResidueField_apply y _
    rw [← hpoint]
    exact ⟨⟨a (t' (default : Spec (.of K))), hx⟩, rfl⟩
  · intro f
    exact (cancel_mono U.ι).mp
      (AlgebraicGeometry.IsOpenImmersion.lift_fac U.ι (f ≫ U.ι) _)
  · intro q
    obtain ⟨a, -, -⟩ := q
    apply Subtype.ext
    exact AlgebraicGeometry.IsOpenImmersion.lift_fac U.ι a _

/-- The rigidified cut of the marked incidence space exists. -/
@[blueprint "hilbert_graph_rigidified_cut_exists"]
theorem exists_hilbertGraphRigidifiedCut
    (Y : Over Base) [IsGrothendieckProjective Y.hom]
    [LocallyOfFinitePresentation Y.hom]
    (H : InvertibleSheaf Y.left) (hH : (LineBundleClass.mk H).IsAmple)
    (n d : ℕ) (he : 3 ≤ 3 * d + n) :
    let e := 3 * d + n - 2
    let D := hilbertGraphLoci Y H hH n d he
    let r := pullback.snd (P e).hom Y.hom
    letI := D.unmarked.locallyOfFinitePresentation
    Nonempty (HilbertGraphRigidifiedCut D Y r
      (pullback.condition (f := (P e).hom) (g := Y.hom)).symm H d) := by
  intro e D
  haveI := D.unmarked.locallyOfFinitePresentation
  set Pf := relativeProjectiveE Base e with hPfDef
  set Ws := pullback Pf.hom Y.hom with hWsDef
  set q := pullback.fst Pf.hom Y.hom with hqDef
  set w := q ≫ Pf.hom with hwDef
  haveI : IsGrothendieckProjective Pf.hom := (relativeProjectiveE_package Base e).1
  haveI : LocallyOfFinitePresentation Pf.hom := (relativeProjectiveE_package Base e).2.1
  haveI : IsGrothendieckProjective w := ambientProjective Pf Y
  haveI : LocallyOfFinitePresentation w := ambientLocallyOfFinitePresentation Pf Y
  haveI : IsProper w := inferInstance
  set L₁ := (InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base e) with hL1Def
  set L₂ := (InvertibleSheaf.pullback (pullback.snd Pf.hom Y.hom)).obj H with hL2Def
  set poly := graphPolynomial (R := ℚ) e d with hpolyDef
  have hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂) :=
    ambientTensorRelativelyAmple e Y H hH
  set Hs := bihomogeneousHilbertScheme Ws w L₁ L₂ hA poly with hHsDef
  set I : (pullback Hs.hom w).IdealSheafData := (universalIdeal Ws w L₁ L₂ hA poly).val with hIDef
  obtain ⟨hdeg, hConn⟩ := hilbertGraphLoci_fiberDegree_and_connected Y H hH n d he
  obtain ⟨F, eF, heFbase, heFmark, heFmap, hFa⟩ := exists_prestableMapData D Y
    (pullback.snd Pf.hom Y.hom) (pullback.condition (f := Pf.hom) (g := Y.hom)).symm hConn
  have hHsfin := bihomogeneousHilbertScheme_locallyOfFiniteType_and_quasiCompact Ws w L₁ L₂ hA poly
  haveI := hHsfin.1
  haveI := hHsfin.2
  haveI : IsImmersion D.unmarked.inclusion := D.unmarked.isImmersion
  have hbase : ∀ (m : ℕ) {Z S : Scheme.{0}} (π : Z ⟶ S) [IsProper π],
      IsProper (WidePullback.base fun _ : Fin m => π) := by
    intro m
    induction m with
    | zero =>
      intro Z S π _
      have hlim : IsLimit (WidePullbackShape.mkCone (𝟙 S) (fun i : Fin 0 => i.elim0)
          (fun i : Fin 0 => i.elim0) :
          Cone (WidePullbackShape.wideCospan S (fun _ : Fin 0 => Z) (fun _ => π))) :=
        IsLimit.mk (fun {s} => s.π.app Option.none)
          (fun {s} j => by
            cases j with
            | none => exact Category.comp_id _
            | some j => exact j.elim0)
          (fun {s} φ hφ => by
            simp only [WidePullbackShape.mkCone_π_app] at hφ
            simpa using hφ Option.none)
      have hiso : IsIso (WidePullback.base fun _ : Fin 0 => π) := by
        haveI := hlim
        show IsIso ((Limits.limit.cone
          (WidePullbackShape.wideCospan S (fun _ : Fin 0 => Z) (fun _ => π))).π.app
          Option.none)
        rw [← IsLimit.conePointUniqueUpToIso_hom_comp
          (Limits.limit.isLimit (WidePullbackShape.wideCospan S
            (fun _ : Fin 0 => Z) (fun _ => π))) hlim Option.none]
        simpa using (inferInstanceAs (IsIso
          (IsLimit.conePointUniqueUpToIso
            (Limits.limit.isLimit (WidePullbackShape.wideCospan S
              (fun _ : Fin 0 => Z) (fun _ => π))) hlim).hom))
      infer_instance
    | succ m ih =>
      intro Z S π _
      let E : widePullback S (fun _ : Fin (m + 1) => Z) (fun _ => π) ≅
          pullback (WidePullback.base fun _ : Fin m => π) π :=
        { hom := pullback.lift
            (WidePullback.lift (WidePullback.base fun _ : Fin (m + 1) => π)
              (fun j => WidePullback.π _ (Fin.castSucc j))
              (fun j => WidePullback.π_arrow _ _))
            (WidePullback.π _ (Fin.last m))
            (by rw [WidePullback.lift_base, WidePullback.π_arrow])
          inv := WidePullback.lift (pullback.fst (WidePullback.base fun _ : Fin m => π) π ≫
              WidePullback.base fun _ : Fin m => π)
            (fun i => Fin.lastCases (motive := fun _ : Fin (m + 1) =>
              pullback (WidePullback.base fun _ : Fin m => π) π ⟶ Z)
              (pullback.snd (WidePullback.base fun _ : Fin m => π) π) (fun j => pullback.fst _ _ ≫ WidePullback.π _ j) i)
            (fun i => Fin.lastCases (motive := fun i : Fin (m + 1) =>
              (Fin.lastCases (motive := fun _ : Fin (m + 1) =>
                pullback (WidePullback.base fun _ : Fin m => π) π ⟶ Z)
                (pullback.snd (WidePullback.base fun _ : Fin m => π) π) (fun j => pullback.fst _ _ ≫ WidePullback.π _ j) i) ≫ π =
                pullback.fst (WidePullback.base fun _ : Fin m => π) π ≫ WidePullback.base fun _ : Fin m => π)
              (by simp [pullback.condition])
              (fun j => by simp [WidePullback.π_arrow, Category.assoc]) i)
          hom_inv_id := by
            apply WidePullback.hom_ext
            · intro j
              refine Fin.lastCases ?_ ?_ j
              · simp [Category.assoc, pullback.lift_snd, WidePullback.lift_π]
              · intro k
                simp [Category.assoc, pullback.lift_fst, WidePullback.lift_π]
            · simp [Category.assoc, pullback.lift_fst, WidePullback.lift_base]
          inv_hom_id := by
            apply pullback.hom_ext
            · apply WidePullback.hom_ext
              · intro j
                simp [Category.assoc, WidePullback.lift_π, pullback.lift_fst]
              · simp [Category.assoc, WidePullback.lift_base, pullback.lift_fst]
            · simp [WidePullback.lift_π, pullback.lift_snd] }
      have hbase_eq : WidePullback.base (fun _ : Fin (m + 1) => π) =
          E.hom ≫ pullback.fst _ _ ≫ WidePullback.base (fun _ : Fin m => π) := by
        have hlift := WidePullback.lift_base (fun _ : Fin m => π)
          (WidePullback.base fun _ : Fin (m + 1) => π)
          (fun j => WidePullback.π (fun _ : Fin (m + 1) => π) (Fin.castSucc j))
          (fun j => WidePullback.π_arrow (fun _ : Fin (m + 1) => π) (Fin.castSucc j))
        rw [← hlift]
        simp [E]
      rw [hbase_eq]
      haveI : IsIso E.hom := ⟨E.inv, E.hom_inv_id, E.inv_hom_id⟩
      haveI : IsProper (WidePullback.base fun _ : Fin m => π) := ih π
      infer_instance
  haveI : IsProper (pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w)
      D.unmarked.inclusion) := inferInstance
  haveI : IsProper (WidePullback.base fun _ : Fin n =>
      pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w) D.unmarked.inclusion) :=
    hbase n _
  haveI : AlgebraicGeometry.IsNoetherian Hs.left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType Hs.hom
  haveI : QuasiCompact D.unmarked.inclusion := by
    haveI : IsImmersion D.unmarked.inclusion := D.unmarked.isImmersion
    rw [quasiCompact_iff_forall_isAffineOpen]
    intro U hU
    rw [TopologicalSpace.Opens.map_coe, ← Set.preimage_inter_range]
    apply D.unmarked.inclusion.isEmbedding.isInducing.isCompact_preimage'
    · apply (TopologicalSpace.noetherianSpace_set_iff _).mp
      · convert! noetherianSpace_of_isAffineOpen U hU
        apply IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  haveI : AlgebraicGeometry.IsNoetherian D.unmarked.space :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType D.unmarked.inclusion
  haveI : AlgebraicGeometry.IsNoetherian
      (TauCeti.AlgebraicGeometry.sectionTupleScheme
        (pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w) D.unmarked.inclusion) (Fin n)) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
      (WidePullback.base fun _ : Fin n =>
        pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w) D.unmarked.inclusion)
  haveI hfinMarkedLFT : LocallyOfFiniteType
      (markedToHilbert D.marked D.unmarked.inclusion ≫ Hs.hom) := by
    rw [markedToHilbert_def]
    show LocallyOfFiniteType ((D.marked.locus.ι ≫
      WidePullback.base fun _ : Fin n =>
        pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w) D.unmarked.inclusion) ≫
      D.unmarked.inclusion ≫ Hs.hom)
    infer_instance
  haveI hfinMarkedQC : QuasiCompact
      (markedToHilbert D.marked D.unmarked.inclusion ≫ Hs.hom) := by
    rw [markedToHilbert_def]
    show QuasiCompact ((D.marked.locus.ι ≫
      WidePullback.base fun _ : Fin n =>
        pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w) D.unmarked.inclusion) ≫
      D.unmarked.inclusion ≫ Hs.hom)
    infer_instance
  haveI : IsLocallyNoetherian (markedScheme D) :=
    LocallyOfFiniteType.isLocallyNoetherian (markedToHilbert D.marked D.unmarked.inclusion ≫ Hs.hom)
  have hfr := (D.unmarked.factors_iff D.unmarked.space D.unmarked.inclusion).mp
    ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨-, hnodalπL, hgenusπL⟩ := isFramedNodalPullback_components Pf.hom
    (relativeProjectiveO1 Base e) (I.subschemeι ≫ pullback.fst Hs.hom w)
    (I.subschemeι ≫ pullback.snd Hs.hom w ≫ q) Hs.hom (graph_comm w Hs.hom I Pf.hom q rfl)
    D.unmarked.inclusion hfr
  haveI : PrestableFamily (pullback.snd (I.subschemeι ≫ pullback.fst Hs.hom w)
      D.unmarked.inclusion) :=
    { atWorstNodalOfRelativeDimensionOne := hnodalπL }
  haveI : PrestableFamily (curveToMarked D) := inferInstance
  have hgenusCurve : Stack.GenusZero (curveToMarked D) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) hgenusπL
  have hgenusF : Stack.GenusZero F.curve.toBase :=
    Stack.GenusZero.of_isPullback
      (IsPullback.of_horiz_isIso (CommSq.mk (by rw [heFbase, Category.comp_id]))) hgenusCurve
  obtain ⟨U, hU⟩ := exists_opens_fiber_trivial_iff F.curve.toBase hgenusF
    (comparisonSheaf F (eF.hom ≫ projToP D)
      (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))
      (relativeProjectiveO1 Base e) H)
  have htrans : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
      (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
        iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst Hs.hom w)
            D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w Hs.hom I (markedToHilbert D.marked D.unmarked.inclusion) Y
            (pullback.snd Pf.hom Y.hom) (pullback.condition (f := Pf.hom) (g := Y.hom)).symm)
      (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
          (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
            (F'.map ≫ pullback.fst Y.hom (testBase D a))
            (relativeProjectiveO1 Base e) H) ≅
        InvertibleSheaf.trivial (pullback F'.curve.toBase t)) ↔
      Nonempty ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase (t ≫ a))).obj
          (comparisonSheaf F (eF.hom ≫ projToP D)
            (F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))))
            (relativeProjectiveO1 Base e) H) ≅
        InvertibleSheaf.trivial (pullback F.curve.toBase (t ≫ a))) :=
    fun {T} a F' iso iso_toBase iso_mark iso_map K _ _ t =>
      fiberTrivial_pullback_iff D Y H e (pullback.snd Pf.hom Y.hom)
        (pullback.condition (f := Pf.hom) (g := Y.hom)).symm F eF heFbase heFmark heFmap
        a F' iso iso_toBase iso_mark iso_map K t
  have hframe : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
      ∃ (c : pullback F'.curve.toBase t ⟶ pullback Pf.hom (t ≫ testBase D a))
        (M : InvertibleSheaf (pullback Pf.hom (t ≫ testBase D a))),
        IsClosedImmersion c ∧
        (c ≫ pullback.fst Pf.hom (t ≫ testBase D a)) =
          pullback.fst F'.curve.toBase t ≫ iso.hom ≫
            pullback.fst (curveToMarked D) a ≫ projToP D ∧
        @IsVeryAmple K _ _ ⟨pullback.snd Pf.hom (t ≫ testBase D a)⟩ M ∧
        Nonempty ((InvertibleSheaf.pullback c).obj M ≅
          (InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t ≫ iso.hom ≫
            pullback.fst (curveToMarked D) a ≫ projToP D)).obj
            (relativeProjectiveO1 Base e)) ∧
        (c ≫ pullback.snd Pf.hom (t ≫ testBase D a)) =
          pullback.snd F'.curve.toBase t := by
    intro T a F' iso iso_toBase K _ _ t
    exact exists_frame_isClosedImmersion D Y
      (fun K _ sq => isVeryAmple_pullback_relativeProjectiveO1 e K sq) a F' iso iso_toBase K t
  have hstable : ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D)
      (F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n)
      (iso : F'.curve.total ≅ pullback (curveToMarked D) a)
      (iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase)
      (iso_mark : ∀ i, F'.curve.marking i ≫ iso.hom = pulledSection D a i)
      (iso_map : F'.map ≫ pullback.fst Y.hom (testBase D a) =
        iso.hom ≫ pullback.fst (curveToMarked D) a ≫
          (pullbackLeftPullbackSndIso (I.subschemeι ≫ pullback.fst Hs.hom w)
            D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w Hs.hom I (markedToHilbert D.marked D.unmarked.inclusion) Y
            (pullback.snd Pf.hom Y.hom) (pullback.condition (f := Pf.hom) (g := Y.hom)).symm)
      (htriv : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst F'.curve.toBase t)).obj
            (comparisonSheaf F' (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
              (F'.map ≫ pullback.fst Y.hom (testBase D a))
              (relativeProjectiveO1 Base e) H) ≅
          InvertibleSheaf.trivial (pullback F'.curve.toBase t))),
      PrestableMap.IsStableMap F' :=
    fun {T} a F' iso iso_toBase _iso_mark _iso_map htriv =>
      isStableMap_of_fiberwiseTrivial D Y H hgenusCurve hframe a F' iso iso_toBase htriv
  refine ⟨{ space := U.toScheme
            toMarked := U.ι
            locallyOfFiniteType_over_base := by
              haveI := hfinMarkedLFT
              infer_instance
            quasiCompact_over_base := by
              haveI := hfinMarkedQC
              infer_instance
            mono_toMarked := inferInstance
            yoneda_factors := exists_yoneda_equiv D Y H e (pullback.snd Pf.hom Y.hom)
              (pullback.condition (f := Pf.hom) (g := Y.hom)).symm d F eF U hU htrans hFa
              hstable hdeg hgenusF
            marking := fun i => pulledSection D U.ι i
            marking_eq := fun i => rfl
            embedding_retained := exists_isClosedImmersion_pullback_markedGraph D U.ι
            degree_d := by
              intro K _ _ p
              exact hdeg U.ι K p
            aut_retained := fun {T} a Fdata =>
              aut_retained_of_fiberwiseTrivial D Y (pullback.snd Pf.hom Y.hom)
                (pullback.condition (f := Pf.hom) (g := Y.hom)).symm H U.ι a Fdata
            baseChange := by
              intro T' T g a
              exact ⟨(pullbackLeftPullbackSndIso (curveToMarked D) (a ≫ U.ι) g).symm⟩ }⟩

end HodgeAtoms.HilbertGraph
