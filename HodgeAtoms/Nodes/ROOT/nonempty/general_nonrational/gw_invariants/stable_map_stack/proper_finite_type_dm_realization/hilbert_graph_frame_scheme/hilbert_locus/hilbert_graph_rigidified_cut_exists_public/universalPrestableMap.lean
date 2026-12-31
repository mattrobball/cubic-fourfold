module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.FiberwiseStableTrivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  [IsProper w]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left)

/-- The universal marked curve over the marked incidence space, with its tautological
sections, is a prestable map to `Y`, and every pullback along a test morphism to the
marked incidence space is identified with the pulled-back curve. This is the prestable-map
data of `FiberwiseStableTrivial` with the stability and triviality conclusions removed. -/
@[blueprint "hilbert_graph_universal_prestable_map"]
theorem exists_prestableMapData
    (hConn : GeometricallyConnected (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)) :
    ∃ F : PrestableMap (pullback.snd Y.hom (testBase D (𝟙 (markedScheme D)))) n,
      ∃ e : F.curve.total ≅ markedCurve D,
      e.hom ≫ curveToMarked D = F.curve.toBase ∧
      (∀ i, F.curve.marking i ≫ e.hom = D.marked.sectionAt i) ∧
      F.map ≫ pullback.fst Y.hom (testBase D (𝟙 (markedScheme D))) =
        e.hom ≫ (pullbackLeftPullbackSndIso (πΓ(I, s, w))
          D.unmarked.inclusion D.marked.forget).hom ≫
          projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr ∧
      ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D),
        ∃ F' : PrestableMap (pullback.snd Y.hom (testBase D a)) n,
          F'.curve = F.curve.pullback a ∧
          (∃ e : F'.curve.total ≅ pullback (curveToMarked D) a,
            e.hom ≫ pullback.snd (curveToMarked D) a = F'.curve.toBase ∧
            (∀ i, F'.curve.marking i ≫ e.hom = pulledSection D a i) ∧
            F'.map ≫ pullback.fst Y.hom (testBase D a) =
              e.hom ≫ pullback.fst (curveToMarked D) a ≫
                (pullbackLeftPullbackSndIso (πΓ(I, s, w))
                  D.unmarked.inclusion D.marked.forget).hom ≫
                projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr) := by
  have hfr := (D.unmarked.factors_iff D.unmarked.space D.unmarked.inclusion).mp
    ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨-, hnodal, -⟩ := isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
    (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
    D.unmarked.inclusion hfr
  haveI := hConn
  haveI : PrestableFamily (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
    { atWorstNodalOfRelativeDimensionOne := hnodal }
  let Fcurve : PointedPrestableFamily (markedScheme D) n :=
    { total := markedCurve D
      toBase := curveToMarked D
      marking := D.marked.sectionAt
      marking_comp_toBase := fun i => D.marked.sectionAt_snd i
      pairwise_disjoint_range := D.marked.sectionAt_valid.1
      range_marking_subset_smoothLocus := fun i => D.marked.sectionAt_valid.2 i }
  have htoY : ((pullbackLeftPullbackSndIso (πΓ(I, s, w))
        D.unmarked.inclusion D.marked.forget).hom ≫
      projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr) ≫ Y.hom =
      curveToMarked D ≫ testBase D (𝟙 (markedScheme D)) := by
    simp only [Category.assoc, projToY_comp_hom, pullbackLeftPullbackSndIso_hom_snd_assoc]
    simp [testBase_eq, markedToHilbert]
  refine ⟨{ curve := Fcurve
            map := pullback.lift
              ((pullbackLeftPullbackSndIso (πΓ(I, s, w))
                  D.unmarked.inclusion D.marked.forget).hom ≫
                projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr)
              (curveToMarked D) htoY
            w := pullback.lift_snd _ _ _ }, Iso.refl _, by simp [Fcurve],
            fun i => by simp [Fcurve], by
              simp only [Iso.refl_hom, Category.id_comp]
              exact pullback.lift_fst _ _ _, ?_⟩
  intro T a
  have htoYa : (pullback.fst (curveToMarked D) a ≫
        (pullbackLeftPullbackSndIso (πΓ(I, s, w))
          D.unmarked.inclusion D.marked.forget).hom ≫
        projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr) ≫ Y.hom =
      pullback.snd (curveToMarked D) a ≫ testBase D a := by
    simp only [Category.assoc, projToY_comp_hom, pullbackLeftPullbackSndIso_hom_snd_assoc]
    rw [← Category.assoc, pullback.condition]
    simp [testBase_eq, markedToHilbert]
  refine ⟨{ curve := Fcurve.pullback a
            map := pullback.lift
              (pullback.fst (curveToMarked D) a ≫
                (pullbackLeftPullbackSndIso (πΓ(I, s, w))
                  D.unmarked.inclusion D.marked.forget).hom ≫
                projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr)
              (pullback.snd (curveToMarked D) a) htoYa
            w := pullback.lift_snd _ _ _ }, rfl, Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i
    apply pullback.hom_ext
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [pulledSection_fst]
      simp [Fcurve, PointedPrestableFamily.pullback]
    · simp only [Category.assoc, Iso.refl_hom, Category.comp_id]
      rw [pulledSection_snd]
      simp [Fcurve, PointedPrestableFamily.pullback]
  · simp only [Iso.refl_hom, Category.id_comp]
    exact pullback.lift_fst _ _ _

end General

end HodgeAtoms.HilbertGraph
