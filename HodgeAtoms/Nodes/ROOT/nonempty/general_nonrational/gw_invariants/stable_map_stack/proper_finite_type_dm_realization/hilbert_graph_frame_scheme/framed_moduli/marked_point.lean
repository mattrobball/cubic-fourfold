module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.curveToMarked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]

/-- Two maps to the marked graph locus agree when they give the same point of the Hilbert scheme
and the same marked points of the universal family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point_ext"]
theorem markedScheme_hom_ext {T : Scheme.{0}} (a a' : T ⟶ markedScheme D)
    (h : a ≫ markedToHilbert D.marked D.unmarked.inclusion =
      a' ≫ markedToHilbert D.marked D.unmarked.inclusion)
    (hs : ∀ i, a ≫ D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      a' ≫ D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _) : a = a' := by
  have := D.unmarked.isImmersion
  rw [markedToHilbert_def] at h
  have h := (cancel_mono D.unmarked.inclusion).mp
    ((Category.assoc a D.marked.forget D.unmarked.inclusion).trans
      (h.trans (Category.assoc a' D.marked.forget D.unmarked.inclusion).symm))
  have hbase : (a ≫ D.marked.locus.ι) ≫ WidePullback.base _ =
      (a' ≫ D.marked.locus.ι) ≫ WidePullback.base _ := by
    simpa only [Category.assoc, MarkedIncidence.forget] using h
  rw [← cancel_mono D.marked.locus.ι]
  refine WidePullback.hom_ext _ _ _ (fun i => ?_) hbase
  apply pullback.hom_ext
  · have h1 := hs i
    simp only [MarkedIncidence.sectionAt_fst_assoc] at h1
    simpa only [Category.assoc] using h1
  · have h2 := WidePullback.π_arrow
      (fun _ : Fin n => pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) i
    simp only [Category.assoc] at hbase ⊢
    rw [h2]
    exact hbase

/-- A framed nodal family pulled back from the universal graph along a point of the Hilbert
scheme, with disjoint smooth sections, is pulled back from the universal marked curve along a
point of the marked graph locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point_exists"]
theorem exists_markedScheme_point {T C : Scheme.{0}} (a₀ : T ⟶ S)
    (hfr : isFramedNodalPullback qB L (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w ≫ q) s
      (graph_comm w s I qB q hq) a₀)
    (π : C ⟶ T) [LocallyOfFinitePresentation π] (γ : C ⟶ I.subscheme)
    (hpb : IsPullback γ π (πΓ(I, s, w)) a₀) (σ : Fin n → (T ⟶ C)) (hσ : ∀ i, σ i ≫ π = 𝟙 T)
    (hdisj : Pairwise fun i j => Disjoint (Set.range (σ i)) (Set.range (σ j)))
    (hsm : ∀ i, Set.range (σ i) ⊆ π.smoothLocus) :
    ∃ (a : T ⟶ markedScheme D) (_ : a ≫ markedToHilbert D.marked D.unmarked.inclusion = a₀)
      (c : C ⟶ markedCurve D), IsPullback c π (curveToMarked D) a ∧
      c ≫ pullback.fst _ _ ≫ pullback.fst _ _ = γ ∧
      ∀ i, σ i ≫ c = a ≫ D.marked.sectionAt i := by
  obtain ⟨b, hb⟩ := (D.unmarked.factors_iff T a₀).mpr hfr
  let πu := pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion
  let γu : C ⟶ pullback (πΓ(I, s, w)) D.unmarked.inclusion :=
    pullback.lift γ (π ≫ b) (by rw [hpb.w, Category.assoc, hb])
  have hγ₁ : γu ≫ pullback.fst _ _ = γ := pullback.lift_fst _ _ _
  have hγ₂ : γu ≫ πu = π ≫ b := pullback.lift_snd _ _ _
  have hu : IsPullback γu π πu b := by
    refine IsPullback.of_right ?_ hγ₂ (IsPullback.of_hasPullback _ _)
    rw [hγ₁, hb]
    exact hpb
  let κ := hu.isoPullback
  have hκ₁ : κ.hom ≫ pullback.fst πu b = γu := hu.isoPullback_hom_fst
  have hκ₂ : κ.hom ≫ pullback.snd πu b = π := hu.isoPullback_hom_snd
  have hsmκ : π.smoothLocus = κ.hom ⁻¹ᵁ (pullback.snd πu b).smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_horiz_isIso (g := 𝟙 T) ⟨by rw [hκ₂, Category.comp_id]⟩) (Or.inr inferInstance)
  obtain ⟨a, ⟨ha₁, ha₂⟩, -⟩ := (D.marked.represents T b (fun i => σ i ≫ κ.hom)
    (fun i => by rw [Category.assoc, hκ₂, hσ])).mpr ⟨fun i j hij => by
      have h : Disjoint (Set.range (σ i)) (Set.range (σ j)) := hdisj hij
      change Disjoint (Set.range (σ i ≫ κ.hom)) (Set.range (σ j ≫ κ.hom))
      rw [Set.disjoint_left] at h ⊢
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      simp only [Scheme.Hom.comp_apply] at hy
      exact h ⟨x, rfl⟩ ⟨y, κ.hom.homeomorph.injective hy⟩, fun i => by
      rintro _ ⟨x, rfl⟩
      have h : σ i x ∈ π.smoothLocus := hsm i ⟨x, rfl⟩
      rw [hsmκ] at h
      rw [Scheme.Hom.comp_apply]
      exact h⟩
  have haf : a ≫ D.marked.forget = b := ha₁
  let c : C ⟶ markedCurve D := pullback.lift γu (π ≫ a) (by rw [Category.assoc, haf]; exact hγ₂)
  have hc₁ : c ≫ pullback.fst _ _ = γu := pullback.lift_fst _ _ _
  have hc₂ : c ≫ curveToMarked D = π ≫ a := pullback.lift_snd _ _ _
  refine ⟨a, by rw [markedToHilbert_def, ← Category.assoc, haf, hb], c, ?_, ?_, fun i => ?_⟩
  · refine IsPullback.of_right ?_ hc₂ (IsPullback.of_hasPullback _ _)
    rw [hc₁, haf]
    exact hu
  · rw [← Category.assoc, hc₁, hγ₁]
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hc₁, MarkedIncidence.sectionAt_fst, ha₂ i,
        Category.assoc, hκ₁]
    · rw [Category.assoc, Category.assoc, MarkedIncidence.sectionAt_snd, Category.comp_id]
      exact (congrArg (σ i ≫ ·) hc₂).trans (by rw [← Category.assoc, hσ, Category.id_comp])

end HodgeAtoms.HilbertGraph
