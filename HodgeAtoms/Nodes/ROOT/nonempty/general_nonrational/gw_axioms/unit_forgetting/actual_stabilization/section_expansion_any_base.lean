module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_etale_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.nodal_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_marks_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_geometric_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_support
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Knudsen's stabilization at a section, over any base scheme: a genus-zero `n`-marked prestable
map with a section `δ` of its curve is the contraction of a genus-zero `(n + 1)`-marked prestable
map whose first marking goes to `δ`. -/
@[blueprint "section_expansion_any_base"]
theorem exists_sectionExpansion {V S : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    (G : PrestableMap q n) (hG : GenusZero G.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S) :
    ∃ (F : PrestableMap q (n + 1)) (p : F.curve.total ⟶ G.curve.total)
      (hbase : p ≫ G.curve.toBase = F.curve.toBase),
      GenusZero F.curve.toBase ∧
      p ≫ G.map = F.map ∧
      (∀ i : Fin n, F.curve.marking i.succ ≫ p = G.curve.marking i) ∧
      δ = F.curve.marking 0 ≫ p ∧
      (PrestableMap.IsStableMap G → IsForgottenMarkFiberContraction F G 0 p hbase) ∧
      extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) p hbase δ hδ := by
  let P := G.curve
  have : PrestableFamily P.toBase := P.prestableFamily
  have hf : AtWorstNodalOfRelativeDimensionOne P.toBase :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have : δ.ker.sheaf.IsFinitePresentation := sectionIdeal_isFinitePresentation hf hδ
  have : (∏ j, (P.marking j).ker).sheaf.IsFinitePresentation := markingIdeal_isFinitePresentation P
  let p := ProjectiveBundles.projectiveBundle.projection P.total
    (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))
  have hn : AtWorstNodalOfRelativeDimensionOne (p ≫ P.toBase) :=
    expansionSheaf_atWorstNodal P hδ (expansionSheaf_collisionChart P hδ)
      (fun d base t g _ _ hw => expansionSheaf_etaleModel P.toBase d base t g hw δ.ker _)
      atWorstNodal_postcomp_etale
  have : PrestableFamily (p ≫ P.toBase) :=
    expansionSheaf_prestableFamily hδ _ (markingIdeal_isEffectiveCartier P) hn
  obtain ⟨t, ht, h0⟩ := expansionSheaf_liftSection hf hδ (∏ j, (P.marking j).ker)
  obtain ⟨l, hl, hl', hdis, hl0, hdis'⟩ := expansionSheaf_liftMarkings P δ.ker
  rw [Functor.map_comp] at h0
  let F : PrestableMap q (n + 1) :=
    { curve :=
      { total := _
        toBase := p ≫ P.toBase
        marking := Fin.cons t l
        marking_comp_toBase := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [Fin.cons_zero, ← Category.assoc, ht, hδ]
          · rw [Fin.cons_succ]
            exact hl' j
        pairwise_disjoint_range := by
          intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j => exact (hdis' t (by rw [Functor.map_comp]; exact h0) j).symm
          | succ i =>
            induction j using Fin.cases with
            | zero => exact hdis' t (by rw [Functor.map_comp]; exact h0) i
            | succ j => exact hdis fun h => hij (congrArg Fin.succ h)
        range_marking_subset_smoothLocus := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact expansionSheaf_newMark_smooth P hδ t ht (by rw [Functor.map_comp]; exact h0)
          · exact expansionSheaf_oldMark_smooth P hδ j (l j) (hl j) (hl0 j) }
      map := p ≫ G.map
      w := (Category.assoc _ _ _).trans (congrArg (p ≫ ·) G.w) }
  have hm : ∀ i : Fin n, F.curve.marking i.succ ≫ p = G.curve.marking i := hl
  have h0' : F.curve.marking 0 ≫ p = δ := ht
  obtain ⟨h1, h2, h3⟩ := sectionExpansion_of_projectiveLine_fibres F G hG p rfl δ hδ rfl hm h0' (by
    intro K _ _ s X Y rt d k
    have hu : IsPullback (pullback.fst P.toBase s) (pullback.snd P.toBase s) P.toBase s :=
      IsPullback.of_hasPullback _ _
    have hd : d ≫ pullback.fst P.toBase s = s ≫ δ := pullback.lift_fst _ _ _
    have hg : d ≫ pullback.snd P.toBase s = 𝟙 _ := pullback.lift_snd _ _ _
    have h1 : rt ≫ pullback.fst P.toBase s = pullback.fst (p ≫ P.toBase) s ≫ p :=
      pullback.lift_fst _ _ _
    have h2 : rt ≫ pullback.snd P.toBase s = pullback.snd (p ≫ P.toBase) s :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have big := IsPullback.of_hasPullback (p ≫ P.toBase) s
    have sq : IsPullback (pullback.fst (p ≫ P.toBase) s) rt p (pullback.fst P.toBase s) := by
      refine IsPullback.of_bot (h₁₁ := pullback.fst (p ≫ P.toBase) s) ?_ h1.symm hu
      exact (congrArg (fun a => IsPullback (pullback.fst (p ≫ P.toBase) s) a (p ≫ P.toBase) s) h2).mpr big
    have hdk : pullback.fst P.toBase s (d k) = δ (s k) :=
      congrArg (fun a : Spec (.of K) ⟶ P.total => a k) hd
    have hsm : d k ∈ Y.toBase.smoothLocus ↔ δ (s k) ∈ P.toBase.smoothLocus := by
      have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hu
        (Or.inl inferInstance)
      change d k ∈ (pullback.snd P.toBase s).smoothLocus ↔ _
      rw [h, ← hdk]
      exact Iff.rfl
    have hmk : (∃ i : Fin n, Y.marking i k = d k) ↔ ∃ i, δ (s k) = P.marking i (s k) := by
      refine exists_congr fun i => ?_
      have hi : Y.marking i ≫ pullback.fst P.toBase s = s ≫ P.marking i := pullback.lift_fst _ _ _
      have hi' : Y.marking i ≫ pullback.snd P.toBase s = 𝟙 _ := pullback.lift_snd _ _ _
      have h3 : pullback.fst P.toBase s (Y.marking i k) = P.marking i (s k) :=
        congrArg (fun a : Spec (.of K) ⟶ P.total => a k) hi
      constructor
      · intro h
        exact hdk.symm.trans ((congrArg (fun y => pullback.fst P.toBase s y) h).symm.trans h3)
      · intro h
        have h4 : Y.marking i k ∈ Set.range d :=
          (Scheme.Pullback.range_fst_of_isPullback
            (section_isPullback_geometric hδ hu hd hg)).symm.subset ⟨s k, h.trans h3.symm⟩
        obtain ⟨x, hx⟩ := h4
        exact hx.symm.trans (congrArg (fun a => d a) (Subsingleton.elim x k))
    obtain ⟨hgood, hp, hiso, hbad⟩ := expansionSheaf_geometricFibre P hδ s hu hd hg sq
    rw [hsm, hmk]
    refine ⟨hgood, fun hb => ?_⟩
    obtain ⟨j, hj⟩ := hbad hb
    exact ⟨hp, j, hj, hiso⟩)
  exact ⟨F, p, rfl, h1, rfl, hm, h0'.symm, h2, h3⟩

end HodgeAtoms.Stack
