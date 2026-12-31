module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.tangent_index.structure_sheaf_unit.pullback_data

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Finish stabilization from the marked prestable expansion and its
two types of geometric fibre. -/
theorem sectionExpansion_of_projectiveLine_fibres {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hG : GenusZero G.curve.toBase)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hmap : r ≫ G.map = F.map)
    (hm : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (h0 : F.curve.marking 0 ≫ r = δ)
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let X := (F.pullback s).curve
      let Y := (G.pullback s).curve
      let rt : X.total ⟶ Y.total :=
        pullback.map F.curve.toBase s G.curve.toBase s r (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      let d : Spec (.of K) ⟶ Y.total :=
        pullback.lift (s ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
      let k := IsLocalRing.closedPoint K
      (d k ∈ Y.toBase.smoothLocus ∧ (¬ ∃ i : Fin n, Y.marking i k = d k) → IsIso rt) ∧
      (d k ∉ Y.toBase.smoothLocus ∨ (∃ i : Fin n, Y.marking i k = d k) →
        ∃ (hp : IsClosed ({d k} : Set Y.total)) (l : projectiveLine K ⟶ X.total),
          IsPullback l (projectiveLine K ↘ Spec (.of K)) rt d ∧
          IsIso (pullback.snd rt (Scheme.Opens.ι (⟨{d k}ᶜ, hp.isOpen_compl⟩ : Y.total.Opens))))) :
    GenusZero F.curve.toBase ∧
      (G.IsStableMap → IsForgottenMarkFiberContraction F G 0 r hbase) ∧
      extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r hbase δ hδ := by
  have he : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r hbase δ hδ := by
    refine (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mpr
      ⟨Category.id_comp _, by simpa using hmap, h0, hm, ?_⟩
    intro K _ _ s X Y rt d k p
    refine extraMarkGeometricFiberDescription_of_projectiveLine X Y (hG K s) rt
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) d (pullback.lift_snd _ _ _) ?_
      (prestableMap_pullback_compat (F := F) (G := G) hbase hmap Fin.succ hm s).2
      (hf K s).1 (hf K s).2
    have hfst : rt ≫ pullback.fst G.curve.toBase s = pullback.fst F.curve.toBase s ≫ r :=
      pullback.lift_fst _ _ _
    have hsnd : rt ≫ pullback.snd G.curve.toBase s = pullback.snd F.curve.toBase s :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (X.marking 0 ≫ ·) hfst).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ r) (F.curve.pullback_marking_fst s 0)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (s ≫ ·) h0).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (X.marking 0 ≫ ·) hsnd).trans ?_)
      exact (F.curve.pullback_marking_snd s 0).trans (pullback.lift_snd _ _ _).symm
  have hF : GenusZero F.curve.toBase := by
    refine genusZero_of_extraMark_projectiveLine F G hG r hbase δ hδ he ?_
    intro K _ _ s X Y rt d hi
    have hbad : d (IsLocalRing.closedPoint K) ∉ Y.toBase.smoothLocus ∨
        ∃ i : Fin n, Y.marking i (IsLocalRing.closedPoint K) = d (IsLocalRing.closedPoint K) := by
      by_contra h
      push Not at h
      exact hi ((hf K s).1 ⟨h.1, fun ⟨i, hi⟩ => h.2 i hi⟩)
    obtain ⟨_, j, hj, -⟩ := (hf K s).2 hbad
    exact ⟨j, hj⟩
  exact ⟨hF, fun hs => isForgottenMarkFiberContraction_of_extraMarkFiberDescription
    F G hF hG hs r hbase δ hδ he, he⟩

end HodgeAtoms.Stack
