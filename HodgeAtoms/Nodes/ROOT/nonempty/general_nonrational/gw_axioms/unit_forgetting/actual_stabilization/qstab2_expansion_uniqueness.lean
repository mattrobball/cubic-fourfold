module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_off_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_smooth_unmarked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_local
import StacksFrontier.AlgebraicGeometry.RestrictIso

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Common-target uniqueness for forgotten-first-mark contractions: two stable
genus-zero prestable maps contracting to the same target, with the same remaining
markings and the same image section, are isomorphic over the target. -/
@[blueprint "qstab2_expansion_uniqueness"]
theorem qstab2ExpansionUniqueness {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F F' : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {r' : F'.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase}
    {hr' : r' ≫ G.curve.toBase = F'.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G 0 r hr)
    (hfiber' : IsForgottenMarkFiberContraction F' G 0 r' hr')
    (hmap : r ≫ G.map = F.map)
    (hmap' : r' ≫ G.map = F'.map)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hmarks' : ∀ i : Fin n, F'.curve.marking i.succ ≫ r' = G.curve.marking i)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (h0 : F.curve.marking 0 ≫ r = δ)
    (h0' : F'.curve.marking 0 ≫ r' = δ)
    (hF : Stack.GenusZero F.curve.toBase)
    (hF' : Stack.GenusZero F'.curve.toBase)
    (hG : Stack.GenusZero G.curve.toBase)
    (hFstab : F.IsStableMap)
    (hF'stab : F'.IsStableMap) :
    ∃ e : F.curve.total ≅ F'.curve.total,
      e.hom ≫ r' = r ∧
      e.hom ≫ F'.curve.toBase = F.curve.toBase ∧
      (∀ i : Fin (n + 1), F.curve.marking i ≫ e.hom = F'.curve.marking i) ∧
      e.hom ≫ F'.map = F.map := by
  have h00 : F.curve.marking 0 ≫ r = F'.curve.marking 0 ≫ r' := h0.trans h0'.symm
  have hpp : ∀ i : Fin (n + 1), F.curve.marking i ≫ r = F'.curve.marking i ≫ r' := by
    intro i
    refine Fin.cases h00 (fun k => ?_) i
    rw [hmarks k, hmarks' k]
  have hδF : ∀ s, r (F.curve.marking 0 s) = δ s := fun s => by
    rw [← h0]
    rfl
  have key : ∃ e : F.curve.total ≅ F'.curve.total, e.hom ≫ r' = r ∧
      ∀ i, F.curve.marking i ≫ e.hom = F'.curve.marking i := by
    refine exists_iso_of_local_isos (S := S) (r := r) (r' := r')
      (fun i => F.curve.marking i) (fun i => F'.curve.marking i) ?_ ?_
    · intro y
      by_cases hA : y ∈ Set.range (F.curve.marking 0 ≫ r)
      swap
      · obtain ⟨W1, hy1, hi1⟩ :=
          exists_isIso_morphismRestrict_of_isForgottenMarkFiberContraction hfiber hF hG y hA
        have hA' : y ∉ Set.range (F'.curve.marking 0 ≫ r') := by rwa [← h00]
        obtain ⟨W2, hy2, hi2⟩ :=
          exists_isIso_morphismRestrict_of_isForgottenMarkFiberContraction hfiber' hF' hG y hA'
        have : IsIso (r ∣_ (W1 ⊓ W2)) :=
          Stacks.RestrictIso.isIso_morphismRestrict_of_le r inf_le_left hi1
        have : IsIso (r' ∣_ (W1 ⊓ W2)) :=
          Stacks.RestrictIso.isIso_morphismRestrict_of_le r' inf_le_right hi2
        exact ⟨W1 ⊓ W2, ⟨hy1, hy2⟩, exists_iso_over_of_isIso_morphismRestrict
          (fun i => F.curve.marking i) (fun i => F'.curve.marking i) hpp (W1 ⊓ W2)⟩
      obtain ⟨s, hs⟩ := hA
      have hyδ : y = δ s := by rw [← hs, ← h0]
      by_cases hm : ∃ i : Fin n, y ∈ Set.range (G.curve.marking i)
      · obtain ⟨i, s₀, hs₀⟩ := hm
        have hmeet : G.curve.marking i s₀ = r (F.curve.marking 0 s) := by
          rw [hs₀, hδF, ← hyδ]
        obtain ⟨W₁, -, hy1, e, he, h0e, hie⟩ := exists_iso_over_of_marks_meet hfiber hfiber'
          hmarks hmarks' h00 hF hF' hG i s₀ s hmeet
        refine exists_local_of_preserve_some (P := fun k => k = i) hmarks y ?_
          (hs₀ ▸ hy1) e he h0e (fun k hk => by subst hk; exact hie)
        intro k hk ⟨t, ht⟩
        subst hs₀
        exact (Set.disjoint_left.mp (G.curve.pairwise_disjoint_range hk) ⟨t, ht⟩)
          (Set.mem_range_self s₀)
      · have hm : ∀ i : Fin n, y ∉ Set.range (G.curve.marking i) := fun i h => hm ⟨i, h⟩
        by_cases hsm : y ∈ G.curve.toBase.smoothLocus
        · obtain ⟨W1, hy1, hi1⟩ :=
            exists_isIso_morphismRestrict_of_smooth_unmarked hfiber hF hG hmarks y hsm hm
          obtain ⟨W2, hy2, hi2⟩ :=
            exists_isIso_morphismRestrict_of_smooth_unmarked hfiber' hF' hG hmarks' y hsm hm
          have : IsIso (r ∣_ (W1 ⊓ W2)) :=
            Stacks.RestrictIso.isIso_morphismRestrict_of_le r inf_le_left hi1
          have : IsIso (r' ∣_ (W1 ⊓ W2)) :=
            Stacks.RestrictIso.isIso_morphismRestrict_of_le r' inf_le_right hi2
          exact ⟨W1 ⊓ W2, ⟨hy1, hy2⟩, exists_iso_over_of_isIso_morphismRestrict
            (fun i => F.curve.marking i) (fun i => F'.curve.marking i) hpp (W1 ⊓ W2)⟩
        · obtain ⟨W₁, hy1, e, he, h0e⟩ := exists_iso_over_of_node hfiber hfiber' hmarks hmarks'
            δ hδ h0 h0' hF hF' hG s (hyδ ▸ hsm)
          exact exists_local_of_preserve_some (P := fun _ => False) hmarks y
            (fun k _ => hm k) (hyδ ▸ hy1) e he h0e (fun k hk => hk.elim)
    · intro y W₀ hW₀ σ hσ hp
      by_cases hA : y ∈ Set.range (F.curve.marking 0 ≫ r)
      swap
      · obtain ⟨W1, hy1, hi1⟩ :=
          exists_isIso_morphismRestrict_of_isForgottenMarkFiberContraction hfiber hF hG y hA
        have : IsIso (r ∣_ (W₀ ⊓ W1)) :=
          Stacks.RestrictIso.isIso_morphismRestrict_of_le r inf_le_right hi1
        exact ⟨W₀ ⊓ W1, inf_le_left, ⟨hW₀, hy1⟩, homOfLE_comp_eq_of_rigid
          (fun i => F.curve.marking i) inf_le_left σ hσ hp
          (fun σ' hσ' _ => eq_id_of_isIso_morphismRestrict σ' hσ')⟩
      obtain ⟨s, hs⟩ := hA
      have hyδ : y = δ s := by rw [← hs, ← h0]
      by_cases hm : ∃ i : Fin n, y ∈ Set.range (G.curve.marking i)
      · obtain ⟨i, s₀, hs₀⟩ := hm
        have hmeet : G.curve.marking i s₀ = r (F.curve.marking 0 s) := by
          rw [hs₀, hδF, ← hyδ]
        obtain ⟨W, hle, -, hyW, hrig⟩ := exists_rigid_of_marks_meet hfiber hmarks hF hG i s₀ s
          hmeet W₀ (hs₀ ▸ hW₀)
        exact ⟨W, hle, hs₀ ▸ hyW, homOfLE_comp_eq_of_rigid (fun i => F.curve.marking i) hle σ
          hσ hp (fun σ' hσ' hp' => hrig σ' hσ' (hp' 0) (hp' i.succ))⟩
      · have hm : ∀ i : Fin n, y ∉ Set.range (G.curve.marking i) := fun i h => hm ⟨i, h⟩
        by_cases hsm : y ∈ G.curve.toBase.smoothLocus
        · obtain ⟨W1, hy1, hi1⟩ :=
            exists_isIso_morphismRestrict_of_smooth_unmarked hfiber hF hG hmarks y hsm hm
          have : IsIso (r ∣_ (W₀ ⊓ W1)) :=
            Stacks.RestrictIso.isIso_morphismRestrict_of_le r inf_le_right hi1
          exact ⟨W₀ ⊓ W1, inf_le_left, ⟨hW₀, hy1⟩, homOfLE_comp_eq_of_rigid
            (fun i => F.curve.marking i) inf_le_left σ hσ hp
            (fun σ' hσ' _ => eq_id_of_isIso_morphismRestrict σ' hσ')⟩
        · obtain ⟨W, hle, hyW, hid⟩ := exists_rigid_of_node hfiber hmarks δ hδ h0 hF hG s
            (hyδ ▸ hsm) W₀ (hyδ ▸ hW₀) σ hσ (hp 0)
          exact ⟨W, hle, hyδ ▸ hyW, hid⟩
  obtain ⟨e, he1, he2⟩ := key
  refine ⟨e, he1, ?_, he2, ?_⟩
  · rw [← hr', ← Category.assoc, he1, hr]
  · rw [← hmap', ← Category.assoc, he1, hmap]

end HodgeAtoms
