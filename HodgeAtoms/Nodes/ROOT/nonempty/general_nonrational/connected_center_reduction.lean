module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Collapse
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_split
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

/-- Reduction to connected centers of codimension at least two: for a smooth connected
projective variety `Y` over `ℂ` and a smooth proper closed center `Z ≠ Y` (possibly empty
or disconnected, with components of different dimensions), the codimension-at-least-two
connected components `Z₁, …, Zₖ` admit a successive blowup presentation
`Y₀ = Y, Y₁, …, Yₖ` with smooth connected codimension-at-least-two centers
`Wₗ ⊆ Yₗ₋₁` together with an isomorphism of `ℂ`-schemes `Wₗ ≅ Zₗ`, and
`Yₗ = Bl_{Wₗ} Yₗ₋₁`, whose composite is the blowup
`Bl_Z Y`; hence `Bl_Z Y` is a smooth connected projective variety, and `Bl_Z Y → Y`
is an isomorphism when `k = 0` (including the empty-center case). -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction"]
theorem HodgeAtoms.connected_center_reduction
    (Y : Scheme) [Y.Over (Spec (CommRingCat.of ℂ))]
    [IsIntegral Y] [ConnectedSpace Y]
    [IsProper (Y ↘ Spec (CommRingCat.of ℂ))]
    [IsGrothendieckProjective (Y ↘ Spec (CommRingCat.of ℂ))]
    [Smooth (Y ↘ Spec (CommRingCat.of ℂ))]
    (Z : Y.IdealSheafData)
    [Smooth (Z.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))]
    (hproper : Z ≠ ⊥) :
    ∃ (S : Y.BlowUpSequence) (Zcomp : Fin S.length → Y.IdealSheafData),
      (∀ i : Fin S.length, ConnectedSpace (Zcomp i).subscheme) ∧
      (∀ i : Fin S.length,
        Smooth ((Zcomp i).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
      (∀ i : Fin S.length, ∀ z : (Zcomp i).subscheme, ∃ m r : ℕ, 2 ≤ r ∧
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight ((Zcomp i).subschemeι z)) ∧
      (∀ i : Fin S.length, (↑(Zcomp i).support : Set Y) ⊆ ↑Z.support) ∧
      Pairwise (fun i j : Fin S.length =>
        Disjoint (↑(Zcomp i).support : Set Y) (↑(Zcomp j).support : Set Y)) ∧
      (∀ i : Fin S.length, ∃ x : Z.subscheme,
        (↑(Zcomp i).support : Set Y) = ⇑Z.subschemeι '' connectedComponent x) ∧
      (∀ x : Z.subscheme, (∃ m r : ℕ, 2 ≤ r ∧
        (m : ℕ∞) = Order.coheight x ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι x)) →
        ∃ i : Fin S.length,
          (↑(Zcomp i).support : Set Y) = ⇑Z.subschemeι '' connectedComponent x) ∧
      (∀ i : Fin (S.length + 1), IsIntegral (S.stage i)) ∧
      (∀ i : Fin (S.length + 1), ConnectedSpace (S.stage i)) ∧
      (∀ i : Fin (S.length + 1),
        IsProper (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
      (∀ i : Fin (S.length + 1),
        Smooth (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
      (∀ i : Fin (S.length + 1),
        IsGrothendieckProjective (S.stageMap i ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
      (∀ i : Fin S.length, ConnectedSpace (S.center i).subscheme) ∧
      (∀ i : Fin S.length,
        Smooth ((S.center i).subschemeι ≫
          S.stageMap i.castSucc ≫ Y ↘ Spec (CommRingCat.of ℂ))) ∧
      (∀ i : Fin S.length, ∀ z : (S.center i).subscheme, ∃ m r : ℕ, 2 ≤ r ∧
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight ((S.center i).subschemeι z)) ∧
      (∀ i : Fin S.length, IsBlowUp (S.center i) (S.step i)) ∧
      (∀ i : Fin S.length, ∃ e : (S.center i).subscheme ≅ (Zcomp i).subscheme,
        e.hom ≫ (Zcomp i).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ) =
          (S.center i).subschemeι ≫ S.stageMap i.castSucc ≫
            Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsBlowUp Z S.composite ∧
      (∃ e : S.last ≅ Z.blowUp, e.hom ≫ Z.blowUpπ = S.composite) ∧
      IsIntegral Z.blowUp ∧
      ConnectedSpace Z.blowUp ∧
      IsProper (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      Smooth (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      IsGrothendieckProjective Z.blowUpπ ∧
      IsGrothendieckProjective (Z.blowUpπ ≫ Y ↘ Spec (CommRingCat.of ℂ)) ∧
      (S.length = 0 → IsIso Z.blowUpπ) := by
  classical
  have hNS : TopologicalSpace.NoetherianSpace Y :=
    Hironaka.Resolution.noetherianSpace_of_field (Y ↘ Spec (CommRingCat.of ℂ))
  have hN : IsNoetherian Y :=
    Scheme.Hom.isNoetherian_of_field (Y ↘ Spec (CommRingCat.of ℂ))
  by_cases hnil : Z.IsInvertible ∧ ∀ x : Z.subscheme, ¬ ∃ m r : ℕ, 2 ≤ r ∧
      (m : ℕ∞) = Order.coheight x ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι x)
  · obtain ⟨hinv, hnone⟩ := hnil
    have hZ : IsBlowUp Z (Scheme.BlowUpSequence.nil Y).composite :=
      HodgeAtoms.isBlowUp_id_of_isInvertible hinv
    refine ⟨.nil Y, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => (hnone x hx).elim,
      fun _ => ‹IsIntegral Y›, fun _ => ‹ConnectedSpace Y›, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hZ,
      HodgeAtoms.blowUp_conclusion Y Z hproper _ hZ⟩
    · change IsProper (𝟙 Y ≫ Y ↘ Spec (CommRingCat.of ℂ))
      rw [Category.id_comp]
      infer_instance
    · change Smooth (𝟙 Y ≫ Y ↘ Spec (CommRingCat.of ℂ))
      rw [Category.id_comp]
      infer_instance
    · change IsGrothendieckProjective (𝟙 Y ≫ Y ↘ Spec (CommRingCat.of ℂ))
      rw [Category.id_comp]
      infer_instance
  · have htop : Z ≠ ⊤ := by
      intro hZtop
      refine hnil ⟨hZtop ▸ Scheme.IdealSheafData.isInvertible_top, fun x _ => ?_⟩
      have hmem : Z.subschemeι x ∈ (Z.support : Set Y) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨x, rfl⟩
      have hs : (Z.support : Set Y) = ∅ := by
        rw [hZtop]
        simp
      rw [hs] at hmem
      exact hmem
    obtain ⟨_, Zc, -, hcover, hcomp, hdisj, hprod, hZc, -⟩ :=
      (blowup_steps Y Z hproper).2.2.1 htop
    have hsm : ∀ j, Smooth ((Zc j).subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) :=
      fun j => (hZc j).2.2.2.2.1
    have hirr : ∀ j, IrreducibleSpace (Zc j).subscheme := fun j => (hZc j).2.2.2.2.2
    have hintg : ∀ j, IsIntegral (Zc j).subscheme := fun j => (hZc j).2.1
    have hcod : ∀ j, ∃ r : ℕ,
        (r : ℕ∞) = Order.coheight ((Zc j).subschemeι (genericPoint (Zc j).subscheme)) ∧
        ∀ z : (Zc j).subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
          ((m + r : ℕ) : ℕ∞) = Order.coheight ((Zc j).subschemeι z) := fun j => by
      have := hsm j
      have := hirr j
      exact @HodgeAtoms.exists_codimension_of_smooth ℂ _ _
        (Over.mk (Y ↘ Spec (CommRingCat.of ℂ))) ‹_› ‹_› (Zc j) ‹_› ‹_›
    choose r hrη hr using hcod
    have hle : ∀ j, Z ≤ Zc j := by
      intro j
      rw [← hprod, ← Finset.mul_prod_erase Finset.univ Zc (Finset.mem_univ j)]
      exact Scheme.IdealSheafData.mul_le_self_left _ _
    have hne : ∀ j, (Zc j).supportSet ≠ Set.univ := fun j =>
      HodgeAtoms.supportSet_ne_univ_of_le hproper (hle j)
    have hr0 : ∀ j, r j ≠ 0 := by
      intro j h
      have := hirr j
      apply HodgeAtoms.coheight_generic_ne_zero (Zc j) (hne j)
      rw [← hrη j, h]
      rfl
    let A := Finset.univ.filter fun j => 2 ≤ r j
    let B := Finset.univ.filter fun j => ¬ 2 ≤ r j
    let J : Y.IdealSheafData := ∏ j ∈ A, Zc j
    let K : Y.IdealSheafData := ∏ j ∈ B, Zc j
    have hZKJ : Z = K * J := by
      rw [← hprod, mul_comm]
      exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hKinv : K.IsInvertible := by
      refine Finset.prod_induction _ (fun I : Y.IdealSheafData => I.IsInvertible)
        (fun _ _ => Scheme.IdealSheafData.IsInvertible.mul)
        (by rw [Scheme.IdealSheafData.one_eq_top]; exact Scheme.IdealSheafData.isInvertible_top)
        fun j hj => ?_
      have hj2 : ¬ 2 ≤ r j := (Finset.mem_filter.mp hj).2
      have hrj : r j = 1 := by
        have := hr0 j
        omega
      have := hsm j
      have := hirr j
      exact HodgeAtoms.isInvertible_of_codimension_one Y (Y ↘ Spec (CommRingCat.of ℂ)) (Zc j) (hne j)
        (by rw [← hrη j, hrj]; rfl)
    have hdisjKJ : Disjoint (K.support : Set Y) (J.support : Set Y) := by
      refine Set.disjoint_left.mpr fun x hxK hxJ => ?_
      obtain ⟨a, ha, hxa⟩ := (Hironaka.Sequence.mem_support_finset_prod_iff _ _ _).mp hxK
      obtain ⟨b, hb, hxb⟩ := (Hironaka.Sequence.mem_support_finset_prod_iff _ _ _).mp hxJ
      have hab : a ≠ b := fun h =>
        (Finset.mem_filter.mp ha).2 (h ▸ (Finset.mem_filter.mp hb).2)
      exact Set.disjoint_left.mp (hdisj hab) hxa hxb
    have hJsm : Smooth (J.subschemeι ≫ Y ↘ Spec (CommRingCat.of ℂ)) :=
      HodgeAtoms.smooth_of_mul_factor _ hZKJ hdisjKJ
    have hZleJ : Z ≤ J := by
      rw [hZKJ, mul_comm]
      exact Scheme.IdealSheafData.mul_le_self_left _ _
    have hJbot : J ≠ ⊥ := fun h => hproper (le_bot_iff.mp (h ▸ hZleJ))
    have haccount : ∀ x : Z.subscheme, (∃ m r' : ℕ, 2 ≤ r' ∧
        (m : ℕ∞) = Order.coheight x ∧
        ((m + r' : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι x)) →
        ∃ j, 2 ≤ r j ∧ Z.subschemeι x ∈ ((Zc j).support : Set Y) := by
      intro x hx
      have hmem : Z.subschemeι x ∈ (Z.support : Set Y) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨x, rfl⟩
      obtain ⟨j, hj⟩ := hcover _ hmem
      obtain ⟨w, hw⟩ : Z.subschemeι x ∈ Set.range (Zc j).subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        exact hj
      exact ⟨j, HodgeAtoms.two_le_of_gap (hle j) (r j) (hr j) x w hw hx, hj⟩
    have hJtop : J ≠ ⊤ := by
      intro hJ
      refine hnil ⟨?_, fun x hx => ?_⟩
      · rw [hZKJ, hJ, ← Scheme.IdealSheafData.one_eq_top, mul_one]
        exact hKinv
      · obtain ⟨j, hj, hmem⟩ := haccount x hx
        have hmemJ : Z.subschemeι x ∈ (J.support : Set Y) :=
          (Hironaka.Sequence.mem_support_finset_prod_iff _ _ _).mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hmem⟩
        rw [hJ] at hmemJ
        simp at hmemJ
    obtain ⟨S, Zc', -, hcover', hcomp', hdisj', -, hZc', hstage, hblow, hcenter, hiso, hcen,
      hJblow, -⟩ := (blowup_steps Y J hJbot).2.2.1 hJtop
    have hirr' : ∀ i, IrreducibleSpace (Zc' i).subscheme := fun i => (hZc' i).2.2.2.2.2
    have hint' : ∀ i, IsIntegral (Zc' i).subscheme := fun i => (hZc' i).2.1
    have hJsubZ : (J.support : Set Y) ⊆ Z.support :=
      Scheme.IdealSheafData.support_antitone hZleJ
    have hZcJ : ∀ j, 2 ≤ r j → ((Zc j).support : Set Y) ⊆ J.support := fun j hj x hx =>
      (Hironaka.Sequence.mem_support_finset_prod_iff _ _ _).mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hx⟩
    have hmemι : ∀ (W : Y.IdealSheafData) (w : W.subscheme),
        W.subschemeι w ∈ (W.support : Set Y) := fun W w => by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨w, rfl⟩
    have hmatch : ∀ i, ∃ j, 2 ≤ r j ∧ Zc' i = Zc j := by
      intro i
      have := hirr' i
      have := hint' i
      obtain ⟨w⟩ : Nonempty (Zc' i).subscheme := inferInstance
      have hy := hmemι (Zc' i) w
      have hyJ : (Zc' i).subschemeι w ∈ (J.support : Set Y) := by
        have h := hy
        rw [hcomp' i _ hy] at h
        exact connectedComponentIn_subset _ _ h
      obtain ⟨j, hjA, hyj⟩ := (Hironaka.Sequence.mem_support_finset_prod_iff _ _ _).mp hyJ
      have hj2 : 2 ≤ r j := (Finset.mem_filter.mp hjA).2
      have := hintg j
      have := hirr j
      exact ⟨j, hj2, HodgeAtoms.eq_component_of_mem hJsubZ (hZcJ j hj2) (hcomp' i) (hcomp j) hy hyj⟩
    have hgap' : ∀ i, ∀ z : (Zc' i).subscheme, ∃ m r' : ℕ, 2 ≤ r' ∧
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r' : ℕ) : ℕ∞) = Order.coheight ((Zc' i).subschemeι z) := by
      intro i
      obtain ⟨j, hj, e⟩ := hmatch i
      rw [e]
      intro z
      obtain ⟨m, hm, hmr⟩ := hr j z
      exact ⟨m, r j, hj, hm, hmr⟩
    have hcenterData := fun i => HodgeAtoms.center_codimension S Zc'
      (fun l => (hblow l).1) hcenter hiso hdisj' i (hgap' i)
    have hZblow : IsBlowUp Z S.composite := by
      rw [hZKJ]
      exact HodgeAtoms.isBlowUp_mul_composite S hKinv hJblow
    refine ⟨S, Zc', fun i => ?_, fun i => (hZc' i).2.2.2.2.1, hgap', fun i => ?_, hdisj',
      fun i => ?_, fun x hx => ?_, fun i => (hstage i).1, fun i => ?_, fun i => (hstage i).2.2.2.1,
      fun i => (hstage i).2.2.2.2, fun i => ?_, fun i => ?_, fun i => (hcen i).1, fun i => ?_,
      fun i => (hblow i).1, fun i => ?_, hZblow, HodgeAtoms.blowUp_conclusion Y Z hproper S hZblow⟩
    · have := hirr' i
      infer_instance
    · obtain ⟨j, hj, e⟩ := hmatch i
      rw [e]
      exact Scheme.IdealSheafData.support_antitone (hle j)
    · obtain ⟨j, hj, e⟩ := hmatch i
      have := hirr j
      obtain ⟨w⟩ : Nonempty (Zc j).subscheme := inferInstance
      have hyZ : (Zc j).subschemeι w ∈ (Z.support : Set Y) :=
        Scheme.IdealSheafData.support_antitone (hle j) (hmemι _ w)
      obtain ⟨x, hx⟩ : (Zc j).subschemeι w ∈ Set.range Z.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        exact hyZ
      refine ⟨x, ?_⟩
      rw [e]
      exact HodgeAtoms.support_eq_image_connectedComponent (hcomp j) x (hx ▸ hmemι _ w)
    · obtain ⟨j, hj, hmem⟩ := haccount x hx
      obtain ⟨i, hi⟩ := hcover' _ (hZcJ j hj hmem)
      have := hint' i
      have := hintg j
      have := hirr j
      refine ⟨i, ?_⟩
      rw [HodgeAtoms.eq_component_of_mem hJsubZ (hZcJ j hj) (hcomp' i) (hcomp j) hi hmem]
      exact HodgeAtoms.support_eq_image_connectedComponent (hcomp j) x hmem
    · have := (hstage i).1
      infer_instance
    · exact HodgeAtoms.stageMap_comp_projective _ S (fun l => (hblow l).2) i
    · have := (hcen i).2.2.1
      infer_instance
    · obtain ⟨_, _, hgapc⟩ := hcenterData i
      exact hgapc
    · obtain ⟨e, he, _⟩ := hcenterData i
      refine ⟨e, ?_⟩
      rw [← Category.assoc, he, Category.assoc]
