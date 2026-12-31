module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.marks_of_set
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation "Fam(" p "," n ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p n)
open scoped Classical
/-- Split at the only singular point, orienting the branches by separation on the smooth locus. -/
theorem exists_separating_split_of_family {S Y : Scheme.{0}} {sY : Y ⟶ S} [LocallyOfFiniteType sY]
    {s : ℕ}
    (e : ∀ I : Finset (Fin s), OneNodeMarks (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) ≃ Fin (s + 3))
    (el : ∀ (I : Finset (Fin s)) (t : Fin (I.card + 1)),
      e I (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) =
        (Fin.cons 0 (fun t => (I.orderEmbOfFin rfl t).succ.succ.succ) : Fin (I.card + 1) → Fin (s + 3)) t)
    (er : ∀ (I : Finset (Fin s)) (t : Fin (Iᶜ.card + 2)),
      e I (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
        (Fin.cons 1 (Fin.cons 2 (fun t => (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ)) :
          Fin (Iᶜ.card + 2) → Fin (s + 3)) t)
    (D : Fam(sY,(s+3))) {K : Type} [Field K] [IsAlgClosed K] (hK : D.base.left = Spec (.of K))
    (st : (stableMapObjectProperty sY (s+3)).prop ⟨op D.base⟩ D.fiber)
    (x : D.fiber.of.obj.curve.total) (hx : x ∉ D.fiber.of.obj.curve.toBase.smoothLocus)
    (hu : ∀ y, y ∉ D.fiber.of.obj.curve.toBase.smoothLocus → y = x)
    (hsep : ∀ (o : D.base.left) (E : Set D.fiber.of.obj.curve.total),
      E ⊆ D.fiber.of.obj.curve.toBase.smoothLocus → _root_.IsPreconnected E →
      D.fiber.of.obj.curve.marking 0 o ∈ E →
      D.fiber.of.obj.curve.marking 1 o ∉ E ∧ D.fiber.of.obj.curve.marking 2 o ∉ E) :
    ∃ (I : Finset (Fin s)) (P₁ : Fam(sY,(I.card+2))) (P₂ : Fam(sY,(Iᶜ.card+3)))
      (_ : OneNodeGlued (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+3)) (e I) P₁ P₂ D),
      (stableMapObjectProperty sY (I.card+2)).prop ⟨op P₁.base⟩ P₁.fiber ∧
      (stableMapObjectProperty sY (Iᶜ.card+3)).prop ⟨op P₂.base⟩ P₂.fiber := by
  obtain ⟨⟨L, _, base⟩, ⟨F, hg⟩⟩ := D
  dsimp only at hK
  subst hK
  have hF' : PrestableFamily (F.curve.total ↘ Spec (.of K)) := F.curve.prestableFamily
  obtain ⟨C, D, πC, πD, _, _, w, t, l, r, hC, hD, hs, ht, hs', ht', hl, hr, hp, hx', hσ⟩ :=
    Stack.exists_split_of_genusZero F.curve.total hg x hx
  let QC : Fin (s+3) → Prop := fun j => ∃ τ : Spec (.of K) ⟶ C, τ ≫ πC = 𝟙 _ ∧ Set.range τ ⊆ πC.smoothLocus ∧
    τ ≫ l = F.curve.marking j
  let QD : Fin (s+3) → Prop := fun j => ∃ τ : Spec (.of K) ⟶ D, τ ≫ πD = 𝟙 _ ∧ Set.range τ ⊆ πD.smoothLocus ∧
    τ ≫ r = F.curve.marking j
  have hor : ∀ j, QC j ∨ QD j := fun j =>
    hσ (F.curve.marking j) (F.curve.marking_comp_toBase j) (F.curve.range_marking_subset_smoothLocus j)
  have := w.isClosedImmersion_of_comp_eq_id hs
  have := t.isClosedImmersion_of_comp_eq_id ht
  obtain ⟨il, ir, -, -⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) hp
  have side (B : Scheme.{0}) (π : B ⟶ Spec (.of K)) [PrestableFamily π]
      (u : Spec (.of K) ⟶ B) (f : B ⟶ F.curve.total) [IsClosedImmersion f]
      (hu₁ : u ≫ π = 𝟙 _) (hu₂ : Set.range u ⊆ π.smoothLocus) (hn : ∀ z, (u ≫ f) z = x)
      (J : Set (Fin (s+3))) (hJ : ∀ j ∈ J, ∃ τ : Spec (.of K) ⟶ B, τ ≫ f = F.curve.marking j)
      (h0 : 0 ∈ J) : 1 ∉ J ∧ 2 ∉ J := by
    let A : PointedPrestableFamily (Spec (.of K)) 1 :=
      ⟨B, π, fun _ => u, fun _ => hu₁, fun _ _ h => (h (Subsingleton.elim _ _)).elim, fun _ => hu₂⟩
    let o : Spec (.of K) := IsLocalRing.closedPoint K
    let E := f '' (Set.range u)ᶜ
    have he : _root_.IsPreconnected E := (qrrPuncturedConnected A 0).1.image f f.continuous.continuousOn
    have sm : E ⊆ F.curve.toBase.smoothLocus := by
      rintro _ ⟨b, hb, rfl⟩
      by_contra bad
      exact hb ⟨o, f.isClosedEmbedding.injective ((hn o).trans (hu _ bad).symm)⟩
    have mem (j) (hj : j ∈ J) : F.curve.marking j o ∈ E := by
      obtain ⟨τ, eq⟩ := hJ j hj
      refine ⟨τ o, ?_, by rw [← eq]; rfl⟩
      rintro ⟨z, hz⟩
      apply hx
      apply F.curve.range_marking_subset_smoothLocus j
      exact ⟨o, by rw [← eq, Scheme.Hom.comp_apply, ← hz]; exact hn z⟩
    obtain ⟨h1,h2⟩ := hsep o E sm he (mem 0 h0)
    exact ⟨fun h => h1 (mem 1 h), fun h => h2 (mem 2 h)⟩
  have hx₂ : ∀ z, (t ≫ r) z = x := by rw [← hp.w]; exact hx'
  rcases hor 0 with h0 | h0
  case' inl =>
    obtain ⟨h1,h2⟩ := side C πC w l hs hs' hx' {j | QC j}
      (fun _ ⟨τ, _, _, eq⟩ => ⟨τ, eq⟩) h0
    obtain ⟨I,hL,hR⟩ := separating_marks_of_set e el er {j | QC j} h0 h1 h2
    obtain ⟨A,B,hA,hB,sA,sB,a,b,po,⟨ha,hb⟩,⟨ma,mb⟩,ka,kb,-⟩ :=
      exists_stable_pieces F st πC πD hC hD w t l r hs ht hs' ht' hl hr hp
        (fun z => by rw [hx' z]; exact hx) _ _ (e I) hL (fun j => (hor _).resolve_left (hR j))
  case' inr =>
    obtain ⟨h1,h2⟩ := side D πD t r ht ht' hx₂ {j | QD j}
      (fun _ ⟨τ, _, _, eq⟩ => ⟨τ, eq⟩) h0
    obtain ⟨I,hL,hR⟩ := separating_marks_of_set e el er {j | QD j} h0 h1 h2
    obtain ⟨A,B,hA,hB,sA,sB,a,b,po,⟨ha,hb⟩,⟨ma,mb⟩,ka,kb,-⟩ :=
      exists_stable_pieces F st πD πC hD hC t w r l ht hs ht' hs' hr hl hp.flip
        (fun z => by rw [hx₂ z]; exact hx) _ _ (e I) hL (fun j => (hor _).resolve_right (hR j))
  all_goals
    let R : Over S := ⟨Spec (.of K), _, base⟩
    have po' : ∀ u v : Spec (.of K) ⟶ Spec (.of K), u = 𝟙 _ → v = 𝟙 _ →
        IsPushout (u ≫ A.curve.marking (Fin.last (I.card+1))) (v ≫ B.curve.marking (0 : Fin (Iᶜ.card+3))) a b := by
      rintro _ _ rfl rfl
      rwa [Category.id_comp, Category.id_comp]
    exact ⟨I, ⟨R, ⟨⟨A, hA⟩⟩⟩, ⟨R, ⟨⟨B, hB⟩⟩⟩,
      { baseLeft := Iso.refl _
        baseRight := Iso.refl _
        left := a
        right := b
        isPushout := po' _ _ rfl rfl
        left_base := ha.trans (Category.comp_id _).symm
        right_base := hb.trans (Category.comp_id _).symm
        left_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY base) ma)
        right_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst sY base) mb)
        left_mark := fun t => (ka t).trans (Category.id_comp _).symm
        right_mark := fun t => (kb t).trans (Category.id_comp _).symm }, sA, sB⟩
end HodgeAtoms
