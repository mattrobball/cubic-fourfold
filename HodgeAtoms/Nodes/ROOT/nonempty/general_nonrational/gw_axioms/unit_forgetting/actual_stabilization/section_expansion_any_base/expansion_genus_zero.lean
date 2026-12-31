module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_h1_projective_line
import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A family obtained by expanding the extra section has genus zero if
the original family does and the nontrivial exceptional fibres are
scheme-theoretically projective lines. -/
theorem genusZero_of_extraMark_projectiveLine {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hG : GenusZero G.curve.toBase)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hExtra : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl V) r hbase δ hδ)
    (hP : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let C' := (F.pullback s).curve
      let C := (G.pullback s).curve
      let rt : C'.total ⟶ C.total :=
        pullback.map F.curve.toBase s G.curve.toBase s r (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      let d : Spec (.of K) ⟶ C.total :=
        pullback.lift (s ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
      ¬ IsIso rt → ∃ j, IsPullback j (projectiveLine K ↘ Spec (.of K)) rt d) :
    GenusZero F.curve.toBase := by
  intro K _ _ s
  let C' := (F.pullback s).curve
  let C := (G.pullback s).curve
  let rt : C'.total ⟶ C.total :=
    pullback.map F.curve.toBase s G.curve.toBase s r (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp)
  let d : Spec (.of K) ⟶ C.total :=
    pullback.lift (s ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  by_cases hi : IsIso rt
  · have hzero := Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso (asIso rt).symm 1
      (fun a => (hG K s).elim a 0)
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  obtain ⟨j, hj⟩ := hP K s hi
  obtain ⟨-, -, -, -, hg⟩ :=
    (extraMarkFiberDescription_iff (Nat.succ_pos n) F G (Iso.refl V) r hbase δ hδ).mp hExtra
  let k := IsLocalRing.closedPoint K
  have hcase : d k ∉ C.toBase.smoothLocus ∨ (∃ i : Fin n, C.marking i k = d k) := by
    by_contra hc
    push Not at hc
    exact hi ((hg K s).isIso_of_smooth_unmarked ⟨hc.1, fun ⟨i, he⟩ => hc.2 i he⟩)
  obtain ⟨_, _, hp, _, _, _, hiU, _⟩ := (hg K s).exceptional hcase
  let U : C.total.Opens := ⟨{d k}ᶜ, hp.isOpen_compl⟩
  have hu : IsIso (rt ∣_ U) := by
    have : IsIso (pullback.snd rt U.ι) := hiU
    rw [← (isPullback_morphismRestrict rt U).flip.isoPullback_hom_snd]
    infer_instance
  exact @expansion_subsingleton_cohomology_one_of_projectiveLine K _ _ C'.total C.total
    C'.toBase C'.prestableFamily C.toBase C.prestableFamily rt
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) d
    (pullback.lift_snd _ _ _) j hj hp hu (hG K s)

end HodgeAtoms.Stack
