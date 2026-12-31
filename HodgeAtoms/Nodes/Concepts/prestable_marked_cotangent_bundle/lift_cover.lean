module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.schematic_chart
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Cover.Open

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Schematic charts for a marked curve can be chosen over a jointly
surjective family of affine étale tests. -/
theorem markedLift_affine_cover {R : CommRingCat.{u}} {n : ℕ}
    (F : MarkedCurveFamily (Spec R) n) :
    ∃ (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i),
      (∀ i, Etale (Spec.map (f i))) ∧
      (∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x) ∧
      ∀ i, ∃ c : MarkedCotangentChart F,
        ∃ g : Spec (A i) ⟶ c.U, g ≫ c.f = Spec.map (f i) := by
  obtain ⟨V, hV⟩ := F.etaleLocally
  let W (i : V.I₀) := (V.X i).affineOpenCover
  let ι := Σ i, (W i).I₀
  let A (j : ι) := (W j.1).X j.2
  let p (j : ι) : Spec (A j) ⟶ Spec R := (W j.1).f j.2 ≫ V.f j.1
  refine ⟨ι, A, fun j => Spec.preimage (p j), ?_, ?_, ?_⟩
  · intro j
    rw [Spec.map_preimage]
    have : Etale (V.f j.1) := V.map_prop j.1
    dsimp only [p]
    infer_instance
  · intro x
    obtain ⟨i, y, rfl⟩ := (Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).mp V.mem₀ |>.1 x
    obtain ⟨j, z, hz⟩ := (W i).openCover.exists_eq y
    refine ⟨⟨i, j⟩, z, ?_⟩
    rw [Spec.map_preimage]
    exact congrArg (fun a => V.f i a) hz
  · rintro ⟨i, j⟩
    obtain ⟨P, e, hπ, hσ⟩ := hV i
    have he : e.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
      erw [← hπ, Iso.inv_hom_id_assoc]
    let C : MarkedCotangentChart F :=
      ⟨V.X i, V.f i, P, e.inv ≫ pullback.fst _ _,
        IsPullback.of_iso_pullback ⟨by erw [Category.assoc, pullback.condition,
          ← Category.assoc, he]⟩ e.symm rfl he, hσ⟩
    refine ⟨C, (W i).f j, ?_⟩
    exact (Spec.map_preimage (p ⟨i, j⟩)).symm

end HodgeAtoms.Stack
