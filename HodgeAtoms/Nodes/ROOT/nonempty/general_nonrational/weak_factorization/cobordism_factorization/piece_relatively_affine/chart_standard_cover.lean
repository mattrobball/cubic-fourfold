module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_preimage

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

namespace HodgeAtoms

/-- A point in the image of an open immersion out of `Proj` lies in the image of a standard chart
at a positive-degree homogeneous element. -/
private theorem exists_awayι_comp_apply {σ R : Type} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜] {T : Scheme.{0}} (f : Proj 𝒜 ⟶ T)
    [IsOpenImmersion f] (w : T) (hw : w ∈ f.opensRange) :
    ∃ (m : ℕ) (hm : 0 < m) (s : 𝒜 m)
      (c : Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 s.1))),
      (Proj.awayι 𝒜 s.1 s.2 hm ≫ f) c = w := by
  obtain ⟨y, hy⟩ := hw
  obtain ⟨⟨m, s⟩, d, hd⟩ := (Proj.affineOpenCover 𝒜).openCover.exists_eq y
  refine ⟨m, m.pos, s, d, ?_⟩
  rw [← hy, ← hd]
  rfl

/-- The standard charts of the relative Proj at positive-degree homogeneous sections over affine
opens of the base cover it. -/
@[blueprint "chart_standard_cover"]
theorem exists_mem_standardChart {Y : Scheme.{0}} (A : QuasiCoherentGradedAlgebra Y)
    (w : A.obj.relativeProj) :
    ∃ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d)
      (c : Spec (CommRingCat.of
        (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1))),
      (Proj.awayι (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
        A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩) c = w := by
  obtain ⟨U, c, hc⟩ := A.obj.relativeProjCover.exists_eq w
  have hw : w ∈ (A.obj.relativeProjCover.f U).opensRange := ⟨c, hc⟩
  have : IsOpenImmersion (show Proj (A.obj.gradedSectionsGrading U.toOpens) ⟶ A.obj.relativeProj
      from A.obj.relativeProjCover.f U) :=
    CategoryTheory.CommMon.isOpenImmersion_relativeProjCover_f A.obj U
  obtain ⟨m, hm, s, d, hd⟩ := exists_awayι_comp_apply (A.obj.gradedSectionsGrading U.toOpens)
    (show Proj (A.obj.gradedSectionsGrading U.toOpens) ⟶ A.obj.relativeProj
      from A.obj.relativeProjCover.f U) w hw
  exact ⟨⟨⟨U.toOpens, U.2⟩, m, hm, s⟩, d, hd⟩

end HodgeAtoms
