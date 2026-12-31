module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_zero_locus
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

theorem epi_of_imageIdealSheaf_factor {Z P : Scheme.{0}} (s : Z ⟶ P)
    (M : P.Modules) [M.IsQuasicoherent] (φ : M ⟶ SheafOfModules.unit P.ringCatSheaf)
    (k : M ⟶ s.ker.sheaf) (hk : k ≫ s.ker.sheafι = φ)
    (hfac : ∀ {Y : Scheme.{0}} (t : Y ⟶ P), (pback t).map φ = 0 →
      ∃ b : Y ⟶ Z, b ≫ s = t) : Epi k := by
  let J := φ.imageIdealSheaf
  let t := J.subschemeι
  have ht : (pback t).map φ = 0 :=
    (exists_fac_subschemeι_imageIdealSheaf_iff M φ t).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨b, heq⟩ := hfac t ht
  have hJ : s.ker = J := by
    refine le_antisymm ?_ ((Scheme.Modules.Hom.imageIdealSheaf_le_iff φ s.ker).mpr ⟨k, hk⟩)
    have h := b.le_ker_comp s
    rw [heq, show t.ker = J from J.ker_subschemeι] at h
    exact h
  suffices ∀ (I : P.IdealSheafData), I = J → ∀ k : M ⟶ I.sheaf, k ≫ I.sheafι = φ → Epi k from
    this s.ker hJ k hk
  intro I hi k' hk'
  subst I
  have e : k' = φ.toImageIdealSheaf :=
    (cancel_mono φ.imageIdealSheaf.sheafι).mp (hk'.trans φ.toImageIdealSheaf_ι.symm)
  rw [e]
  infer_instance

end HodgeAtoms
