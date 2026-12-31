module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.quasicoherent_affine_constant_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.quasicoherent_affine_rank_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.constant_rank_frame_data

public section

open CategoryTheory Opposite AlgebraicGeometry

/-- Affine finite presentation and finite principal-neighborhood free-rank data for the
section modules of a quasi-coherent sheaf transport to local generators of that same sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.quasicoherent_affine_frame_transport"]
theorem quasicoherent_affine_frame_transport.{u, v}
    (Y : Scheme.{u})
    [∀ V : Y.Opens, HasWeakSheafify ((Opens.grothendieckTopology Y).over V) AddCommGrpCat]
    [∀ V : Y.Opens, ((Opens.grothendieckTopology Y).over V).WEqualsLocallyBijective AddCommGrpCat]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type v} (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) (d : ℕ)
    (hfp : ∀ i, Module.FinitePresentation
      Γ(Y, (U i : Y.Opens)) Γ(M, (U i : Y.Opens)))
    (hlocal : ∀ i (p : PrimeSpectrum Γ(Y, (U i : Y.Opens))),
      ∃ r : Γ(Y, (U i : Y.Opens)), r ∉ p.asIdeal ∧
        Module.Finite (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.Free (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) ∧
        Module.finrank (Localization (Submonoid.powers r))
          (LocalizedModule.Away r (Γ(M, (U i : Y.Opens)))) = d) :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u} M,
      q.IsLocallyFreeData ∧
      ∀ j : q.I, Nonempty ((q.generators j).I ≃ Fin d) := by
  obtain ⟨E, hEobj⟩ := quasicoherent_affine_constant_rank Y M U hcover d hfp hlocal
  have hErank := quasicoherent_affine_rank_transfer Y M U hcover d E hEobj hlocal
  subst hEobj
  exact constant_rank_frame_data Y E d hErank

