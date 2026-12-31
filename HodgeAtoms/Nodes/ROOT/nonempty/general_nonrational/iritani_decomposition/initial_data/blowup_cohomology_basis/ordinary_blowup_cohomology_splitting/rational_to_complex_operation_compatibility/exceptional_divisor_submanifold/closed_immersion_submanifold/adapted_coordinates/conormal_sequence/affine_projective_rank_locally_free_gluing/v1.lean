module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

universe u v

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.affine_projective_rank_locally_free_gluing.v1"]
theorem affine_projective_rank_locally_free_gluing
    (X : Scheme.{u}) (J : Type v) (U : J → X.Opens)
    (hU : ∀ j, IsAffineOpen (U j)) (hcover : iSup U = ⊤)
    (F : X.Modules) [hF : F.IsQuasicoherent] (c : ℕ)
    (hfinite : ∀ j, Module.Finite Γ(X, U j) Γ(F, U j))
    (hprojective : ∀ j, Module.Projective Γ(X, U j) Γ(F, U j))
    (hrank : ∀ j (p : PrimeSpectrum Γ(X, U j)),
      Nonempty (Module.Basis (Fin c) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl Γ(F, U j)))) :
    F.IsLocallyFree ∧ ∃ q : SheafOfModules.LocalGeneratorsData.{u} F,
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin c) := by
  classical
  let A : J → X.affineOpens := fun j => ⟨U j, hU j⟩
  have hfp : ∀ j, Module.FinitePresentation Γ(X, U j) Γ(F, U j) := by
    intro j
    let : Module.Finite Γ(X, U j) Γ(F, U j) := hfinite j
    let : Module.Projective Γ(X, U j) Γ(F, U j) := hprojective j
    exact Module.finitePresentation_of_projective Γ(X, U j) Γ(F, U j)
  have hfreeRank : ∀ j (p : PrimeSpectrum Γ(X, U j)),
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl Γ(F, U j)) ∧
      Module.finrank (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl Γ(F, U j)) = c := by
    intro j p
    obtain ⟨b⟩ := hrank j p
    refine ⟨Module.Free.of_basis b, ?_⟩
    simpa using Module.finrank_eq_card_basis b
  let : ∀ V : X.Opens,
      HasWeakSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
    fun V => inferInstance
  let : ∀ V : X.Opens,
      ((Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun V => inferInstance
  have hatlas : ∃ q : SheafOfModules.LocalGeneratorsData.{u} F,
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin c) :=
    affine_local_qc_module_frames X F A hcover c hfp hfreeRank
  obtain ⟨q, hq, hqRank⟩ := hatlas
  let : q.IsLocallyFreeData := hq
  exact ⟨q.isLocallyFree, q, hq, hqRank⟩

end HodgeAtoms
