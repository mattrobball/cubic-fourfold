module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.affine_charts
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- On a smooth connected projective complex curve, any invertible sheaf can be
twisted by an invertible sheaf so that both the twist and its tensor product
with the original sheaf have nonzero global sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections"]
theorem twist_with_sections
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left] (hC : Nonempty C.left)
    (L : C.left.Modules) [TauCeti.SheafOfModules.IsInvertible L] :
    ∃ A : C.left.Modules,
      TauCeti.SheafOfModules.IsInvertible A ∧
      (∃ s : Γ(A, ⊤), s ≠ 0) ∧
      (∃ s : Γ(TauCeti.SheafOfModules.tensorProduct C.left.sheaf L A, ⊤), s ≠ 0) := by
  have hEq : (C.left ↘ Spec ↧ℂ) = C.hom := rfl
  haveI : IsProjective C.hom := inferInstance
  haveI : IsProper C.hom := inferInstance
  haveI : IsProper (C.left ↘ Spec ↧ℂ) := by rw [hEq]; infer_instance
  haveI : SmoothOfRelativeDimension 1 (C.left ↘ Spec ↧ℂ) := by
    rw [hEq]; infer_instance
  haveI : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  haveI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  haveI : ∀ x : C.left, IsRegularLocalRing (C.left.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth C.hom
  haveI : AlgebraicGeometry.IsIntegral C.left :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk C.left
  haveI : C.left.IsCurveOver ℂ := IsCurveOver.of_smooth ℂ C.left
  obtain ⟨N, i, hi⟩ :=
    integral_projective_curve_closed_embedding_into_complex_projective_space C.left
  haveI : IsClosedImmersion i := hi
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ with h𝒜
  set O1 : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (1 : ℤ) with hO1
  set H1 : C.left.Modules := (pullback i).obj O1 with hH1
  have hX (j : Fin (N + 1)) :
      (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ∈ 𝒜 1 := by
    rw [h𝒜]
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  have hcov : ⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ :=
    (closedImmersion_proj_mvPolynomial_affine_charts N (Proj 𝒜) (𝟙 _)).2.2
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) O1 :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j => MvPolynomial.X j) hX hcov 1
  haveI : TauCeti.SheafOfModules.IsInvertible H1 :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback i O1
  set Pow : ℕ → C.left.Modules := fun n =>
    (TauCeti.SheafOfModules.nFoldSheafTensorPower C.left.sheaf H1 n).1 with hPow
  have hPowInv : ∀ n, 1 ≤ n → TauCeti.SheafOfModules.IsInvertible (Pow n) := by
    intro n hn
    rw [hPow]
    exact HodgeAtoms.Stack.isInvertible_nFoldSheafTensorPower C.left.sheaf H1 n hn
  obtain ⟨n₁, hn₁⟩ := ample_twist_evaluation_epimorphism N C.left i
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C.left).obj inferInstance
  obtain ⟨n₂, hn₂⟩ := ample_twist_evaluation_epimorphism N C.left i L inferInstance
  obtain ⟨n, hn1, hn2, hnn⟩ : ∃ n, n ≥ n₁ ∧ n ≥ n₂ ∧ 1 ≤ n :=
    ⟨max n₁ n₂ + 1, by omega, by omega, by omega⟩
  obtain ⟨G₁, -⟩ := hn₁ n hn1
  obtain ⟨G₂, -⟩ := hn₂ n hn2
  have hIso : TauCeti.SheafOfModules.tensorProduct C.left.sheaf
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C.left).obj (Pow n) ≅ Pow n :=
    TauCeti.SheafOfModules.tensorProductCongrLeft C.left.sheaf
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit C.left) ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft C.left.sheaf (Pow n)
  let G₁' : (Pow n).GeneratingSections :=
    (SheafOfModules.GeneratingSections.equivOfIso hIso) G₁
  let A' : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left := ⟨Pow n, hPowInv n hnn⟩
  have hGenA : A'.IsGloballyGenerated :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections).mpr
      ⟨G₁'⟩
  obtain ⟨x⟩ := hC
  obtain ⟨s, hs⟩ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff.mp hGenA) x
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C.left A'.obj := A'.property
  have hsne : s ≠ 0 := by
    intro h
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at hs
    simp at hs
  haveI : TauCeti.SheafOfModules.IsInvertible (Pow n) := hPowInv n hnn
  have hInvB : TauCeti.SheafOfModules.IsInvertible
      (TauCeti.SheafOfModules.tensorProduct C.left.sheaf L (Pow n)) :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct
  let B' : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left :=
    ⟨TauCeti.SheafOfModules.tensorProduct C.left.sheaf L (Pow n), hInvB⟩
  have hGenB : B'.IsGloballyGenerated :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff_nonempty_generatingSections).mpr
      ⟨G₂⟩
  obtain ⟨t, ht⟩ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGloballyGenerated_iff.mp hGenB) x
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C.left B'.obj := B'.property
  have htne : t ≠ 0 := by
    intro h
    rw [h, Scheme.Modules.nonvanishingLocus_zero] at ht
    simp at ht
  exact ⟨Pow n, hPowInv n hnn, ⟨s, hsne⟩, ⟨t, htne⟩⟩

end HodgeAtoms

end
