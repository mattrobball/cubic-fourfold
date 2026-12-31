module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_qc_model.finite_affine_cover
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_qc_model.affine_chart_representable
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_qc_model.affine_chart_product
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_qc_model.two_term_of_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import Mathlib.Algebra.Homology.ShortComplex.ShortExact


public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512

/-- The underlying nonequivariant two-extension on the stable map stack. -/
theorem stableMapFibreQcModel
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M := stableMapDMRealization Y n β
    ∀ (hM : IsDeligneMumford M.X) (K : DerivedCategory (DifferentialStackModules M.X)),
      PerfectAmplitudeComplex M.X hM K →
      ∃ (D : CochainComplex (DifferentialStackModules M.X) ℤ),
        (∀ j, (SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (D.X j)) ∧
        D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧ Nonempty (DerivedCategory.Q.obj D ≅ K) := by
  intro M hM K hK
  obtain ⟨m, W, w, hw_et, hAff, hpres, hcov⟩ :=
    exists_finite_affine_etale_cover_with_presentation Y n β hM K hK
  have hw_aff : ∀ k, IsRepresentableWith affineOverTest.{0} (w k) := by
    intro k
    haveI : IsAffine (W k) := hAff k
    exact stableMap_affine_chart_affineOverTest Y n β (W k) (w k)
  let R := ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)
  have hWeak : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent R) :=
    HodgeAtoms.Stack.isWeakSerreClass_isQuasicoherent_smallRing_aux hM
  haveI : Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent R) := hWeak
  have hZero : SheafOfModules.isQuasicoherent R (0 : SheafOfModules.{1} R) := by
    obtain ⟨Z0, hZ0, hZqc⟩ :=
      (Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass.toContainsZero
        (P := SheafOfModules.isQuasicoherent R)).exists_zero
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso
      (hZ0.iso (isZero_zero (SheafOfModules.{1} R))) hZqc
  have hCoker : (SheafOfModules.isQuasicoherent R).IsClosedUnderCokernels :=
    Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass.toIsClosedUnderCokernels
  have hExt : (SheafOfModules.isQuasicoherent R).IsClosedUnderExtensions :=
    Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass.toIsClosedUnderExtensions
  have hBiprod : ∀ {A B : SheafOfModules.{1} R},
      (SheafOfModules.isQuasicoherent R) A →
      (SheafOfModules.isQuasicoherent R) B →
      (SheafOfModules.isQuasicoherent R) (A ⊞ B) := by
    intro A B hA hB
    let S : ShortComplex (SheafOfModules.{1} R) :=
      ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd biprod.inl_snd
    have hSplit : S.Splitting :=
      { r := biprod.fst
        s := biprod.inr
        f_r := biprod.inl_fst
        s_g := biprod.inr_snd
        id := biprod.total }
    have hS : S.ShortExact := hSplit.shortExact
    exact hExt.prop_X₂_of_shortExact hS hA hB
  obtain ⟨I, hIqc, α, hαMono⟩ :=
    exists_affine_cover_mono_single hM hBiprod K m W w hw_et hw_aff hpres hcov
  obtain ⟨hKqc, hKvan⟩ := perfectAmplitudeComplex_qc_bounded hM K hK
  have hKqc' : ∀ i : ℤ, (SheafOfModules.isQuasicoherent R)
      ((DerivedCategory.homologyFunctor (SheafOfModules.{1} R) i).obj K) := by
    intro i
    simpa only [DerivedCategory.homologyFunctor] using hKqc i
  have hKvan' : ∀ n : ℤ, n ≠ -1 → n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{1} R) n).obj K) := by
    intro n hn1 hn0
    simpa only [DerivedCategory.homologyFunctor] using hKvan n hn1 hn0
  exact exists_twoTerm_of_mono_single (P := SheafOfModules.isQuasicoherent R)
    hZero hBiprod hCoker hExt K hKqc' hKvan' I hIqc α hαMono

end HodgeAtoms
