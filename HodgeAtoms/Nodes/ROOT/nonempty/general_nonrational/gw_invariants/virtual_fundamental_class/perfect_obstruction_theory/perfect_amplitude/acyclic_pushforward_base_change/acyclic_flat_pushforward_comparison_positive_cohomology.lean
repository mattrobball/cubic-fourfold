module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison_degree_zero
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.BaseChangeAffineOpenSquare
import StacksFrontier.AlgebraicGeometry.Perfect.AcyclicDirectImageBaseChange
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineBaseReduction
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffineBaseInduction
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineIntersectionComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.AcyclicDirectImageBaseChange
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Positive cohomology remains zero after base change in the acyclic flat pushforward theorem. -/
@[blueprint "acyclic_flat_pushforward_comparison_positive_cohomology"]
theorem acyclicFlatPushforwardComparisonPositiveCohomology
    {C S C' T : Scheme.{u}} {π : C ⟶ S} {π' : C' ⟶ T}
    {g : T ⟶ S} {g' : C' ⟶ C} (square : IsPullback g' π' π g)
    [QuasiCompact π] (hDiag : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π))
    (E : C.Modules) [E.IsQuasicoherent]
    (hFlat : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (V : C.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S, U) Γ(E, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S, U) Γ(E, V))
    (hAcyclic : ∀ (U : S.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) :
    ∀ (V : T.Opens), IsAffineOpen V → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn
        ((Scheme.Modules.pullback g').obj E) i (π' ⁻¹ᵁ V)) := by
  classical
  have : IsAffineHom (pullback.diagonal π) := hDiag
  have : QuasiSeparated π := ⟨inferInstance⟩
  have : QuasiCompact π' := MorphismProperty.of_isPullback square inferInstance
  have : QuasiSeparated π' := MorphismProperty.of_isPullback square inferInstance
  let G := (Scheme.Modules.pullback g').obj E
  have : G.IsQuasicoherent := AffineBaseChange.isQuasicoherent_pullback g' E
  have hFlatOver : IsFlatOver π.toLRSHom.toShHom E := by
    apply ((isFlatOver_tfae π E).out 1 2).mpr
    intro V hV U hU hVU
    exact hFlat U hU V hV hVU
  have hlocal : ∀ (U : S.Opens) (hU : IsAffineOpen U) (V : T.Opens)
      (hV : IsAffineOpen V), V ≤ g ⁻¹ᵁ U → ∀ i : ℕ, 0 < i →
      Subsingleton (Scheme.Modules.cohomologyOn G i (π' ⁻¹ᵁ V)) := by
    intro U hU V hV hVU i hi
    let W := π ⁻¹ᵁ U
    let W' := π' ⁻¹ᵁ V
    have hle : W' ≤ g' ⁻¹ᵁ W :=
      TopDegreeBaseChange.preimage_le_preimage_of_isPullback square hVU
    have H := square.isPullback_resLE_preimage hU hV hVU hle
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict] at H
    have hres := (isPullback_morphismRestrict π U).flip
    have : QuasiCompact (π ∣_ U) := MorphismProperty.of_isPullback hres inferInstance
    have : IsAffine U.toScheme := hU
    have : CompactSpace W.toScheme := QuasiCompact.compactSpace_of_compactSpace (π ∣_ U)
    have : IsAffineHom (pullback.diagonal (terminal.from W.toScheme)) := by
      refine isAffineHom_diagonal_iff.mpr fun _ _ A _ B _ hA hB ↦ ?_
      apply (W.ι.isAffineOpen_iff_of_isOpenImmersion).mp
      rw [Stacks.Cohomology.BaseChangeCover.image_inf_of_isOpenImmersion]
      exact isAffineHom_diagonal_iff.mp hDiag U hU
        _ ((W.ι.image_le_opensRange A).trans W.opensRange_ι.le)
        _ ((W.ι.image_le_opensRange B).trans W.opensRange_ι.le)
        (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hA)
        (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hB)
    let F := (Scheme.Modules.pullback W.ι).obj E
    have : F.IsQuasicoherent := AffineBaseChange.isQuasicoherent_pullback W.ι E
    have hflat : IsFlatOver (π ∣_ U).toLRSHom.toShHom F :=
      isFlatOver_of_moduleIso _ ((Stacks.ProjectiveBundleQuotients.pullbackIso W.ι).app E).symm
        (@modulePullback_isFlatOver _ _ _ _ _ _ _ _ hres E ‹_› hFlatOver)
    have hvan : ∀ j : ℕ, 0 < j → Subsingleton
        (((moduleGlobalSections W.toScheme).rightDerived j).obj F) := by
      intro j hj
      have hv : Subsingleton (Scheme.Modules.cohomologyOn E j W) := hAcyclic U hU j hj
      have ht : Subsingleton (Scheme.Modules.cohomologyOn F j ⊤) :=
        (Equiv.subsingleton_congr (Equiv.ofBijective _ (W.cohomologyOnPullbackι_bijective E j))).mp hv
      have hg : Subsingleton (Scheme.Modules.Cohomology F j) :=
        (Equiv.subsingleton_congr (Scheme.Modules.cohomologyOnTopIso F j).addCommGroupIsoToAddEquiv.toEquiv).mp ht
      exact ModuleCat.subsingleton_of_isZero
        (Stacks.Cohomology.Cech.isZero_rightDerived_evaluation_of_isZero_hgroup W.toScheme ⊤ F j
          ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
            W.toScheme j F).mpr hg))
    have hpos : Subsingleton (((moduleGlobalSections W'.toScheme).rightDerived i).obj
        ((Scheme.Modules.pullback (g'.resLE W W' hle)).obj F)) := by
      exact acyclicBaseChangePositive (g.appLE U V hVU).hom H F
        (isFlatOver_comp_iso (π ∣_ U) hU.isoSpec F hflat) hvan i hi
    have he : ((Scheme.Modules.pullback (g'.resLE W W' hle)).obj F) ≅
        ((Scheme.Modules.pullback W'.ι).obj G) := by
      exact (Scheme.Modules.pullbackComp (g'.resLE W W' hle) W.ι).app E ≪≫
        (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι g' hle)).app E ≪≫
        ((Scheme.Modules.pullbackComp W'.ι g').app E).symm
    have hpos' := subsingleton_rightDerived_of_iso he i hpos
    have hg : Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback W'.ι).obj G) i) := by
      apply (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
        W'.toScheme i _).mp
      exact (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
        W'.toScheme.ringCatSheaf ⊤ i _ ).mp (@ModuleCat.isZero_of_subsingleton _ _ _ hpos' )
    have ht : Subsingleton (Scheme.Modules.cohomologyOn ((Scheme.Modules.pullback W'.ι).obj G) i ⊤) :=
      (Equiv.subsingleton_congr (Scheme.Modules.cohomologyOnTopIso _ i).addCommGroupIsoToAddEquiv.toEquiv).mpr hg
    exact (Equiv.subsingleton_congr (Equiv.ofBijective _ (W'.cohomologyOnPullbackι_bijective G i))).mpr ht
  intro V hV i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hz : IsZero ((π'.higherDirectImage (n + 1)).obj G) := by
    apply π'.isZero_higherDirectImage_succ_of_isBasis G n g.isBasis_range_affineOpens_le_preimage
    rintro _ ⟨⟨⟨V, U⟩, hVU⟩, rfl⟩
    exact hlocal U U.property V V.property hVU (n + 1) (Nat.succ_pos n)
  have hs : Subsingleton Γ((π'.higherDirectImage (n + 1)).obj G, V) := by
    have hz' := (Stacks.SheafOfModulesEvaluation.isZero_iff_forall_isZero_evaluation
      T.ringCatSheaf _).mp hz (Opposite.op V)
    exact ModuleCat.subsingleton_of_isZero hz'
  exact (Equiv.subsingleton_congr (π'.higherDirectImageSectionsAddEquiv G (n + 1) hV).toEquiv).mpr hs

end HodgeAtoms
