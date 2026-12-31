module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_pull

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- Take the moving weight complexes on the arm itself and
extend it to the refined character lattice. The chosen complexes
realize both dual bundles at every nonzero weight, including absent ones. -/
theorem bigJFixed_padded_native
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (s : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) :
    s 0 = 0 →
    ∀ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) →
        ∀ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X),
          (∀ l χ, χ ≠ 0 → Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) →
    let C := fun l => Function.extend s (B l) (fun _ => stackFiniteLocallyFree_zero _)
    let A : (Fin 1 →₀ ℤ) → DerivedCategory (DifferentialStackModules (OnBase F).X) := fun i =>
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd i))
    ∃ K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
      (∀ i, i ≠ 0 → Two[K i, (C (-1) i),
        (C 0 i)]) ∧
      (∀ i, i ≠ 0 → Nonempty (A i ≅ DerivedCategory.Q.obj (K (s i)))) ∧
      (∀ i ∉ Set.range s, IsZero (DerivedCategory.Q.obj (K i))) := by
  classical
  intro hs V hV B hB C A
  let D := CochainComplex (DifferentialStackModules (OnBase F).X) ℤ
  have hz := DerivedCategory.Q.map_isZero (isZero_zero D)
  let W := Function.extend s A (fun _ => DerivedCategory.Q.obj (0 : D))
  have existsK (i : Fin 1 →₀ ℤ) :
      ∃ K : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
        (i ≠ 0 → Two[K, (C (-1) i),
          (C 0 i)]) ∧
        (i ≠ 0 → Nonempty (DerivedCategory.Q.obj K ≅ W i)) := by
    by_cases hi : i = 0
    · exact ⟨0,fun h => (h hi).elim,fun h => (h hi).elim⟩
    unfold C W
    by_cases h : i ∈ Set.range s
    · obtain ⟨a,rfl⟩ := h
      rw [s.injective.extend_apply,s.injective.extend_apply,s.injective.extend_apply]
      have ha : a ≠ 0 := fun h => hi ((congrArg s h).trans hs)
      let χ := Multiplicative.ofAdd a
      obtain ⟨hfree,e,-⟩ := (mkSplitTorusWeightSummandsCompat 1 F hF.1 E desc).bundle_presentation V χ
      have outside : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero ((V.weightSubbundleComplex χ).X i) := by
        intro i h₁ h₀
        have : Mono ((V.weightSubbundleInclusion χ).f i) := by
          change Mono (image.ι _)
          infer_instance
        exact IsZero.of_mono ((V.weightSubbundleInclusion χ).f i) (hV i h₁ h₀)
      refine ⟨V.weightSubbundleComplex χ,fun _ => ⟨?_,?_,hfree _,hfree _,hB _ a ha,hB _ a ha⟩,fun _ => ⟨e⟩⟩
      · exact (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => outside i (by omega) (by omega)
      · exact (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => outside i (by omega) (by omega)
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h]
      obtain ⟨K,hK,h⟩ := bigJFixed_cap_empty (𝟙 (OnBase F).X.toSchPseudofunctor) 0 hz
      rw [stackFiniteLocallyFree_pullback_id_eq] at hK
      exact ⟨K,fun _ => hK,fun _ => h⟩
  choose K hK e using existsK
  refine ⟨K,hK,fun i hi => ?_,fun i hi => ?_⟩
  · have e' := (e (s i) (fun h => hi (s.injective (h.trans hs.symm)))).some.symm
    unfold W at e'
    rw [s.injective.extend_apply] at e'
    exact ⟨e'⟩
  · have e' := (e i (fun h => hi ⟨0,hs.trans h.symm⟩)).some
    unfold W at e'
    rw [Function.extend_apply' _ _ _ hi] at e'
    exact hz.of_iso e'

end HodgeAtoms
