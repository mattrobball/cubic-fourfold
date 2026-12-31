module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.retract_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.id_sub
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_projector_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.presentation_retract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_subcomplex_retract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_projector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.weight_zero.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_retraction

/-!
# The moving part of an equivariant two-term presentation
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- An equivariant two-term presentation by vector bundles of a complex on a stack with trivial
action of a rank-one torus gives a two-term presentation of its moving part. -/
theorem exists_movingTwoTermPresentation {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      hF.1 (trivialDmStackGroupAction Spl(k, 1) F) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction Spl(k, 1) F)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1) K desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) :
    ∃ R : MovingTwoTermPresentation F hF K, R.descent = desc := by
  let W : SplitTorusWeightSummandsObjData 1 F hF.1 K desc :=
    mkSplitTorusWeightSummandsObjData 1 F hF.1 K desc
  obtain ⟨ρ, hjρ, hρj⟩ := exists_movingRetraction W
  obtain ⟨dm, hdm⟩ := equivariantDescentOfEquivariantRetract hF.1 _ desc
    (𝟙 K - derivedWeightProjector 1 F hF.1 K desc 1)
    (isEquivariantDerivedHom_id_sub hF.1 _ desc _
      (derivedWeightProjector_isEquivariant 1 F hF.1 desc 1))
    W.movingIncl ρ hjρ hρj
  obtain ⟨P, retr, hP, hretr, hP'⟩ := V.exists_weightSubbundleRetract 1
  have hPP : P ≫ P = P := by
    rw [← hP', Category.assoc, reassoc_of% hretr]
  have hE : (𝟙 V.complex - P) ≫ (𝟙 V.complex - P) = 𝟙 V.complex - P := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, hPP,
      sub_self, sub_zero]
  have hEn : ∀ n : ℤ, (𝟙 V.complex - P).f n = 𝟙 (V.complex.X n) - P.f n := fun n => rfl
  have hPeq := fun n : ℤ => (isEquivariantModuleHom_iff 1 F hF.1 (V.lin n) (V.lin n) (P.f n)).mp
    ((hP n) ▸ moduleWeightProjector_isEquivariant 1 F hF.1 (V.complex.X n) (V.quasicoherent n)
      (V.lin n) 1)
  have hQ : DerivedCategory.Q.map (𝟙 V.complex - P) ≫ V.iso.hom =
      V.iso.hom ≫ ρ ≫ W.movingIncl := by
    rw [hρj, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      cochain_derivedWeightProjector_eq 1 F hF.1 K desc V.complex V.lin V.diff_equivariant V.iso
        V.compatible V.quasicoherent 1 P hP]
  obtain ⟨N, i, t, hit, hti, hi⟩ := EquivariantVectorBundlePresentation.exists_retractPresentation
    hF.1 _ _ _ desc dm W.movingIncl hdm ρ hjρ V (𝟙 V.complex - P) hE (fun n => by
      have h1 := dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor Spl(k, 1).X
        (OnBase F)) hF.1 (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      have h2 := dmModulePullback_additive (trivialDmStackGroupAction Spl(k, 1) F).smul hF.1
        (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
      rw [hEn, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_sub,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
        Preadditive.comp_sub, Category.id_comp, Category.comp_id]
      exact congrArg (fun f => (V.lin n).lin.hom - f) (hPeq n)) hQ
  have hitn : ∀ n : ℤ, i.f n ≫ t.f n = 𝟙 (N.complex.X n) := fun n => by
    rw [← HomologicalComplex.comp_f, hit, HomologicalComplex.id_f]
  have hiP : i ≫ P = 0 := by
    have h : i ≫ (𝟙 V.complex - P) = i := by
      rw [← hti, reassoc_of% hit]
    rwa [Preadditive.comp_sub, Category.comp_id, sub_eq_self] at h
  have hiPn : ∀ n : ℤ, i.f n ≫ P.f n = 0 := fun n => by
    rw [← HomologicalComplex.comp_f, hiP, HomologicalComplex.zero_f]
  refine ⟨⟨desc, W, dm, hdm, N, fun l h1 h2 => ?_, fun l => ?_⟩, rfl⟩
  · rw [Limits.IsZero.iff_id_eq_zero, ← hitn l, (hV l h1 h2).eq_zero_of_tgt (i.f l),
      Limits.zero_comp]
  · apply moduleWeightSubsheaf_isZero_of_projector_eq_zero
    have hn := (splitTorus_moduleWeightProjectors 1 F hF.1).2.2.1 (N.quasicoherent l)
      (V.quasicoherent l) (N.lin l) (V.lin l) (i.f l)
      ((isEquivariantModuleHom_iff 1 F hF.1 (N.lin l) (V.lin l) (i.f l)).mpr (hi l)) 1
    rw [← hP l, hiPn l] at hn
    have : IsSplitMono (i.f l) := ⟨⟨t.f l, hitn l⟩⟩
    rw [← cancel_mono (i.f l), ← hn, Limits.zero_comp]

end HodgeAtoms
