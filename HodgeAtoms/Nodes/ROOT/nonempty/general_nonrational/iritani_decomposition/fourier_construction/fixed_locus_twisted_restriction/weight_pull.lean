module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.dm_bounded_bundle_pullback
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_dual_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

/-- If a bundle `B` realizes the dual of a module `M` which is itself realized by a bundle, then
the pullback of `B` realizes the dual of the pullback of `M`. -/
theorem bigJFixed_dual_pull {Y Z : StackInGroupoids.{0}} (a : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) (M : DifferentialStackModules Z)
    (B C : StackFiniteLocallyFreeModule Z) (eC : EtaleOf C ≅ M) (eB : EtaleOf B ≅ M.dual) :
    Nonempty (EtaleOf (stackFiniteLocallyFree_pullback a B) ≅
      ((dmModulePullback a hZ hY).obj M).dual) := by
  obtain ⟨p⟩ := bigJFixed_etale_bundle_pullback a hZ hY B
  obtain ⟨d⟩ := bigJFixed_etale_dual_pullback a hZ hY C
  exact ⟨p.symm ≪≫ (dmModulePullback a hZ hY).mapIso (eB ≪≫
      SheafOfModules.dualIso (R := structureSheafCommRing Z.toSchPseudofunctor) eC.symm) ≪≫ d ≪≫
    SheafOfModules.dualIso (R := structureSheafCommRing Y.toSchPseudofunctor)
      ((dmModulePullback a hZ hY).mapIso eC)⟩

/-- A two-term complex of bundles whose term duals are realized by `B` pulls back to such a complex,
realized by the pullbacks of `B`, and it represents the derived pullback. -/
theorem bigJFixed_complex_pull {Y Z : StackInGroupoids.{0}} (a : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) [ConnectedSpace (StackPoints Z)]
    (K : CochainComplex (DifferentialStackModules Z) ℤ) [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    (hK : ∀ l, FLF[K.X l]) (B : ℤ → StackFiniteLocallyFreeModule Z)
    (eB : ∀ l, Nonempty (EtaleOf (B l) ≅ (K.X l).dual)) :
    ∃ K' : CochainComplex (DifferentialStackModules Y) ℤ,
      K'.IsStrictlyGE (-1) ∧ K'.IsStrictlyLE 0 ∧ (∀ l, FLF[K'.X l]) ∧
      (∀ l, Nonempty (EtaleOf (stackFiniteLocallyFree_pullback a (B l)) ≅ (K'.X l).dual)) ∧
      Nonempty (DerivedCategory.Q.obj K' ≅
        (dmStackDerivedPullback a hZ hY).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨K', hge, hle, hX, hQ⟩ := exists_termwise_dmStackDerivedPullback a hZ hY (-1) 0 K hK
  refine ⟨K', hge, hle, fun l => ?_, fun l => ?_, hQ⟩
  · exact (SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))).prop_of_iso (hX l).some.symm
      (dmModulePullback_isFiniteLocallyFree a hZ hY _ (hK l))
  · obtain ⟨C, _, _, ⟨eC⟩⟩ := exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hZ (K.X l) (hK l)
    obtain ⟨d⟩ := bigJFixed_dual_pull a hZ hY (K.X l) (B l) C eC (eB l).some
    exact ⟨d ≪≫ SheafOfModules.dualIso (R := structureSheafCommRing Y.toSchPseudofunctor)
      (hX l).some.symm⟩

variable {k : Type} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsDeligneMumford (OnBase F).X)
  {E : DerivedCategory (DifferentialStackModules (OnBase F).X)} {desc : _}
  (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F)
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF)
    (groupSchemeActionTriple_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF) E desc)

/-- The weight part of a two-term equivariant complex, pulled back along any map, is represented by
the complex of the pulled back weight subsheaves of a presentation. The pullbacks of bundles which
realize the duals of the weight subsheaves realize the duals of its terms. -/
theorem bigJFixed_weight_pull [ConnectedSpace (StackPoints (OnBase F).X)]
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → IsZero (V.complex.X l)) (χ : Fin r →₀ ℤ)
    (B : ℤ → StackFiniteLocallyFreeModule (OnBase F).X)
    (hB : ∀ l, Nonempty (EtaleOf (B l) ≅ (moduleWeightSubsheaf r F hF (V.complex.X l)
      (V.quasicoherent l) (V.lin l) (Multiplicative.ofAdd χ)).dual))
    {Y : StackInGroupoids.{0}} (a : StackInGroupoids.Hom Y (OnBase F).X) (hY : IsDeligneMumford Y) :
    ∃ K : CochainComplex (DifferentialStackModules Y) ℤ,
      K.IsStrictlyGE (-1) ∧ K.IsStrictlyLE 0 ∧ (∀ l, FLF[K.X l]) ∧
      (∀ l, Nonempty (EtaleOf (stackFiniteLocallyFree_pullback a (B l)) ≅ (K.X l).dual)) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ (dmStackDerivedPullback a hF hY).obj
        ((mkSplitTorusWeightSummandsObjData r F hF E desc).summand (Multiplicative.ofAdd χ))) := by
  obtain ⟨hfree, e, -⟩ :=
    (mkSplitTorusWeightSummandsCompat r F hF E desc).bundle_presentation V (Multiplicative.ofAdd χ)
  have hz : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero ((V.weightSubbundleComplex (Multiplicative.ofAdd χ)).X i) := by
    intro i h₁ h₀
    have : Mono ((V.weightSubbundleInclusion (Multiplicative.ofAdd χ)).f i) := by
      change Mono (image.ι _)
      infer_instance
    exact IsZero.of_mono ((V.weightSubbundleInclusion (Multiplicative.ofAdd χ)).f i) (hV i h₁ h₀)
  have : (V.weightSubbundleComplex (Multiplicative.ofAdd χ)).IsStrictlyGE (-1) :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i (by omega) (by omega)
  have : (V.weightSubbundleComplex (Multiplicative.ofAdd χ)).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega) (by omega)
  obtain ⟨K, h₁, h₂, h₃, h₄, ⟨q⟩⟩ := bigJFixed_complex_pull a hF hY
    (V.weightSubbundleComplex (Multiplicative.ofAdd χ)) hfree B hB
  exact ⟨K, h₁, h₂, h₃, h₄, ⟨q ≪≫ (dmStackDerivedPullback a hF hY).mapIso e⟩⟩

end HodgeAtoms
