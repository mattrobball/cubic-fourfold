module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_tangent_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Basic

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The tangent pushforward used by the concrete trace kernel admits a left dual,
and its actual base-change mate is invertible at every scheme test. -/
theorem stableMapTraceKernel_pushforward
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let Y' := schemeStack Y.scheme
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := derivedSheafMonoidalClosedData (Ret[Y'])
    let V := (dmStackDerivedPullback F hY hU).obj ((ihom Ω₀).obj (𝟙_ Der[Y']))
    let W := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj V
    (∃ Z : Der[M], Nonempty (ExactPairing Z W)) ∧
      ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
        let hT := schemeStack_isDeligneMumford T.left
        let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
        IsIso ((dmDerivedBaseChangeComparison π g.left hU hM hT hP).app V) := by
  intro S moduli M U π Y' Ω Ω₀ V W
  have hg := nodalSchemeCharts_proper_flat_fp π hU hM hc
  have hf := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hFull hc
  obtain ⟨A, A', d, hA, hA', ⟨e⟩, _, hbc⟩ :=
    universalStableMapTangentIndex Y n β p q hM hU hY hS hg.1 hg.2 F hf
  let ad := letI := derivedSheafMonoidalClosedData (Ret[Y']); ihom.adjunction Ω₀
  let ad' := letI := (derivedSheafMonoidalClosed (Ret[Y'])).some; ihom.adjunction Ω₀
  let t := (Adjunction.rightAdjointUniq ad ad').app (𝟙_ Der[Y'])
  let v := (dmStackDerivedPullback F hY hU).mapIso t
  constructor
  · let r : (ComplexShape.up ℤ).Rel 0 1 := by decide
    let D := HomologicalComplex.double d r
    have hpb : Limits.HasPullbacks (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    have hz : ∀ i, (i < 0 ∨ 1 < i) → Limits.IsZero (D.X i) :=
      fun i hi => HomologicalComplex.isZero_double_X d r i (by omega) (by omega)
    have hb : ∀ i, 0 ≤ i → i ≤ 1 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) (D.X i) := by
      intro i h₀ h₁
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
          (HomologicalComplex.doubleXIso₀ d r).symm hA
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M]))).prop_of_iso
          (HomologicalComplex.doubleXIso₁ d r (by decide)).symm hA'
    obtain ⟨pair⟩ := derivedQ_exactPairing_of_bounded_finite_locally_free (Ret[M]) D 0 1 hz hb
    let w : W ≅ DerivedCategory.Q.obj D :=
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).mapIso v ≪≫ e
    let Z := DerivedCategory.Q.obj ((sheafCochainDual (Ret[M])).obj (Opposite.op D))
    exact ⟨Z, ⟨exactPairingCongr (Iso.refl Z) w⟩⟩
  · intro T g hT hP
    apply (NatTrans.isIso_app_iff_of_iso
      (dmDerivedBaseChangeComparison π g.left hU hM hT hP) v).mpr
    have ht := hbc T g
    exact (isIso_comp_right_iff _ _).mp ht

end HodgeAtoms.Stack
