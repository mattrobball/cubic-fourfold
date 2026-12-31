module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_tangent_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_cohom_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_index_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_index_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_amp_canonical_transfer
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
/-- Above degree one the tangent cohomology of every affine stable-map test vanishes. -/
theorem dmTraceKernel_test_vanishing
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
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
    ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : DifferentialStackModules (schemeStack T.left)) (_ : J.IsQuasicoherent)
      (i : ℤ), 1 < i → ∀ z : dmCohomGroup hY (schemeStack_isDeligneMumford T.left)
        (dmStackFibreProduct_isDeligneMumford π g.left hU hM (schemeStack_isDeligneMumford T.left))
        ((TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F)
        (TauCeti.Stack.twoFiberProduct.snd π g.left) TY J i, z = 0 := by
  intro S moduli M U π Y' Ω TY T _ g J hJ i hi z
  have hg := nodalSchemeCharts_proper_flat_fp π hU hM hc
  have hf := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hFull hc
  obtain ⟨hPerfK, _, hBC⟩ :=
    universalStableMapIndexBounds Y n β p q hM hU hY hS hg.1 hg.2 F hf
  have hPerf := obstructionAmpCanonicalTransferZeroOne Y n β hM _ hPerfK
  obtain ⟨hSingle, hTY⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  refine affineObstructionCohomVanish π F hM hU hY TY hTY hc T g _ hPerf J hJ i hi ?_ z 0
  refine dmTangentIndex_test_iso π F hM hU hY TY _ hTY hSingle T g ?_
  exact (isIso_comp_right_iff _ _).mp (hBC T g).choose

end HodgeAtoms.Stack
