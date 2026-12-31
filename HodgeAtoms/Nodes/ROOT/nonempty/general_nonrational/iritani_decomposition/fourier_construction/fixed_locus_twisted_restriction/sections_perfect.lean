module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.prestable_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.api
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

/-- The pulled tangent sections of the universal prestable map
are perfect on the test stack. -/
theorem bigJFixed_sections_perfect (T : PrestableTheory Y n β)
    {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (x : StackInGroupoids.Hom W M(Y,n,β).X)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K) :
    let π : StackInGroupoids.Hom (twoFibreProductStack T.p T.q) M(Y,n,β).X := fst(T.p,T.q)
    let N := (R*(π,T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback T.theory.F (SDM Y.scheme) T.theory.hU).obj (complexDual K))
    ∃ P : (etaleLocallyPerfect W.toSchPseudofunctor).FullSubcategory,
      Nonempty ((dmStackDerivedPullback x T.theory.hM hW).obj N ≅
        (etaleDerivedModuleEquivalence W hW).functor.obj P.obj.obj) := by
  intro π N
  have hc : hasAffineNodalSchemeCharts π := by
    apply hasAffineNodalSchemeCharts_of_prestableModels
    intro B b
    obtain ⟨R,C,f,hf,_,e⟩ := T.prestableModels B b
    exact ⟨R,C,f,hf,e⟩
  have hr := (bigJFixed_universal_nodal T).2.2.2.2.2.1.representable
  obtain ⟨tr,htr⟩ := normalizedSchemeTraceFamilyExists.{0}
  obtain ⟨P,⟨i⟩⟩ := bigJFixed_arm_perfect T.theory.hU T.theory.hM (SDM Y.scheme)
    π T.theory.F M(Y,n,β).toBase hr hc tr htr hK
  obtain ⟨hq,hp⟩ := etalePerfectPullback x T.theory.hM hW P
  exact ⟨⟨⟨_,hq⟩,hp⟩,⟨(dmStackDerivedPullback x T.theory.hM hW).mapIso i ≪≫
    (etaleDerivedModuleEquivalence W hW).counitIso.symm.app _⟩⟩

end HodgeAtoms.Stack
