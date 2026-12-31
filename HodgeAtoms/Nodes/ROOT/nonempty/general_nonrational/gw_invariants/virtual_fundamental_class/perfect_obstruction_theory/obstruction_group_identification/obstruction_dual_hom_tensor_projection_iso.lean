module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_projection_iso_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_projection_iso_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_isIso_of_slices_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_derived_tensor_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] HodgeAtoms.Stack.preservesSheafificationForgetAddCommGrpCatInst
attribute [local instance] HodgeAtoms.Stack.wEqualsLocallyBijectiveAddCommGrpCatInst
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- On the base change of a morphism with affine nodal scheme charts to an affine test
scheme, the derived projection comparison for the finite locally free coefficient is an
isomorphism: pushing forward the degree-zero coefficient tensored with a degree `(-i)`
quasi-coherent coefficient agrees with pushing forward their ordinary tensor product. -/
@[blueprint "obstruction_dual_hom_tensor_projection_iso"]
theorem obstructionDualHomTensorProjectionIso
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (A : DifferentialStackModules Y')
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hCharts : hasAffineNodalSchemeCharts π) :
    ∀ (T : Over S) [IsAffine T.left]
        (g : StackOver.Hom (schemeOverStack T) moduli)
        (J : DifferentialStackModules (schemeStack T.left))
        (_hJ : SheafOfModules.isQuasicoherent
          (TauCeti.SheafOfModules.ringCatSheaf (Ret[schemeStack T.left])) J) (i : ℤ),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let πT : StackInGroupoids.Hom P T' :=
        TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' :=
        (TauCeti.Stack.twoFiberProduct.fst π g').vcomp F
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      Nonempty (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A)) ⊗
        (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J ≅
        RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
          (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP πT J))) := by
  intro T _ g J hJ i
  let T' := schemeStack T.left
  let g' : StackInGroupoids.Hom T' moduli.X := g.left
  let P := twoFibreProductStack π g'
  let hT := schemeStack_isDeligneMumford T.left
  let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
  let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
  let f : StackInGroupoids.Hom P Y' :=
    (TauCeti.Stack.twoFiberProduct.fst π g').vcomp F
  let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
  let Av := dmModulePullbackObj hY hP f A
  let AvT := dmModulePullbackObj hT hP πT J
  let A0 := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj Av
  let Ji : Der[T'] := (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J
  let B : Der[P] := (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
    (Av ⊗ AvT)
  have hAvfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[P])) Av :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (Ret[Y']) (Ret[P]) (inducedEtaleRingedToposMorphism f hY hP) hAfin
  obtain ⟨singleIso⟩ :=
    obstructionProjectionSingleTensorIso π F g' hM hU hY hT A hAfin hCharts J i
  let γ := (canonicalProjectionMorphism (Ret[T']) (Ret[P])
    (inducedEtaleRingedToposMorphism πT hT hP)).1
  let fGoal : RT.obj A0 ⊗ Ji ⟶ RT.obj B :=
    γ A0 Ji ≫ RT.map singleIso.hom
  show Nonempty (RT.obj A0 ⊗ Ji ≅ RT.obj B)
  obtain ⟨I, V, hVcov, hVchart⟩ := nodalChartBases_coversTop π g' hCharts
  let : ∀ j, Limits.PreservesFiniteLimits
      (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) (V j)) := fun j =>
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) (V j)).1.1
  let : ∀ j, Limits.PreservesFiniteColimits
      (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) (V j)) := fun j =>
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) (V j)).1.2
  let : ∀ j, (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) (V j)).Additive :=
    fun j =>
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) (V j)).1.2
  let : ∀ j, HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over (V j))) :=
    fun j => inferInstanceAs (HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf ((Ret[T']).over (V j)))))
  have hchart : ∀ j : I, IsIso
      ((SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) (V j)).mapDerivedCategory.map
        fGoal) := by
    intro j
    obtain ⟨Un, hAff, t, ht, hVj, ⟨cell⟩⟩ := hVchart j
    have hgen : ∀ (W0 : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor)
        (hW0 : W0 = ⟨AlgSpace.ofScheme.obj Un.base, t, ht⟩),
        letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.1
        letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.2
        letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0).Additive :=
          preservesFiniteColimits_le_additiveFunctor _ _ _
            (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.2
        letI : HasDerivedCategory.{1}
            (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0)) :=
          inferInstanceAs (HasDerivedCategory.{1}
            (SheafOfModules.{1} (ringCatSheaf ((Ret[T']).over W0))))
        IsIso ((SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0).mapDerivedCategory.map
          fGoal) := by
      intro W0 hW0
      subst hW0
      have hkey := nodalChartPullback_isIso_gamma π g' hM hU hT hCharts Av hAvfin J hJ i
        Un hAff t ht cell
      have hIs : IsIso (RT.map singleIso.hom) := Functor.map_isIso RT singleIso.hom
      have hchart' : IsIso ((Sheaf.ringedToposTotalLeftPullback (Ret[T'])
          (Ret[schemeStack Un.base]) (inducedEtaleRingedToposMorphism t hT
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Un.base)))).map fGoal) := by
        rw [show fGoal = γ A0 Ji ≫ RT.map singleIso.hom from rfl, Functor.map_comp]
        exact (isIso_comp_right_iff _ _).mpr hkey
      exact etaleChartSlice_isIso_of_pullback_isIso hT Un.base t ht fGoal hchart'
    exact hgen (V j) hVj
  have : IsIso fGoal :=
    derived_isIso_of_slices_isIso (R := Ret[T']) (U := V) hVcov (f := fGoal) hchart
  exact ⟨asIso fGoal⟩

end HodgeAtoms.Stack
