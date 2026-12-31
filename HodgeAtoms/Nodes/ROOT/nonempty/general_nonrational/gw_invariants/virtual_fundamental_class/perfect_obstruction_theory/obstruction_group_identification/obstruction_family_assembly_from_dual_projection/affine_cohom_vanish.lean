module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_pullback_tensor_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_projection_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import Mathlib.CategoryTheory.HomCongr


public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- Positive vanishing for the cohomology group on the test curve follows
from amplitude of K on the base and its identification after base change. -/
theorem affineObstructionCohomVanish
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (A : DifferentialStackModules Y')
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hCharts : hasAffineNodalSchemeCharts π)
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (K : Der[moduli.X])
    (hPerfK : perfectAmplitudeZeroOne moduli.X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence moduli.X hM).inverse.obj K))
    (J : DifferentialStackModules (schemeStack T.left)) (hJ : J.IsQuasicoherent)
    (i : ℤ) (hi : 1 < i) :
      let T' := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let P := twoFibreProductStack π g.left
      let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let p : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g.left
      let f : StackInGroupoids.Hom P Y' := (TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F
      let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hT hP)
      let B := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
        (dmModulePullbackObj hY hP f A)
      Nonempty ((dmStackDerivedPullback g.left hM hT).obj K ≅ R.obj B) →
        ∀ z z' : dmCohomGroup hY hT hP f p A J i, z = z' := by
  intro T' hT P hP p f R B hd z z'
  obtain ⟨d⟩ := hd
  let φ := inducedEtaleRingedToposMorphism p hT hP
  let L := ringedToposTotalLeftPullback (Ret[T']) (Ret[P]) φ
  letI : L.Braided := pullback_symmetric_monoidal _ _ φ
  let N := (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J
  let Z := (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
    (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP p J)
  let G := dmStackDerivedPullback g.left hM hT
  obtain ⟨proj⟩ := obstructionDualHomTensorProjectionIso π F hM hU hY A hAfin
    hCharts T g J hJ i
  let t : G.obj K ⊗ N ≅ R.obj Z := (tensorRight N).mapIso d ≪≫ proj
  let adj : L ⊣ R := (derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj
  let toTensor : (𝟙_ Der[P] ⟶ Z) ≃ (𝟙_ Der[T'] ⟶ G.obj K ⊗ N) :=
    ((Functor.Monoidal.εIso L).homCongr (Iso.refl Z)).trans
      ((adj.homEquiv (𝟙_ Der[T']) Z).trans ((Iso.refl _).homCongr t.symm))
  have van := affinePullbackTensorVanish hM K hPerfK T.left g.left J hJ i hi
  apply toTensor.injective
  exact (van _).trans (van _).symm

end HodgeAtoms.Stack
