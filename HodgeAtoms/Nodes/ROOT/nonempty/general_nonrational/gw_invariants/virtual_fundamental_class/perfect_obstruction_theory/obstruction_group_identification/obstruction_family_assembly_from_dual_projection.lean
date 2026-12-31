module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_identification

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

/-- Step B1: the derived pullback of `E` is the internal dual of the base-changed
direct image, from the dual isomorphism and the base-change hypothesis. -/
private theorem auxDualIso
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (TYder : Der[Y']) (K : Der[moduli.X])
    (hK : Nonempty (K ≅ (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj
        ((dmStackDerivedPullback F hY hU).obj TYder)))
    (hDualE : letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      Nonempty (E ≅ (ihom K).obj (𝟙_ Der[moduli.X])))
    (hBC : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
        hY hU hP F r
      let V := (dmStackDerivedPullback F hY hU).obj TYder
      let baseChange :=
        (dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app TYder)
      let Lg := dmStackDerivedPullback g' hM hT
      letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      ∃ hBC : IsIso baseChange,
        haveI := hBC
        IsIso (monoidalInternalDualComparison Lg
            ((unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism π hM hU)).obj V) ≫
          (MonoidalClosed.pre (inv baseChange)).app (𝟙_ Der[T'])))
    (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli) :
    let T' := schemeStack T.left
    let g' : StackInGroupoids.Hom T' moduli.X := g.left
    let P := twoFibreProductStack π g'
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
    let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
    let f : StackInGroupoids.Hom P Y' := r.vcomp F
    let hT := schemeStack_isDeligneMumford T.left
    let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
    letI := (derivedSheafMonoidalClosed (Ret[moduli.X])).some
    letI := (derivedSheafMonoidalClosed (Ret[T'])).some
    Nonempty ((dmStackDerivedPullback g' hM hT).obj E ≅
      (ihom ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism πT hT hP)).obj
          ((dmStackDerivedPullback f hY hP).obj TYder))).obj (𝟙_ Der[T'])) := by
  obtain ⟨isoE⟩ := hDualE
  obtain ⟨isoK⟩ := hK
  obtain ⟨hBCiso, hDualIso⟩ := hBC T g
  haveI := hBCiso
  let g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X := g.left
  letI : MonoidalClosed Der[moduli.X] :=
    (derivedSheafMonoidalClosed (Ret[moduli.X])).some
  letI : MonoidalClosed Der[schemeStack T.left] :=
    (derivedSheafMonoidalClosed (Ret[schemeStack T.left])).some
  letI : (dmStackDerivedPullback g' hM
      (schemeStack_isDeligneMumford T.left)).Braided :=
    pullback_symmetric_monoidal _ _
      (inducedEtaleRingedToposMorphism g' hM (schemeStack_isDeligneMumford T.left))
  refine ⟨(dmStackDerivedPullback g' hM
      (schemeStack_isDeligneMumford T.left)).mapIso isoE ≪≫ ?_⟩
  refine (dmStackDerivedPullback g' hM
      (schemeStack_isDeligneMumford T.left)).mapIso
      ((Stacks.CategoryTheory.MonoidalClosed.preIso isoK).symm.app (𝟙_ _)) ≪≫ ?_
  let inv' := hDualIso.out.choose
  have h1 := hDualIso.out.choose_spec.1
  have h2 := hDualIso.out.choose_spec.2
  exact ⟨_, inv', h1, h2⟩

/-- Step B2: the base-changed direct image is the direct image of the single
complex of the pulled-back finite locally free sheaf. -/
private theorem auxSingleIso
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (A : DifferentialStackModules Y') (TYder : Der[Y'])
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj A ≅
      TYder))
    (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli) :
    let T' := schemeStack T.left
    let g' : StackInGroupoids.Hom T' moduli.X := g.left
    let P := twoFibreProductStack π g'
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
    let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
    let f : StackInGroupoids.Hom P Y' := r.vcomp F
    let hT := schemeStack_isDeligneMumford T.left
    let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
    Nonempty ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism πT hT hP)).obj
          ((dmStackDerivedPullback f hY hP).obj TYder) ≅
      (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism πT hT hP)).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            (dmModulePullbackObj hY hP f A))) := by
  intro T' g' P r πT f hT hP
  obtain ⟨isoS⟩ := hSingle
  haveI : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ _ A hAfin
  refine ⟨(unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism πT hT hP)).mapIso ?_⟩
  exact (dmStackDerivedPullback f hY hP).mapIso isoS.symm ≪≫
    asIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A)


end HodgeAtoms.Stack
