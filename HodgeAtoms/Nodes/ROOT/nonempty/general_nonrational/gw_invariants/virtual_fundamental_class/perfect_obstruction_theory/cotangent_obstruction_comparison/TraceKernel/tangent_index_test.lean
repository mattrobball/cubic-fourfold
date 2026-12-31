module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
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

/-- The index pulls back to the pushforward of the ordinary tangent bundle
placed in degree zero on the test curve. -/
theorem dmTangentIndex_test_iso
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
    let V := (dmStackDerivedPullback F hY hU).obj TYder
    let K := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj V
    IsIso ((dmDerivedBaseChangeComparison π g' hU hM hT hP).app V) →
    Nonempty ((dmStackDerivedPullback g' hM hT).obj K ≅
      (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism πT hT hP)).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            (dmModulePullbackObj hY hP f A))) := by
  intro T' g' P r πT f hT hP V K hbc
  obtain ⟨isoS⟩ := hSingle
  have : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ _ A hAfin
  let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
  let comp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r
  refine ⟨asIso ((dmDerivedBaseChangeComparison π g' hU hM hT hP).app V) ≪≫
    RT.mapIso (comp.symm.app TYder ≪≫ ?_)⟩
  exact (dmStackDerivedPullback f hY hP).mapIso isoS.symm ≪≫
    asIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 A)

end HodgeAtoms.Stack
