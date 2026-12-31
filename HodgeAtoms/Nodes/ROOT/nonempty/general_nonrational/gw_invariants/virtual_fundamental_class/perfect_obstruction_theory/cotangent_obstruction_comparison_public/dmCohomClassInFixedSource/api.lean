module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- `dmCohomClassInFixedSource` is additive. -/
theorem dmCohomClassInFixedSource_add
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) (x y : dmCohomGroup hY hT hP f π A J n) :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    dmCohomClassInFixedSource hY hT hP f π X v A J e n (x + y) =
      dmCohomClassInFixedSource hY hT hP f π X v A J e n x +
        dmCohomClassInFixedSource hY hT hP f π X v A J e n y := by
  let _ : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  dsimp only [dmCohomClassInFixedSource]
  rw [dmCohomGroupToSchemeCharts_add, map_add]

/-- `dmCohomClassInFixedSource` is natural in the coefficient `J`: composing a class with
the single-complex image of `𝟙 ⊗ π^*α` corresponds, under the coefficient isomorphisms and
the sheaf map `φ` compatible with the pulled-back tensor map, to applying `H(φ)`. -/
theorem dmCohomClassInFixedSource_naturality
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) {J J' : DifferentialStackModules T} (α : J ⟶ J')
    {F F' : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (e' : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J') ≅ F')
    (φ : F ⟶ F')
    (n : ℕ) (z : dmCohomGroup hY hT hP f π A J n) :
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    (((inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
            Q.object)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
          (etaleTopology (ofAlgSpace X).toSchPseudofunctor)).map
        ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))).map
          ((modulePullback (structureSheafCommRing P.toSchPseudofunctor)
              (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism v hP (algebraicSpace_isDeligneMumford X))).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α))) ≫ e'.hom = e.hom ≫ φ) →
    dmCohomClassInFixedSource hY hT hP f π X v A J' e' n
        (z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
          (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
            (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
              (structureSheafCommRing P.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism π hT hP)).map α)) =
      Sheaf.H.map φ n (dmCohomClassInFixedSource hY hT hP f π X v A J e n z) := by
  intro hsq
  let _ : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  dsimp only [dmCohomClassInFixedSource]
  rw [dmCohomGroupToSchemeCharts_naturality, ← Sheaf.H.map_comp_apply, ← hsq,
    Sheaf.H.map_comp_apply]
  rfl

end HodgeAtoms.Stack
