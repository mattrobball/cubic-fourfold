module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.differential_model
/-!
# The étale differentials on scheme charts
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The étale differentials of a smooth scheme over an affine base pull back, on scheme charts, to
the quasi-coherent pullback of the scheme differentials. -/
theorem exists_differentialRealization
    {R : CommRingCat.{u}} {Y : Scheme.{u}} (y : Y ⟶ Spec R)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (EtaleRing Y))
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec R)) (SDM Y)).structureMap).1)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (X : AlgSpace.{u})
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f)) :
    ∃ eΩ : (restrictModuleToSchemeCharts X).obj
          (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
            (dmModulePullbackObj (SDM Y) hP fP (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism (schemeStackMap y)
                (SDM (Spec R)) (SDM Y)).structureMap).1)) ≅
        quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair y).1
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y),
    ∃ modelΩ : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj
          (HodgeAtoms.schemeDifferentialPair y).1.val ≅
        schemeEtaleZariskiModulePresheaf Y (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap y)
            (SDM (Spec R)) (SDM Y)).structureMap).1,
      (∀ (W : Y.Opens) (x : Y.ringCatSheaf.obj.obj (op W)),
        modelΩ.hom.app (op W) (ULift.up ((HodgeAtoms.schemeDifferentialPair y).2.d x)) =
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
            (SDM (Spec R)) (SDM Y)).structureMap).2.d
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (etaleZariskiRingedToposMorphism Y).geometric).homEquiv _ _
                (etaleZariskiRingedToposMorphism Y).structureMap).hom.app
              (op ((AsSmall.equiv : Y.Opens ≌ AsSmall.{u + 1} Y.Opens).functor.obj W))
              (ULift.up x))) ∧
      isChartPullbackRealizationIso hP fP X r f ef _
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y) _ modelΩ eΩ := by
  obtain ⟨modelΩ, hd⟩ := exists_etaleDifferentialModel y
  obtain ⟨θΩ, hθΩ⟩ := exists_chartEtaleComparison Y _ _ hΩ modelΩ
  obtain ⟨eΩ, heΩ⟩ := exists_chartPullbackRealizationIso hP fP X r f ef _
    (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y) _ modelΩ θΩ hθΩ
  exact ⟨eΩ, modelΩ, hd, heΩ⟩

end HodgeAtoms.Stack
