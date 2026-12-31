module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤
attribute [local irreducible] inducedEtaleRingedToposMorphism
set_option cleanup.letToHave false
private theorem chartMate_underlying_id (T : Scheme.{u}) (N : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing T))) :
      (eqToIso (moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism T))).hom.app N =
        𝟙 _ := by ext a z; rfl

theorem chartConormalMate_top {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (Φ : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV)
    (x : (schemeEtaleZariskiModulePresheaf U MU).obj (op ⊤))
    (y : (schemeEtaleZariskiModulePresheaf V MV).obj (op ⊤))
    (v : (sectionPairPresheaf (schemeStackMap h) (TopChart U) (SDM U) (SDM V)).obj
        (op (TopChart V)))
    (he : chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        ⊤ x = y) :
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let vD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism V))
    Φ.val.app (op (TopChart V))
      (etaleSectionPullbackPub (schemeStackMap h) (SDM U) (SDM V) MU (TopChart U)
        (TopChart V) v ((uD.hom.app MU).hom.app (op (AsSmall.equiv.functor.obj ⊤)) x)) =
      (vD.hom.app MV).hom.app (op (AsSmall.equiv.functor.obj ⊤)) y := by
  intro uD vD
  let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
  have hv : v = ((c.inv.app ⊤).app (op (TopChart V))) (𝟙 (TopChart V)) := by
    have e : (c.hom.app ⊤).app (op (TopChart V)) v = 𝟙 (TopChart V) :=
      isSubterminal_chartOpen V ⊤ _ _
    exact (((c.app ⊤).app (op (TopChart V))).hom_inv_id_apply v).symm.trans
      (congrArg ((c.inv.app ⊤).app (op (TopChart V))) e)
  dsimp only [uD, vD]
  rw [chartMate_underlying_id U MU, chartMate_underlying_id V MV, hv]
  have ht := chartMateSection_top_eq_eval h MU MV Φ x
  dsimp only at ht
  rw [cast_eq, cast_eq, he] at ht
  exact ht.symm

end HodgeAtoms.Stack
