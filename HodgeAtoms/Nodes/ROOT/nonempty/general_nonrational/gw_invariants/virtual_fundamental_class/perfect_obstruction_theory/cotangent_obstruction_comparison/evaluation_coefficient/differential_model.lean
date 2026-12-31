module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_iso_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
/-!
# The Zariski model of the étale differentials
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

/-- The universe lifts of the module presheaves of isomorphic modules are isomorphic, by the
given isomorphism on sections. -/
theorem exists_uliftModulePresheafIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    ∃ i : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val ≅
        uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj N.val,
      ∀ (U : X.Opensᵒᵖ) (x : M.val.obj U),
        i.hom.app U (ULift.up x) = ULift.up (e.hom.val.app U x) :=
  ⟨PresheafOfModules.isoMk
    (fun U => (ModuleCat.uliftFunctor.{u + 1, u} _).mapIso
      ((PresheafOfModules.evaluation _ U).mapIso
        ((SheafOfModules.forget X.ringCatSheaf).mapIso e)))
    (fun U V f => by
      ext x
      exact congrArg ULift.up (PresheafOfModules.naturality_apply e.hom.val f x.down)),
    fun _ _ => rfl⟩

/-- The étale differentials of a scheme over an affine base have the scheme differentials as their
Zariski model, compatibly with the universal derivations. -/
theorem exists_etaleDifferentialModel {R : CommRingCat.{u}} {Y : Scheme.{u}} (y : Y ⟶ Spec R) :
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
              (ULift.up x))) := by
  have h := ordinarySchemeEtaleDegreeZeroComparisonIsoExists (Iso.refl (Spec R)) y
  rw [Iso.refl_hom, Category.comp_id] at h
  let _ : Y.Over (Spec R) := ⟨y⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨e, he⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials (R := R) Y y rfl
  obtain ⟨i, hi⟩ := exists_uliftModulePresheafIso e
  refine ⟨i ≪≫ c, fun W x => ?_⟩
  refine Eq.trans ?_ (hc W x)
  exact congrArg (fun z => c.hom.app (op W) z) ((hi _ _).trans (congrArg ULift.up (he (op W) x)))

end HodgeAtoms.Stack
