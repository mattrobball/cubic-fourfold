module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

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
local notation "OpenAt" S:arg W:arg =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj W

private theorem chartMate_geometric_open {V U : Scheme.{u}} (h : V ⟶ U) (W : U.Opens)
    (F : Sheaf (etaleTopology (schemeStack V).toSchPseudofunctor) (Type (u+1)))
    (x : (sectionPairFunctor (schemeStackMap h) (SDM U) (SDM V)).obj (OpenAt U W) ⟶ F) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (OpenAt U W) (SDM U) (SDM V)).obj
        (op (OpenAt V (h ⁻¹ᵁ W))) := ((c.inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W)))) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))
    let eU : U.Opens ≌ AsSmall.{u + 1} U.Opens := AsSmall.equiv
    ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.inv.app F).hom.app
      (op (eU.functor.obj W)) x = x.hom.app (op (OpenAt V (h ⁻¹ᵁ W))) q := by
  intro c q eU
  let z : F.obj.obj (op (OpenAt V (h ⁻¹ᵁ W))) :=
    ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.inv.app F).hom.app
      (op (eU.functor.obj W)) x
  have hβ_inv : ((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.hom.app
      F).hom.app (op (eU.functor.obj W)) z = x :=
    ConcreteCategory.congr_hom (CC := fun T => T) (congrArg (fun φ => φ.hom.app (op (eU.functor.obj W)))
      (((schemeEtaleZariskiRingedSquare h).choose.toGeometricIso.beta.app
        F).inv_hom_id)) x
  have hβ_spec := (schemeEtaleZariskiRingedSquare h).choose_spec F (eU.functor.obj W) z
  have hx_eq : x.hom = (c.hom.app W) ≫ (yonedaEquiv (F := F.obj)).symm z := by
    have h1 := congrArg InducedCategory.Hom.hom (hβ_inv.symm.trans hβ_spec)
    exact h1
  have hz_eq : x.hom.app (op (OpenAt V (h ⁻¹ᵁ W))) q = z := by
    rw [hx_eq]
    have hci : ((c.hom.app W).app (op (OpenAt V (h ⁻¹ᵁ W)))) q = 𝟙 (OpenAt V (h ⁻¹ᵁ W)) :=
      ConcreteCategory.congr_hom (CC := fun T => T) (congrArg (fun η => η.app (op (OpenAt V (h ⁻¹ᵁ W))))
        (c.inv_hom_id_app W)) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))
    change ((yonedaEquiv (F := F.obj)).symm z).app (op (OpenAt V (h ⁻¹ᵁ W))) (((c.hom.app W).app (op (OpenAt V (h ⁻¹ᵁ W)))) q) = z
    rw [hci]
    exact (yonedaEquiv (F := F.obj)).apply_symm_apply z
  exact hz_eq.symm

private theorem etaleZariskiDirectImage_map_open (U : Scheme.{u})
    {M N : DifferentialStackModules (schemeStack U)} (f : M ⟶ N)
    (W : U.Opens) (y : M.val.obj (op (OpenAt U W))) :
    let eU : U.Opens ≌ AsSmall.{u + 1} U.Opens := AsSmall.equiv
    let flat := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
      sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    (((etaleZariskiRingedToposMorphism U).geometric.R.map (flat.map f)).hom.app
      (op (eU.functor.obj W))) (cast (etaleZariskiDirectImage_obj_eq_top U M W).symm y) =
    f.val.app (op (OpenAt U W)) y := by
  intro eU flat
  exact (Sheaf.moduleDirectImage_map_app (etaleZariskiRingedToposMorphism U) f
    (op (eU.functor.obj W)) (cast (etaleZariskiDirectImage_obj_eq_top U M W).symm y)).symm

set_option cleanup.letToHave false in
private theorem chartMateSection_open_eval {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (W : U.Opens) (m : MU ⟶ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MV)
    (y : MU.val.obj (op (OpenAt U W))) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (OpenAt U W) (SDM U) (SDM V)).obj
        (op (OpenAt V (h ⁻¹ᵁ W))) := ((c.inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W)))) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))
    cast (etaleZariskiDirectImage_obj_eq_top V MV (h ⁻¹ᵁ W))
      (chartMateSection h m
        W (cast (etaleZariskiDirectImage_obj_eq_top U MU W).symm y)) =
      etaleEvalPub (schemeStackMap h) (SDM U) (SDM V) m (OpenAt U W) (OpenAt V (h ⁻¹ᵁ W)) q y := by
  dsimp only
  have hz_eq := (chartMate_geometric_open h W ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
        sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj MV)
      ((((etaleZariskiRingedToposMorphism U).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
        sheafCompose (etaleTopology (schemeStack U).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map m)).hom.app
      (op ((AsSmall.equiv : U.Opens ≌ AsSmall.{u + 1} U.Opens).functor.obj W))) (cast (etaleZariskiDirectImage_obj_eq_top U MU W).symm y))).symm
  have hx_val := etaleZariskiDirectImage_map_open U m W y
  have heval :=
    (congrArg (fun k : (sectionPairFunctor (schemeStackMap h) (SDM U) (SDM V)).obj (OpenAt U W) ⟶ (SheafOfModules.toSheaf (ringCatSheaf (EtaleRing V)) ⋙
        sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj MV => k.hom.app (op (OpenAt V (h ⁻¹ᵁ W)))
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W))) (𝟙 (OpenAt V (h ⁻¹ᵁ W))))) hx_val).trans
      (etaleEvalPub_apply (schemeStackMap h) (SDM U) (SDM V) m (OpenAt U W) (OpenAt V (h ⁻¹ᵁ W))
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W))) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))) y).symm
  have hdef := (chartMateSection_def h (P := MU) (Q := MV) m W (cast (etaleZariskiDirectImage_obj_eq_top U MU W).symm y))
  have hall := hz_eq.symm.trans heval
  have hend := hdef.trans hall
  have hcast := congrArg (cast (etaleZariskiDirectImage_obj_eq_top V MV (h ⁻¹ᵁ W))) hend
  exact hcast.trans (cast_eq _ _)

set_option cleanup.letToHave false in
/-- On an arbitrary open the adjunction mate evaluates at the inverse image section pair. -/
theorem chartMateSection_openPair {V U : Scheme.{u}} (h : V ⟶ U)
    (MU : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))
    (MV : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing V)))
    (Φ : (Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).obj MU ⟶ MV)
    (W : U.Opens) (y : MU.val.obj (op (OpenAt U W))) :
    let c := Classical.choose (schemeEtaleZariskiOpenPullback h)
    let q : (sectionPairPresheaf (schemeStackMap h) (OpenAt U W) (SDM U) (SDM V)).obj
        (op (OpenAt V (h ⁻¹ᵁ W))) := ((c.inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W)))) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))
    cast (etaleZariskiDirectImage_obj_eq_top V MV (h ⁻¹ᵁ W))
      (chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ)
        W (cast (etaleZariskiDirectImage_obj_eq_top U MU W).symm y)) =
      Φ.val.app (op (OpenAt V (h ⁻¹ᵁ W)))
        (etaleSectionPullbackPub (schemeStackMap h) (SDM U) (SDM V) MU (OpenAt U W)
          (OpenAt V (h ⁻¹ᵁ W)) q y) := by
  dsimp only
  have ht := chartMateSection_open_eval h MU MV W ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM V))).homEquiv MU MV Φ) y
  have hnat := etaleEvalPub_mate_section (schemeStackMap h) (SDM U) (SDM V) MU MV Φ
    (OpenAt U W) (OpenAt V (h ⁻¹ᵁ W))
        (((Classical.choose (schemeEtaleZariskiOpenPullback h)).inv.app W).app (op (OpenAt V (h ⁻¹ᵁ W))) (𝟙 (OpenAt V (h ⁻¹ᵁ W)))) y
  exact ht.trans hnat

end HodgeAtoms.Stack.CotangentLocal
