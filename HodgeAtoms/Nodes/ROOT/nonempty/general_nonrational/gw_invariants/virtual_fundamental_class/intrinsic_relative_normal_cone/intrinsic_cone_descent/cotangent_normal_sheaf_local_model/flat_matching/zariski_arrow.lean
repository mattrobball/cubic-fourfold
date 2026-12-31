module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
structure IsNaturalZariskiModel (U : Scheme.{0})
    (E : QuasicoherentSheaf U ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (r : ∀ N : QuasicoherentSheaf U, uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf U (E.obj N)) : Prop where
  commutes : ∀ {N M : QuasicoherentSheaf U} (φ : N ⟶ M) (W : U.Opens) (s : N.obj.val.obj (op W)),
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map (E.map φ)).val.app
        (op (AsSmall.equiv.functor.obj W)) ((r N).hom.app (op W) (ULift.up s)) =
        (r M).hom.app (op W) (ULift.up (φ.hom.val.app (op W) s))

set_option backward.isDefEq.respectTransparency false in
theorem exists_etaleArrow_iso_of_zariski (U : Scheme.{0})
    (E : QuasicoherentSheaf U ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (r : ∀ N : QuasicoherentSheaf U, uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf U (E.obj N))
    (hn : IsNaturalZariskiModel U E r)
    (hq : ∀ N, (E.obj N).IsQuasicoherent) :
    Nonempty ((SheafOfModules.isQuasicoherent U.ringCatSheaf).ι ⋙ normalChartEtaleModule U ≅ E) := by
  let m : QuasicoherentSheaf U ⥤ U.Modules := (SheafOfModules.isQuasicoherent U.ringCatSheaf).ι
  let dir := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)
  let A := ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} U).1
  let op' (W : (AsSmall.{1} U.Opens)ᵒᵖ) : U.Opensᵒᵖ := op (AsSmall.equiv.inverse.obj W.unop)
  let L (N : QuasicoherentSheaf U) (W : (AsSmall.{1} U.Opens)ᵒᵖ) :
      ((nativeZariskiPresheafLift U).obj N.obj).obj W ≃ₗ[A.obj.obj W]
        ((PresheafOfModules.restrictScalars (𝟙 A.obj)).obj (dir.obj (E.obj N)).val).obj W :=
    { toFun := fun x => (r N).hom.app (op' W) x
      invFun := fun y => (r N).inv.app (op' W) y
      left_inv := fun x => by
        have h := congrArg (fun f => f.app (op' W)) (r N).hom_inv_id
        exact ConcreteCategory.congr_hom h x
      right_inv := fun x => by
        have h := congrArg (fun f => f.app (op' W)) (r N).inv_hom_id
        exact ConcreteCategory.congr_hom h x
      map_add' := fun x y => ((r N).hom.app (op' W)).hom.map_add x y
      map_smul' := fun a x => ((r N).hom.app (op' W)).hom.map_smul a.down x }
  let α : m ⋙ nativeZariskiPresheafLift U ≅
      (E ⋙ dir) ⋙ SheafOfModules.forget A ⋙ PresheafOfModules.restrictScalars (𝟙 A.obj) :=
    NatIso.ofComponents (fun N => PresheafOfModules.isoMk (fun W => (L N W).toModuleIso) (by
      intro W V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact PresheafOfModules.naturality_apply (r N).hom (AsSmall.equiv.inverse.map i.unop).op x)) (by
      intro N M φ
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hn.commutes φ (op' W).unop (show ULift.{1} (N.obj.val.obj (op' W)) from x).down).symm)
  let β := Functor.isoWhiskerLeft (E ⋙ dir)
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)).counit)
  let i : m ⋙ nativeZariskiModuleLift U ≅ E ⋙ dir :=
    Functor.isoWhiskerRight α (PresheafOfModules.sheafification (𝟙 A.obj)) ≪≫ β
  let pull := Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism U)
  let adj : pull ⊣ dir := Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism U)
  let c : (E ⋙ dir) ⋙ pull ⟶ E := Functor.whiskerLeft E adj.counit
  have : IsIso c := (NatTrans.isIso_iff_isIso_app c).mpr fun N =>
    etaleZariskiQcCounitIsIso U (E.obj N) (hq N)
  exact ⟨Functor.isoWhiskerRight i pull ≪≫ asIso c⟩

set_option backward.isDefEq.respectTransparency false in
theorem etaleArrow_of_iso (U : Scheme.{0}) {C D : Type*} [Category* C] [Category* D]
    (T : QuasicoherentSheaf U ⥤ C) (A : C ⥤ D)
    (B : D ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    {N M : QuasicoherentSheaf U} (δ : N ⟶ M)
    (i : (SheafOfModules.isQuasicoherent U.ringCatSheaf).ι ⋙ normalChartEtaleModule U ≅
      T ⋙ A ⋙ B) :
    ∃ (x : (normalChartEtaleModule U).obj N.obj ≅ B.obj (A.obj (T.obj N)))
      (y : (normalChartEtaleModule U).obj M.obj ≅ B.obj (A.obj (T.obj M))),
      (normalChartEtaleModule U).map δ.hom ≫ y.hom = x.hom ≫ B.map (A.map (T.map δ)) :=
  ⟨i.app N, i.app M, i.hom.naturality δ⟩

end HodgeAtoms.Stack.CotangentLocal
