module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency true in
/-- An étale realization defined by transposing the given section map twice
recovers it on the Zariski site. -/
theorem chartNormalized_adjoint (U : Scheme.{0}) (N : U.Modules)
    (B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U B) :
  let ε := etaleZariskiRingedToposMorphism U
  let A := ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} U).1
  let Y := (nativeZariskiPresheafLift U).obj N
  let Z := (Sheaf.moduleDirectImage ε).obj B
  ∀ (x : Y ⟶ (SheafOfModules.forget A ⋙ PresheafOfModules.restrictScalars (𝟙 A.obj)).obj Z),
    ∀ θ : (normalChartEtaleModule U).obj N ⟶ B, chartEtaleAdjointMap U N B θ = x →
    chartEtaleSectionModel U N B x r → isChartEtaleModuleComparison U N B r θ := by
  intro ε A Y Z x θ h hx
  subst x
  exact hx

set_option backward.isDefEq.respectTransparency false in
/-- The realization isomorphism can be chosen with the prescribed component
on sections, by transposing the same presheaf isomorphism twice. -/
theorem chartNormalized_naturalIso (U : Scheme.{0})
    (E : QuasicoherentSheaf U ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (r : ∀ N : QuasicoherentSheaf U, uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf U (E.obj N))
    (hn : IsNaturalZariskiModel U E r)
    (hq : ∀ N, (E.obj N).IsQuasicoherent) :
    ∃ i : (SheafOfModules.isQuasicoherent U.ringCatSheaf).ι ⋙ normalChartEtaleModule U ≅ E,
      ∀ N : QuasicoherentSheaf U, isChartEtaleModuleComparison U N.obj (E.obj N) (r N)
        (i.hom.app N) := by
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
  refine ⟨Functor.isoWhiskerRight i pull ≪≫ asIso c, ?_⟩
  intro N
  refine chartNormalized_adjoint U N.obj (E.obj N) (r N) (α.hom.app N) _ ?_ (fun _ _ => rfl)
  let φ := adj.homEquiv ((nativeZariskiModuleLift U).obj N.obj) (E.obj N)
  let ψ := (PresheafOfModules.sheafificationAdjunction.{1} (𝟙 A.obj)).homEquiv
    ((nativeZariskiPresheafLift U).obj N.obj) (dir.obj (E.obj N))
  let x := α.hom.app N
  have h := (congrArg ψ (φ.apply_symm_apply (ψ.symm x))).trans (ψ.apply_symm_apply x)
  refine (chartEtaleAdjointMap_def U N.obj (E.obj N) _).trans ?_
  exact h

end HodgeAtoms.Stack.CotangentLocal
