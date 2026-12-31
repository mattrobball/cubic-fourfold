module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_iso_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Lift a sectionwise identification to the Zariski site, preserving its evaluation. -/
theorem bigJFixed_zariski_iso (X : Scheme.{0}) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (b : uliftModulePresheaf.{1} X.ringCatSheaf.obj M.val ≅ schemeEtaleZariskiModulePresheaf X N) :
    let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
    let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
    let A := (nativeZariskiPresheafLift X).obj M
    let B := (Sheaf.moduleDirectImage (ε X)).obj N
    ∃ t : (nativeZariskiModuleLift X).obj M ≅ B,
      ∀ (U : X.Opens) (s : M.val.obj (op U)),
        let V := op (AsSmall.equiv.functor.obj U)
        (J.homEquiv A B t.hom).app V (ULift.up s) = b.hom.app (op U) (ULift.up s) := by
  intro R J A B
  let e : X.Opens ≌ AsSmall.{1} X.Opens := AsSmall.equiv
  let L (V : (AsSmall.{1} X.Opens)ᵒᵖ) : A.obj V ≃ₗ[R.obj.obj V] ((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj B.val).obj V :=
    { toFun := fun s => b.hom.app (e.inverse.op.obj V) s
      invFun := fun s => b.inv.app (e.inverse.op.obj V) s
      left_inv := fun s => by
        have h := congrArg (fun f => f.app (e.inverse.op.obj V)) b.hom_inv_id
        exact DFunLike.congr_fun (congrArg (fun f => f.hom) h) s
      right_inv := fun s => by
        have h := congrArg (fun f => f.app (e.inverse.op.obj V)) b.inv_hom_id
        exact DFunLike.congr_fun (congrArg (fun f => f.hom) h) s
      map_add' := fun a b' => (b.hom.app (e.inverse.op.obj V)).hom.map_add a b'
      map_smul' := fun r a => (b.hom.app (e.inverse.op.obj V)).hom.map_smul r.down a }
  let α : A ≅ (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj B.val :=
    PresheafOfModules.isoMk (fun V => (L V).toModuleIso) (by
      intro U V i
      ext s
      exact PresheafOfModules.naturality_apply b.hom (e.inverse.op.map i) s)
  have hj : IsIso (J.counit.app B) := by
    dsimp only [J]
    infer_instance
  have ht : IsIso ((J.homEquiv A B).symm α.hom) := by
    rw [Adjunction.homEquiv_symm_apply]
    infer_instance
  refine ⟨asIso ((J.homEquiv A B).symm α.hom), ?_⟩
  intro U s V
  erw [asIso_hom, Equiv.apply_symm_apply]
  rfl

/-- The comparison on the Zariski site gives an isomorphism of etale modules
provided the target is quasi-coherent. -/
theorem bigJFixed_etale_cotangent_iso (X : Scheme.{0}) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N)
    (t : (nativeZariskiModuleLift X).obj M ≅ (Sheaf.moduleDirectImage (ε X)).obj N) :
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ (ε X)
    ∃ E : (normalChartEtaleModule X).obj M ≅ N,
      adj.homEquiv _ _ E.hom = t.hom := by
  intro adj
  have : IsIso (adj.counit.app N) := etaleZariskiQcCounitIsIso X N hq
  have : IsIso ((adj.homEquiv _ N).symm t.hom) := by
    rw [Adjunction.homEquiv_symm_apply]
    infer_instance
  exact ⟨asIso ((adj.homEquiv _ N).symm t.hom), (adj.homEquiv _ N).apply_symm_apply t.hom⟩

end HodgeAtoms
