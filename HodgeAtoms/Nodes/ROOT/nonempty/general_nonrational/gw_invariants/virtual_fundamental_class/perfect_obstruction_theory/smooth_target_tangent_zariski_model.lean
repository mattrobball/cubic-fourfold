module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- For a smooth scheme `X` over `Spec R`, the tangent sheaf `Hom(Ω, 𝒪)` on the small étale site of
`X` is the étale realization of the Zariski tangent sheaf `Hom(Ω_{X/R}, 𝒪_X)`. -/
@[blueprint "smooth_target_tangent_zariski_model"]
theorem smoothTargetTangentZariskiModel
    {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (.of R)) [Smooth s]
    (hX : IsDeligneMumford (schemeStack X))
    (hB : IsDeligneMumford (schemeStack (Spec (.of R)))) :
    letI : X.Over (Spec (.of R)) := ⟨s⟩
    Nonempty ((normalChartEtaleModule X).obj
        ((ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules)) ≅
      (ihom (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1).obj
        (𝟙_ (DifferentialStackModules (schemeStack X)))) := by
  let : X.Over (Spec (.of R)) := ⟨s⟩
  have : Smooth (X ↘ Spec (.of R)) := ‹Smooth s›
  -- the étale differentials are finite locally free
  have hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[schemeStack X]))
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1 := by
    obtain ⟨qGen, hqLF, hqFin⟩ := smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
      s hX hB
    have : qGen.IsLocallyFreeData := hqLF
    have : qGen.IsFiniteType := { isFiniteType := fun i => { finite := hqFin i } }
    exact ⟨qGen.isLocallyFree, qGen.isFinitePresentation⟩
  -- the lift of the Zariski differentials is the direct image of the étale differentials
  have hlift : Nonempty ((nativeZariskiModuleLift X).obj (X.relativeDifferentials R) ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1) := by
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX
    let B := (sheafDifferentialPair φ.structureMap).1
    let L := dmEtaleCotangentComplex (schemeStackMap s) hX hB
    let F := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism X)
    obtain ⟨b, -, -⟩ := ordinarySchemeDegreeZeroModel (R := .of R) (Iso.refl _) s
    have hγ := (cotangentDegreeZeroAugmentation_existsUnique
      φ.structureMap).choose_spec.2.1
    let aug := DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
    have : IsIso ((DerivedCategory.homologyFunctor _ (0 : ℤ)).map aug) := hγ
    let γ : (DerivedCategory.homologyFunctor _ (0 : ℤ)).obj L ≅ B :=
      asIso ((DerivedCategory.homologyFunctor _ (0 : ℤ)).map aug) ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso
          (SheafOfModules.{1} (ringCatSheaf (Ret[schemeStack X]))) 0).app B
    let γF := F.mapIso γ
    let k : ∀ U : X.Opens,
        Γ(X.relativeDifferentials R, U) ≃+ B.val.obj (op ((opensEtaleObjects X).obj U)) :=
      fun U =>
        { toFun := fun x => γF.hom.val.app (op (AsSmall.equiv.functor.obj U))
            (b.hom.app (op U) (ULift.up x))
          invFun := fun y => (b.inv.app (op U)
            (γF.inv.val.app (op (AsSmall.equiv.functor.obj U)) y)).down
          left_inv := fun x => by
            have h1 : ∀ y, γF.inv.val.app (op (AsSmall.equiv.functor.obj U))
                (γF.hom.val.app (op (AsSmall.equiv.functor.obj U)) y) = y := fun y =>
              congrArg (fun f => f.val.app (op (AsSmall.equiv.functor.obj U)) y) γF.hom_inv_id
            have h2 : ∀ z, b.inv.app (op U) (b.hom.app (op U) z) = z := fun z =>
              congrArg (fun f => f.app (op U) z) b.hom_inv_id
            exact (congrArg (fun y => (b.inv.app (op U) y).down) (h1 _)).trans
              (congrArg ULift.down (h2 (ULift.up x)))
          right_inv := fun y => by
            have h1 : ∀ y, γF.hom.val.app (op (AsSmall.equiv.functor.obj U))
                (γF.inv.val.app (op (AsSmall.equiv.functor.obj U)) y) = y := fun y =>
              congrArg (fun f => f.val.app (op (AsSmall.equiv.functor.obj U)) y) γF.inv_hom_id
            have h2 : ∀ z, b.hom.app (op U) (b.inv.app (op U) z) = z := fun z =>
              congrArg (fun f => f.app (op U) z) b.inv_hom_id
            exact (congrArg (fun z => γF.hom.val.app (op (AsSmall.equiv.functor.obj U)) z)
              (h2 _)).trans (h1 y)
          map_add' := fun x y =>
            (congrArg (fun z => γF.hom.val.app (op (AsSmall.equiv.functor.obj U)) z)
              (map_add (b.hom.app (op U)).hom (ULift.up x) (ULift.up y))).trans
              (((γF.hom.val.app (op (AsSmall.equiv.functor.obj U))).hom.map_add _ _).trans
                (etaleZariskiDirectImage_add X B (op (AsSmall.equiv.functor.obj U)) _ _)) }
    have h := nonempty_nativeZariskiModuleLift_iso_directImage (W := X)
      (D := Discrete PUnit.{1})
      ((Functor.const _).obj (X.relativeDifferentials R))
      ((Functor.const _).obj B) (fun _ U => k U)
      (fun _ _ _ => rfl)
      (fun _ U V i x => by
        refine (etaleZariskiDirectImage_map X B (AsSmall.equiv.functor.map i).op _).symm.trans ?_
        refine (PresheafOfModules.naturality_apply γF.hom.val
          (AsSmall.equiv.functor.map i).op _).symm.trans ?_
        exact congrArg (fun z => γF.hom.val.app (op (AsSmall.equiv.functor.obj U)) z)
          (PresheafOfModules.naturality_apply b.hom i.op (ULift.up x)).symm)
      (fun _ U r x => by
        have h1 : b.hom.app (op U) (ULift.up (r • x)) = r • b.hom.app (op U) (ULift.up x) :=
          (b.hom.app (op U)).hom.map_smul r (ULift.up x)
        refine (congrArg (fun z => γF.hom.val.app (op (AsSmall.equiv.functor.obj U)) z) h1).trans ?_
        refine (map_smul (γF.hom.val.app (op (AsSmall.equiv.functor.obj U))).hom
          (ULift.up r) _).trans ?_
        exact etaleZariskiDirectImage_smul X B (op (AsSmall.equiv.functor.obj U)) (ULift.up r) _)
    obtain ⟨e⟩ := h
    exact ⟨e.app ⟨PUnit.unit⟩⟩
  -- hence the étale realization of the Zariski differentials is the étale differentials
  have hreal : Nonempty ((normalChartEtaleModule X).obj (X.relativeDifferentials R) ≅
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1) := by
    obtain ⟨e⟩ := hlift
    have hqc : SheafOfModules.isQuasicoherent (ringCatSheaf (Ret[schemeStack X]))
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1 := by
      have := hΩ.2
      change SheafOfModules.IsQuasicoherent (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap s) hB hX).structureMap).1
      infer_instance
    have := etaleZariskiQcCounitIsIso X _ hqc
    exact ⟨(Sheaf.modulePullback _ _ (etaleZariskiRingedToposMorphism X)).mapIso e ≪≫
      asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism X)).counit.app _)⟩
  -- the realization is strong monoidal, so it preserves duals
  obtain ⟨e⟩ := hreal
  obtain ⟨m, -, -⟩ := nativeZariskiModuleLift_monoidal_exists X
  let := m
  let := Sheaf.modulePullbackMonoidal _ _ (etaleZariskiRingedToposMorphism X)
  let : ExactPairing (X.relativeDifferentials R)
      ((ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules)) :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exactPairingObjDual
      ⟨X.relativeDifferentials R, isFiniteLocallyFree_relativeDifferentials R X⟩
  let := (normalChartEtaleModule X).mapExactPairing (X.relativeDifferentials R)
    ((ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules))
  exact ⟨Stacks.CategoryTheory.rightDualIsoIhomUnit
      ((normalChartEtaleModule X).obj (X.relativeDifferentials R))
      ((normalChartEtaleModule X).obj
        ((ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules))) ≪≫
    (MonoidalClosed.internalHom.mapIso e.symm.op).app _⟩

end HodgeAtoms.Stack
