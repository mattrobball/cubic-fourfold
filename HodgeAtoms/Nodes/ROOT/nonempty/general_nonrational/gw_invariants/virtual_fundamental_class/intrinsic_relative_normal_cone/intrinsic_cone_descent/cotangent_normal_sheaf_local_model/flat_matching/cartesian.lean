module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.LinearAlgebra.TensorProduct.Tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_affine_step
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_affine_chart_point_factors_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_direct_image_preserves_qc
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_bijective_on_opens
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_counit_iso_of_bijective_on_opens
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_pullback_isQuasicoherent
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.SchemeEtaleZariski Opposite
namespace HodgeAtoms.Stack.CotangentLocal


universe u

structure IsChartAffineCartesian (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))) : Prop where
  baseChange : ∀ {Y Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      (g : Z ⟶ Y), IsAffineEtaleObject Y → IsAffineEtaleObject Z →
    let O := (structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj
    letI : Algebra (O.obj (op Y)) (O.obj (op Z)) := (O.map g.op).hom.toAlgebra
    letI : Module (O.obj (op Y)) (E.val.obj (op Z)) := Module.compHom _ (O.map g.op).hom
    ∀ [IsScalarTower (O.obj (op Y)) (O.obj (op Z)) (E.val.obj (op Z))],
      IsBaseChange (O.obj (op Z))
        (show E.val.obj (op Y) →ₗ[O.obj (op Y)] E.val.obj (op Z) from
          (E.val.map g.op).hom)

theorem chartEtaleBaseChangeStep (P : Scheme.{u})
    {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) M)
    (hN : IsChartAffineCartesian P N)
    (ψ : M ⟶ N)
    {Y Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
    (g : Z ⟶ Y) (hZ : IsAffineEtaleObject Z) (hY : IsAffineEtaleObject Y)
    (hbij : Function.Bijective (ψ.val.app (Opposite.op Y))) :
    Function.Bijective (ψ.val.app (Opposite.op Z)) := by
  let O := (structureSheafCommRing (schemeStack P).toSchPseudofunctor).obj
  letI : Algebra (O.obj (Opposite.op Y)) (O.obj (Opposite.op Z)) :=
    (O.map g.op).hom.toAlgebra
  letI : Module (O.obj (Opposite.op Y)) (M.val.obj (Opposite.op Z)) :=
    Module.compHom _ (O.map g.op).hom
  letI : Module (O.obj (Opposite.op Y)) (N.val.obj (Opposite.op Z)) :=
    Module.compHom _ (O.map g.op).hom
  haveI : IsScalarTower (O.obj (Opposite.op Y)) (O.obj (Opposite.op Z))
      (M.val.obj (Opposite.op Z)) := ⟨fun x y z => mul_smul _ _ _⟩
  haveI : IsScalarTower (O.obj (Opposite.op Y)) (O.obj (Opposite.op Z))
      (N.val.obj (Opposite.op Z)) := ⟨fun x y z => mul_smul _ _ _⟩
  have hMbc : IsBaseChange (O.obj (Opposite.op Z))
      (show M.val.obj (Opposite.op Y) →ₗ[O.obj (Opposite.op Y)]
        M.val.obj (Opposite.op Z) from (M.val.map g.op).hom) :=
    etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford P) hM hY hZ g
  have hNbc : IsBaseChange (O.obj (Opposite.op Z))
      (show N.val.obj (Opposite.op Y) →ₗ[O.obj (Opposite.op Y)]
        N.val.obj (Opposite.op Z) from (N.val.map g.op).hom) :=
    hN.baseChange g hY hZ
  have hnat : ∀ a : M.val.obj (Opposite.op Y),
      (ψ.val.app (Opposite.op Z)).hom ((M.val.map g.op).hom a) =
        (N.val.map g.op).hom ((ψ.val.app (Opposite.op Y)).hom a) := by
    intro a
    have h := ConcreteCategory.congr_hom (ψ.val.naturality g.op) a
    exact h
  let eY : M.val.obj (Opposite.op Y) ≃ₗ[O.obj (Opposite.op Y)]
      N.val.obj (Opposite.op Y) :=
    LinearEquiv.ofBijective (ψ.val.app (Opposite.op Y)).hom hbij
  let E : M.val.obj (Opposite.op Z) ≃ₗ[O.obj (Opposite.op Z)]
      N.val.obj (Opposite.op Z) :=
    hMbc.equiv.symm.trans
      ((eY.baseChange _ _ _ _).trans hNbc.equiv)
  have hEeq : ∀ m : M.val.obj (Opposite.op Z),
      E m = (ψ.val.app (Opposite.op Z)).hom m := by
    intro m
    obtain ⟨w, rfl⟩ := hMbc.equiv.surjective m
    induction w using TensorProduct.inductionOn with
    | tmul s a =>
        have h1 : eY a = (ψ.val.app (Opposite.op Y)).hom a := rfl
        simp only [E, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          LinearEquiv.baseChange_tmul, h1]
        rw [hNbc.equiv_tmul, hMbc.equiv_tmul, map_smul]
        show s • (N.val.map g.op).hom ((ψ.val.app (Opposite.op Y)).hom a) =
          s • (ψ.val.app (Opposite.op Z)).hom ((M.val.map g.op).hom a)
        congr 1
        exact (hnat a).symm
    | add x y hx hy => simp [map_add, hx, hy]
  constructor
  · intro a b h
    apply E.injective
    rw [hEeq a, hEeq b]
    exact h
  · intro b
    obtain ⟨a, ha⟩ := E.surjective b
    refine ⟨a, ?_⟩
    show (ψ.val.app (Opposite.op Z)).hom a = b
    rw [← hEeq a, ha]

theorem chartEtaleCounit_of_baseChange (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : IsChartAffineCartesian P E)
    (hsrc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      ((Sheaf.modulePullback _ _ (etaleZariskiRingedToposMorphism P)).obj
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)))
    (hbij : ∀ W : P.Opens, Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E).val.app
        (Opposite.op
          ((zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.v)
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W)))) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).counit.app E) := by
  refine Stacks.SheafOfModules.isIso_of_bijective_val_app_on _
    (fun Z => IsAffineEtaleObject Z ∧ ∃ W : P.Opens, IsAffineOpen W ∧
      Nonempty (Z ⟶ (zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.v)
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W)) ?_ ?_
  · intro V
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact etaleSiteHom_isEtale (schemeStack P) (schemeStack_isDeligneMumford P) f
    · intro x
      obtain ⟨Z, f, W, hZaff, hWaff, ⟨g⟩, y, hy⟩ :=
        etaleZariskiPointChartFactorsAffineOpen P V x
      exact ⟨Z, f, ⟨Z, 𝟙 Z, f, ⟨hZaff, W, hWaff, ⟨g⟩⟩, by simp⟩, y, hy⟩
  · intro Z hZ
    obtain ⟨hZaff, W, hWaff, ⟨g⟩⟩ := hZ
    refine chartEtaleBaseChangeStep P hsrc hE _ g hZaff ?_ (hbij W)
    exact ⟨(P.restrictFunctor ⋙ Over.forget P).obj W, hWaff, ⟨Iso.refl _⟩⟩

theorem chartEtaleQc_of_baseChange (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : IsChartAffineCartesian P E)
    (hRqc : ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).IsQuasicoherent) :
    E.IsQuasicoherent := by
  have hunit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).unit.app
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) :=
    etaleZariskiQcUnitIsIso P _ hRqc
  have hcomp : IsIso (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).unit.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) ≫
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
        ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E)) := by
    rw [(Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).right_triangle_components]
    infer_instance
  haveI := hunit
  haveI := hcomp
  have hRmap : IsIso ((Sheaf.moduleDirectImage
      (etaleZariskiRingedToposMorphism P)).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).counit.app E)) :=
    IsIso.of_isIso_comp_left
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).unit.app
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E)) _
  have hbij := etaleZariskiCounitBijectiveOnOpens P E hRmap
  have hsrc := etaleZariskiPullbackIsQuasicoherent P _ hRqc
  haveI := chartEtaleCounit_of_baseChange P E hE hsrc hbij
  obtain ⟨⟨q⟩⟩ := hsrc
  exact (q.ofIsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).counit.app E)).isQuasicoherent

end HodgeAtoms.Stack.CotangentLocal
