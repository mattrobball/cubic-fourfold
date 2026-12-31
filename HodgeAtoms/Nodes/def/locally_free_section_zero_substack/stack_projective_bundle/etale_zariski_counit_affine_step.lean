module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The affine step for quasi-coherent modules on the small étale site of a
scheme: between affine étale objects, bijectivity on sections over the target
implies bijectivity over the source, since quasi-coherent sections are
cartesian (base change) over affine objects. -/
@[blueprint "etale_zariski_counit_affine_step"]
theorem etaleZariskiQcAffineStep (P : Scheme.{u})
    {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) M)
    (hN : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) N)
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
    etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford P) hN hY hZ g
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

end HodgeAtoms.SchemeEtaleZariski
