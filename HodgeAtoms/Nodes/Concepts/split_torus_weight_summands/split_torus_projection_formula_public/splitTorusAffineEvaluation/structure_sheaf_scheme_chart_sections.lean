module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation

/-!
# Sections of the structure sheaf over a scheme chart

Over an étale chart of a stack that is a scheme `U`, sections of the structure sheaf are the
functions on `U`: a compatible family of functions goes to its value at the identity of `U`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A global function on a presheaf is compatible with pulling back points. -/
theorem globalFunctions_val_map {F : Scheme.{u}ᵒᵖ ⥤ Type u} (a : globalFunctions F)
    {T U : Scheme.{u}} (g : T ⟶ U) (y : F.obj (op U)) :
    a.val (F.elementsMk (op T) (F.map g.op y)) =
      (Scheme.Γ.map g.op) (a.val (F.elementsMk (op U) y)) :=
  (a.property (Functor.Elements.homMk g.op rfl :
    F.elementsMk (op U) y ⟶ F.elementsMk (op T) (F.map g.op y))).symm

/-- Over an étale chart that is a scheme `U`, sections of the structure sheaf are the functions on
`U`, and every section comes from a compatible family of functions, which goes to its value at the
identity of `U`. -/
theorem exists_structureSheaf_schemeChart_equiv {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {U : Scheme.{u}}
    (e : V.V ≅ AlgSpace.ofScheme.obj U) :
    ∃ ρ : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V) ≃+* Γ(U, ⊤),
      (∀ a : globalFunctions V.V.obj,
        ρ ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op V) a) =
          a.val (V.V.obj.elementsMk (op U) (e.inv.hom.app (op U) (𝟙 U)))) ∧
      Function.Surjective ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op V)) := by
  have hiso := isIso_toSheafify_structurePresheaf X
  let ts := (toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op V)
  have hbij : Function.Bijective ts :=
    (ConcreteCategory.isIso_iff_bijective ts).mp inferInstance
  let ρ₀ : globalFunctions V.V.obj ≃+*
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V) :=
    RingEquiv.ofBijective ts.hom hbij
  let p : V.V.obj ≅ yoneda.obj U :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := (congrArg InducedCategory.Hom.hom e.hom_inv_id :)
      inv_hom_id := (congrArg InducedCategory.Hom.hom e.inv_hom_id :) }
  refine ⟨ρ₀.symm.trans (globalFunctionsEquivOfIso p), fun a => ?_, hbij.2⟩
  refine (congrArg (globalFunctionsEquivOfIso p) (ρ₀.symm_apply_apply a)).trans ?_
  rw [globalFunctionsEquivOfIso_apply, representedGlobalSectionsEvaluation_apply,
    globalFunctionsMap_apply_val]
  rfl

end HodgeAtoms.Stack
