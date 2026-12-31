module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_pure_tensor_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pure tensor power of a representative of a rational section: same dense open, and
the section family obtained by applying the pure-tensor section map of the `k`-fold sheaf
tensor power of the transport of `F` to the commutative structure sheaf to the constant
tuple of the given section values. -/
@[blueprint "tensor_power_representative"]
noncomputable def tensorPowerRepresentative
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ)
    (r : rationalSectionRepresentative X F) :
    rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X).hom).obj F) k).1) :=
  ⟨r.1,
    ⟨fun W => (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).hom).obj F) k).2 (op W.unop.1)
      (fun _ => r.2.1 (op W.unop)), by
      intro W W' g
      exact (nFoldSheafTensorPower_pureTensor_map
        (structureSheafCommRing X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).hom).obj F) k
        ((ObjectProperty.ι _).op.map g) (fun _ => r.2.1 (op W.unop))).trans
        (congrArg _ (funext fun _ => r.2.2 g))⟩⟩

/-- Pure tensor representatives respect dense-open agreement of representatives. -/
theorem tensorPowerRepresentative_germRelation
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ)
    {r r' : rationalSectionRepresentative X F}
    (h : rationalSectionGermRelation X F r r') :
    rationalSectionGermRelation X
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X).hom).obj F) k).1)
      (tensorPowerRepresentative F k r) (tensorPowerRepresentative F k r') := by
  obtain ⟨B, hBA, hagree⟩ := h
  refine ⟨B, hBA, fun V => ?_⟩
  exact congrArg _ (funext fun _ => hagree V)

end HodgeAtoms.Stack
