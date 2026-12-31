module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A tensor power of a tensor product is isomorphic to the tensor product of the powers. -/
@[blueprint "nfold_tensor_product_iso"]
theorem nonempty_nFoldSheafTensorPower_tensorProduct_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (A B : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (n : ℕ) :
    Nonempty ((TauCeti.SheafOfModules.nFoldSheafTensorPower R
        (TauCeti.SheafOfModules.tensorProduct R A B) n).1 ≅
      TauCeti.SheafOfModules.tensorProduct R
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R A n).1
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R B n).1) := by
  obtain ⟨eA⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow R A n
  obtain ⟨eB⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow R B n
  obtain ⟨eAB⟩ := HodgeAtoms.nonempty_nFoldSheafTensorPower_iso_tensorPow R
    (TauCeti.SheafOfModules.tensorProduct R A B) n
  let e : A ⊗ B ≅ TauCeti.SheafOfModules.tensorProduct R A B :=
    SheafOfModules.tensorUnderlyingIso A B ≪≫
      (TauCeti.SheafOfModules.tensorProductIso R A B).symm
  let e' : (TauCeti.SheafOfModules.nFoldSheafTensorPower R A n).1 ⊗
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R B n).1 ≅
      TauCeti.SheafOfModules.tensorProduct R
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R A n).1
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R B n).1 :=
    SheafOfModules.tensorUnderlyingIso _ _ ≪≫
      (TauCeti.SheafOfModules.tensorProductIso R _ _).symm
  exact ⟨eAB ≪≫ TauCeti.tensorPowMapIso e.symm n ≪≫
    TauCeti.tensorPowTensorIso A B n ≪≫ (eA.symm ⊗ᵢ eB.symm) ≪≫ e'⟩

/-- Pullback of a tensor product agrees with the tensor product of the pullbacks. -/
theorem restrictLineBundleToSubstack_tensor_iso
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (L M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing X.toSchPseudofunctor
    let A := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L
    let B := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj M
    let LM := (SheafOfModules.restrictScalars (structureSheafComparison Y).inv).obj
      (TauCeti.SheafOfModules.tensorProduct R A B)
    Nonempty (restrictLineBundleToSubstack φ hY hX LM ≅
      TauCeti.SheafOfModules.tensorProduct S
        (restrictLineBundleToSubstack φ hY hX L)
        (restrictLineBundleToSubstack φ hY hX M)) := by
  let R := structureSheafCommRing Y.toSchPseudofunctor
  let S := structureSheafCommRing X.toSchPseudofunctor
  let A := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L
  let B := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj M
  let P := TauCeti.SheafOfModules.tensorProduct R A B
  let F := CategoryTheory.Sheaf.modulePullback R S (inducedEtaleRingedToposMorphism φ hY hX)
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S _
  obtain ⟨cancel, _⟩ := sheafOfModules_restrictScalars_cancel_iso (structureSheafComparison Y) P
  let eR : P ≅ A ⊗ B := TauCeti.SheafOfModules.tensorProductIso R A B ≪≫
    (SheafOfModules.tensorUnderlyingIso A B).symm
  let eS : F.obj A ⊗ F.obj B ≅ TauCeti.SheafOfModules.tensorProduct S (F.obj A) (F.obj B) :=
    SheafOfModules.tensorUnderlyingIso (F.obj A) (F.obj B) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso S (F.obj A) (F.obj B)).symm
  have hres (N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
      restrictLineBundleToSubstack φ hY hX N =
        F.obj ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj N) := by
    rw [restrictLineBundleToSubstack.eq_def, HodgeAtoms.dmModulePullback_def]
  refine ⟨?_⟩
  simp only [hres]
  exact F.mapIso cancel ≪≫ F.mapIso eR ≪≫ (Functor.Monoidal.μIso F A B).symm ≪≫ eS

end HodgeAtoms.Stack
