module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_lft.exists_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `coarse_map_proper`: a coarse map is locally of finite type
(condition (2) of `IsProperMorphismDMStacks`). -/
@[blueprint "coarse_map_finite_type"]
theorem coarseMap_finiteType {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofAlgSpace M).X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} π.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans
        (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t)))) := by
  intro T t A
  have hTalg : IsAlgebraicStack (schemeStack T) := by
    let idT : yoneda.obj T ⟶ yoneda.obj T := 𝟙 (yoneda.obj T)
    have hdm := (algebraic_space_agreement_dm
      (Over.mk (𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)))
      ⟨⟨T, idT, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso idT⟩, by
        change LocallyOfFiniteType (yoneda.preimage (idT ≫ 𝟙 (yoneda.obj T)))
        rw [Category.comp_id]
        change LocallyOfFiniteType (yoneda.preimage (𝟙 (yoneda.obj T)))
        rw [← yoneda.map_id, yoneda.preimage_map]
        infer_instance⟩).1
    exact hdm.isAlgebraicStack
  have hXT : IsAlgebraicStack (twoFibreProductStack π.left t) :=
    twoFibreProduct_isAlgebraicStack π.left t hZ.2.2.1 hM.2.2.1 hTalg
  let 𝒳T : StackOver T := ⟨twoFibreProductStack π.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t⟩
  obtain ⟨A₁, hA₁⟩ := properDMStack_hom_isProper_lft_existsAtlas hZ hM π T t
  have key : ∀ A' : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} π.left t),
      𝒳T.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t))) := by
    intro A'
    let φ : yoneda.obj A'.U ⟶ yoneda.obj T :=
      homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left t))
    have h : (yoneda.map (yoneda.preimage φ)).app (op A'.U) (𝟙 A'.U) =
        φ.app (op A'.U) (𝟙 A'.U) :=
      congrArg (fun ψ : yoneda.obj A'.U ⟶ yoneda.obj T => ψ.app (op A'.U) (𝟙 A'.U))
        (yoneda.map_preimage φ)
    change φ.app (op A'.U) (𝟙 A'.U) = yoneda.preimage φ
    rw [← h]
    exact Category.id_comp (yoneda.preimage φ)
  rw [← key A]
  exact finite_type_atlas_lft_transfer 𝒳T hXT A₁ A (by rwa [key A₁])

end HodgeAtoms.Stack
