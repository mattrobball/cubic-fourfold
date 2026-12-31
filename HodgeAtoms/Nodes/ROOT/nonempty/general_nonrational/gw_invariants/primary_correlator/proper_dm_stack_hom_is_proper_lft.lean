module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_lft.exists_atlas
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism over `B` between separated finite-type DM stacks is locally of finite type at the
smooth atlases of its base changes. -/
theorem separatedDMStack_hom_locallyOfFiniteType {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) :
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)),
        LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))))) := by
  intro T t A
  -- `h_T` is an algebraic stack.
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
  -- `X ×_Y h_T` is an algebraic stack; view it as a stack over `T` via the second projection.
  have hXT : IsAlgebraicStack (twoFibreProductStack p.left t) :=
    twoFibreProduct_isAlgebraicStack p.left t hX.2.2.1 hY.2.2.1 hTalg
  let 𝒳T : StackOver T := ⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t⟩
  -- One smooth atlas has a locally finite type map to `T`; transfer to `A`.
  obtain ⟨A₁, hA₁⟩ := properDMStack_hom_isProper_lft_existsAtlas hX hY p T t
  have key : ∀ A' : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t),
      𝒳T.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))) := by
    intro A'
    let φ : yoneda.obj A'.U ⟶ yoneda.obj T := homOfStrongTrans (X := yoneda.obj A'.U)
      (Y := yoneda.obj T) (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    have h : (yoneda.map (yoneda.preimage φ)).app (op A'.U) (𝟙 A'.U) =
        φ.app (op A'.U) (𝟙 A'.U) :=
      congrArg (fun ψ : yoneda.obj A'.U ⟶ yoneda.obj T => ψ.app (op A'.U) (𝟙 A'.U))
        (yoneda.map_preimage φ)
    change φ.app (op A'.U) (𝟙 A'.U) = yoneda.preimage φ
    rw [← h]
    exact Category.id_comp (yoneda.preimage φ)
  rw [← key A]
  exact finite_type_atlas_lft_transfer 𝒳T hXT A₁ A (by rwa [key A₁])

/-- Step of `properDMStack_hom_isProper`: locally of finite type at smooth atlases of the
2-fibre products of a morphism from a proper DM stack to a separated finite-type DM stack. -/
@[blueprint "proper_dm_stack_hom_is_proper_lft"]
theorem properDMStack_hom_isProper_lft {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hXproper : dmFiniteTypeProperStacks.IsProperStack X)
    (p : StackOver.Hom X Y) :
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)),
        LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))))) :=
  separatedDMStack_hom_locallyOfFiniteType hX hY p

end HodgeAtoms.Stack
