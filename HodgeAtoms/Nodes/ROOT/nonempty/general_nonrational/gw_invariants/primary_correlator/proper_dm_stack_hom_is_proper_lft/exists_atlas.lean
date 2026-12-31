module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stack_base_change_locally_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks


@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `properDMStack_hom_isProper_lft`: for a morphism `p : X ⟶ Y` over `B` of separated
finite-type Deligne–Mumford stacks, every 2-fibre product `X ×_Y h_T` has SOME smooth atlas whose
composite atlas morphism to `T` is locally of finite type. -/
@[blueprint "proper_dm_stack_hom_is_proper_lft_exists_atlas"]
theorem properDMStack_hom_isProper_lft_existsAtlas {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X) :
    ∃ A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)))) := by
  have hX_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X := by
    rcases hX.2.2.2 with ⟨A, -, hA⟩
    exact ⟨hX.2.2.1, ⟨A, hA⟩⟩
  have hY_alg : IsAlgebraicStack Y.X := hY.2.2.1
  let 𝒳T : StackOver T :=
    ⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t⟩
  have h_fiber_lft := stackBaseChange_locallyOfFiniteType p hX_lft hY_alg t
  rcases h_fiber_lft with ⟨-, ⟨A, hA⟩⟩
  refine ⟨A, ?_⟩
  have key : ∀ A' : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t),
      𝒳T.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))) := by
    intro A'
    let φ : yoneda.obj A'.U ⟶ yoneda.obj T :=
      homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    have h : (yoneda.map (yoneda.preimage φ)).app (op A'.U) (𝟙 A'.U) =
        φ.app (op A'.U) (𝟙 A'.U) :=
      congrArg (fun ψ : yoneda.obj A'.U ⟶ yoneda.obj T => ψ.app (op A'.U) (𝟙 A'.U))
        (yoneda.map_preimage φ)
    change φ.app (op A'.U) (𝟙 A'.U) = yoneda.preimage φ
    rw [← h]
    exact Category.id_comp (yoneda.preimage φ)
  rw [← key A]
  exact hA

end HodgeAtoms.Stack
