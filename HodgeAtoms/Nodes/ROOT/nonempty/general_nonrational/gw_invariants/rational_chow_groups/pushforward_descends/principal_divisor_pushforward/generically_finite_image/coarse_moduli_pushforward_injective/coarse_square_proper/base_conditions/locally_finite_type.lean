module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_lft.exists_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_square_proper.base_conditions.locally_finite_type"]
theorem coarseSquare_proper_baseConditions_locallyFiniteType {K : Type u} [Field K]
    (M' M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (g : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M)) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)))) := by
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
  have hXT : IsAlgebraicStack (twoFibreProductStack g.left t) :=
    twoFibreProduct_isAlgebraicStack g.left t hM'.2.2.1 hM.2.2.1 hTalg
  let 𝒳T : StackOver T := ⟨twoFibreProductStack g.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t⟩
  obtain ⟨A₁, hA₁⟩ := properDMStack_hom_isProper_lft_existsAtlas hM' hM g T t
  have key : ∀ A' : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left t),
      𝒳T.str ((A'.map.app (.mk (op A'.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A'.U ⟶ A'.U)) from ⟨⟨𝟙 A'.U⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))) := by
    intro A'
    let φ : yoneda.obj A'.U ⟶ yoneda.obj T :=
      homOfStrongTrans (X := yoneda.obj A'.U) (Y := yoneda.obj T)
        (A'.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))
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

