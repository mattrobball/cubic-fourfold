module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `normalization_morphism_proper`: a morphism `p : X ⟶ Y` over `B` of separated
finite-type Deligne–Mumford stacks, representable with every base change a scheme finite over the
base-change scheme, is universally closed (condition (4) of `IsProperMorphismDMStacks`): for every
scheme `T` and `t : h_T ⟶ Y`, the point-space map `|X ×_Y h_T| → |T|` is closed. -/
@[blueprint "normalization_morphism_proper.finite_closed"]
theorem isProperMorphismDMStacks_of_representable_finite_closed {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
        @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
          (dmFiniteTypeProperStacks.pointsTopology _) (pT T t)) := by
  intro _ T t
  obtain ⟨R, U, e, hfin⟩ := hp.2.2 T t
  obtain ⟨ψ, eT, hfac⟩ := spaceRep_fibFactor p.left T t R U e
    (yoneda.preimage (e.hom ≫ R.toBase)) (yoneda.map_preimage _).symm
  have hfinI : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := hfin
  change IsClosedMap (Classical.choose (points_map_continuous
    (X := twoFibreProductStack p.left t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)) :
      StackPoints (twoFibreProductStack p.left t) → StackPoints (schemeStack T))
  rw [hfac]
  exact eT.isClosedMap.comp
    ((Scheme.Hom.isClosedMap (yoneda.preimage (e.hom ≫ R.toBase))).comp ψ.symm.isClosedMap)

end HodgeAtoms.Stack
