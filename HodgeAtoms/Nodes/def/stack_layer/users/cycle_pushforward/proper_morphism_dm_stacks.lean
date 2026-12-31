module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

/-!
# Proper morphisms of separated finite-type Deligne–Mumford stacks over a base scheme

A morphism `p : X ⟶ Y` of separated Deligne–Mumford stacks of finite type over a scheme `B` is
proper if it is intrinsically relatively quasi-compact, locally of finite type, separated (its
relative diagonal `X ⟶ X ×_Y X` is proper) and universally closed. No representability is
assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open scoped Pseudofunctor.StrongTrans

universe u

/-- `p : X ⟶ Y`, a morphism over `B` of separated Deligne–Mumford stacks of finite type over a
scheme `B`, is proper. For a scheme `T` and `t : h_T ⟶ Y`, `X_T = X ×_Y h_T` is the 2-fibre product
stack `twoFibreProductStack p t` and `|p_T| : |X_T| → |T|` is the continuous point-space map of its
second projection (`points_map_continuous`). Then `p` is proper iff
(1) for every `T`, `t` and quasi-compact open `V ⊆ |T|`, `|p_T|⁻¹ V` is quasi-compact;
(2) for every `T`, `t` and smooth scheme atlas `U ⟶ X_T`, the composite `U ⟶ T` is locally of
finite type;
(3) a relative diagonal `δ : X ⟶ X ×_Y X` (with `δ ≫ pr₁ ≅ 𝟙`, `δ ≫ pr₂ ≅ 𝟙` compatible with the
comparison 2-morphism) is proper in the sense of `IsProperStack`;
(4) for every `T`, `t`, the map `|p_T|` is closed. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks"]
def IsProperMorphismDMStacks {B : Scheme.{u}} {X Y : StackOver B}
    (_hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (_hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) : Prop :=
  let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      dmFiniteTypeProperStacks.points (twoFibreProductStack p.left t) →
        dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
    Classical.choose (points_map_continuous (X := twoFibreProductStack p.left t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
  (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) ∧
  (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))))) ∧
  (∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor),
      eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left ∧
      IsProperStack δ) ∧
  (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _) (pT T t))

end HodgeAtoms.Stack
