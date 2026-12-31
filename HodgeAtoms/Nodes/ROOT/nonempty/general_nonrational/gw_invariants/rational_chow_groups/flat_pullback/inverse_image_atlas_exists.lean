module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The scheme-theoretic inverse image of an integral closed substack under a morphism of
separated finite-type Deligne-Mumford stacks over a locally Noetherian scheme has a locally
Noetherian etale surjective scheme atlas. -/
@[blueprint "dm_stack_inverse_image_atlas_exists"]
theorem inverse_image_atlas_exists
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) :
    ∃ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
      (p : (schemeStack A).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p := by
  obtain ⟨hXdm, hXsep, hXft⟩ := hX
  obtain ⟨hYdm, hYsep, hYft⟩ := hY
  have hVprops := closedSubstack_inherits_stack_properties Y V
  obtain ⟨hVdm, hVsep, hVft⟩ := hVprops
  have hWft : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (StackOver.twoFibreProduct f (V.W.inclusionOver Y)) :=
    twoFibreProduct_finiteType f (V.W.inclusionOver Y) hXdm hYdm hVdm
      hXsep hYsep hVsep hXft hYft hVft
  have hWdm : IsDeligneMumford (StackOver.twoFibreProduct f (V.W.inclusionOver Y)).X :=
    dmStackFibreProduct_isDeligneMumford f.left (V.W.inclusionOver Y).left
      hXdm hYdm hVdm
  obtain ⟨U, p, hpE, hpS⟩ := hWdm.exists_etale_atlas
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T t
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  have hAlg : IsAlgebraicStack (StackOver.twoFibreProduct f (V.W.inclusionOver Y)).X :=
    hWdm.isAlgebraicStack
  obtain ⟨_, A0, _hqc, hlft0⟩ := hWft
  let AU : SmoothAtlas (StackOver.twoFibreProduct f (V.W.inclusionOver Y)).X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hEtaleToSmooth p hpE
      isSurjective := hpS }
  have hlftU : LocallyOfFiniteType
      ((StackOver.twoFibreProduct f (V.W.inclusionOver Y)).str
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
    finite_type_atlas_lft_transfer _ hAlg A0 AU hlft0
  haveI : LocallyOfFiniteType
      ((StackOver.twoFibreProduct f (V.W.inclusionOver Y)).str
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := hlftU
  have hUnoeth : IsLocallyNoetherian U :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((StackOver.twoFibreProduct f (V.W.inclusionOver Y)).str
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
  exact ⟨U, hUnoeth, p, hpE, hpS⟩

end HodgeAtoms.Stack
