module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.conormal_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.base_change_iso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

/-!
# Unit and cocycle laws of the linearization of the conormal module
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- A 2-Cartesian square with prescribed sides is 2-Cartesian with its own cell. -/
private theorem isTwoCartesianWithCell_of_squareAt {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    (sq : TwoCartesianSquareAt i f g i')
    (c : @Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ (g ≫ₛ i) (i' ≫ₛ f))
    (hc : cartesianSquareCell sq = c) : IsTwoCartesianWithCell i f g i' c :=
  IsTwoCartesianWithCell.of_square sq.square sq.apex_eq sq.fst_heq sq.snd_heq
    ((TwoCartesianSquareAt.comm_heq sq).symm.trans
      (heq_of_eq ((cartesianSquareCell_eq_comm sq).symm.trans hc)))

/-- The conormal base change along the identity square is an isomorphism. -/
private theorem isIso_dmConormalBaseChange_id {F X : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (i : StackInGroupoids.Hom F X)
    (hi : IsClosedImmersion i)
    (h : Pseudofunctor.StrongTrans.id F.toSchPseudofunctor ≫ₛ i =
      i ≫ₛ Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    IsIso (dmConormalBaseChange hF hX hF hX i (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id F.toSchPseudofunctor) i (eqToIso h)) := by
  have hc := isTwoCartesianWithCell_identity i
  have hu := unitors_eqToIso (F := F.toSchPseudofunctor) (G := X.toSchPseudofunctor) i h
  refine isIso_of_isDmConormalBaseChange hF hX hF hX i _ _ i (eqToIso h) hi
    (isFlatMorphismDMStacks_of_isRepresentableWith _ identity_isRepresentableWith_flat) ?_ _
    (dmConormalBaseChange_spec hF hX hF hX i _ _ i (eqToIso h))
  rw [← hu]
  exact hc

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}}
  {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
  {i : StackInGroupoids.Hom F X}
  {actionF : DmStackGroupAction (G := G) F toBaseF}
  {actionX : DmStackGroupAction (G := G) X toBaseX}

local notation "pr" => groupSchemeActionProjectionPseudofunctor (S := S) G

/-- The conormal base change along the projections of the triple products is an isomorphism. -/
private theorem isIso_dmConormalBaseChange_tripleProjection [Flat G.hom]
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTripleF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (hi : IsClosedImmersion i) (ho : i ≫ₛ toBaseX = toBaseF)
    {k : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (tripDom (G := G) toBaseX)}
    (hk : k ≫ₛ tripFst (G := G) toBaseX = tripFst toBaseF)
    (h : TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseF ≫ₛ i =
      k ≫ₛ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseX) :
    IsIso (dmConormalBaseChange hF hX hTripleF hTripleX i
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseX)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseF) k (eqToIso h)) := by
  obtain ⟨sq, hsq⟩ := exists_squareAt_of_outer (A := tripDom (G := G) toBaseF)
    (B := tripDom (G := G) toBaseX) (X := F) (Y := X) (D := gSq (G := G)) _ k i _
    (tripFst (G := G) toBaseX) toBaseX (gSqToS (G := G))
    (isTwoCartesian_snd_fst (gSqToS (G := G)) toBaseX) (tripFst toBaseF) hk toBaseF ho
    (isTwoCartesian_snd_fst (gSqToS (G := G)) toBaseF) (eqToIso h)
  have hc := isTwoCartesianWithCell_of_squareAt (F := F) (X := X)
    (F' := tripDom (G := G) toBaseF) (X' := tripDom (G := G) toBaseX) sq _ hsq
  exact isIso_of_isDmConormalBaseChange hF hX hTripleF hTripleX i _ _ k (eqToIso h) hi
    (isFlatMorphismDMStacks_of_isRepresentableWith (X := tripDom (G := G) toBaseX) _
      (twoFibreProductSnd_isRepresentableWith (gSqToS (G := G)) toBaseX (gSqToS_flat ‹_›))) hc _
    (dmConormalBaseChange_spec hF hX hTripleF hTripleX i _ _ k (eqToIso h))

/-- The isomorphism on the conormal module satisfies the unit and cocycle laws. -/
@[blueprint "equivariant_conormal_linearization_laws"]
theorem equivariantConormalLin_laws [Flat G.hom]
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (hTripleF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (_hTripleX : IsDeligneMumford (tripDom (G := G) toBaseX))
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX)
    (hi : IsClosedImmersion i) :
    twoTermUnitLaw S G hF actionF hProdF
        (equivariantConormalLin hF hX hProdF hProdX e hi) ∧
      twoTermCocycleLaw S G hF actionF hProdF hTripleF
        (equivariantConormalLin hF hX hProdF hProdX e hi) := by
  have hT := equivariantConormalLin_comp_baseChange hF hX hProdF hProdX e hi
  constructor
  · have h1 : Pseudofunctor.StrongTrans.id F.toSchPseudofunctor ≫ₛ i =
        i ≫ₛ Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :=
      (Category.id_comp (obj := StackInGroupoids.{u}) i).trans
        (Category.comp_id (obj := StackInGroupoids.{u}) i).symm
    have := isIso_dmConormalBaseChange_id hF hX i hi h1
    refine twoTermUnitLaw_of_pullbackHom_heq_id hF actionF hProdF _ ?_
    exact dmConormalComparison_unit hF hX hProdF hProdX e.onProduct_snd.symm e.smul_hom
      e.unitMap_onProduct actionF.unitMap_snd actionF.one_smul actionX.unitMap_snd actionX.one_smul
      h1 _ hT.1
  · obtain ⟨k, hm, hb, hr, _, hk⟩ := e.exists_tripleMap
    have h2 : (actionF.faceDrop ≫ₛ pr ⟨F, toBaseF⟩) ≫ₛ i =
        k ≫ₛ (actionX.faceDrop ≫ₛ pr ⟨X, toBaseX⟩) :=
      (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
        ((congrArg (actionF.faceDrop ≫ₛ ·) e.onProduct_snd.symm).trans
          ((Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm.trans
            ((congrArg (· ≫ₛ pr ⟨X, toBaseX⟩) hr).trans
              (Category.assoc (obj := StackInGroupoids.{u}) _ _ _))))
    have : IsIso (dmConormalBaseChange hF hX hTripleF _hTripleX i
        (actionX.faceDrop ≫ₛ pr ⟨X, toBaseX⟩) (actionF.faceDrop ≫ₛ pr ⟨F, toBaseF⟩) k
        (eqToIso h2)) := by
      have key : ∀ {q : StackInGroupoids.Hom (tripDom (G := G) toBaseF) F}
          {q₀ : StackInGroupoids.Hom (tripDom (G := G) toBaseX) X}
          (_ : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseF)
          (_ : q₀ = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) toBaseX)
          (h : q ≫ₛ i = k ≫ₛ q₀),
          IsIso (dmConormalBaseChange hF hX hTripleF _hTripleX i q₀ q k (eqToIso h)) := by
        intro q q₀ e₁ e₂ h
        subst e₁ e₂
        exact isIso_dmConormalBaseChange_tripleProjection hF hX hTripleF _hTripleX hi e.overBase
          hk h
      exact key actionF.faceDrop_snd actionX.faceDrop_snd h2
    refine twoTermCocycleLaw_of_pullbackHom_heq hF actionF hProdF hTripleF _ rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G actionF) HEq.rfl ?_
    exact dmConormalComparison_cocycle hF hX hProdF hProdX hTripleF _hTripleX
      e.onProduct_snd.symm e.smul_hom hm hb hr
      (actionF.mulWhisker_snd.trans actionF.faceDrop_snd.symm) actionF.mul_smul
      (equivariantLinearization_hbq S G actionF)
      (actionX.mulWhisker_snd.trans actionX.faceDrop_snd.symm) actionX.mul_smul
      (equivariantLinearization_hbq S G actionX) h2 _ hT.2

end HodgeAtoms
