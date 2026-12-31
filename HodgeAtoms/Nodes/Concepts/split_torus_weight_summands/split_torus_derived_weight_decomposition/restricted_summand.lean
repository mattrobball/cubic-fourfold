module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_base_change
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.summand_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.weights.monomial_inclusion

/-!
# Weight summands of a restricted complex

If the descent automorphism of a complex on `F` is the pullback of the one of a complex on `L`
along an equivariant map, for the trivial actions of a split torus, then the weight summands are the
pullbacks of the weight summands.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Desc(" S "," r "," Y "," hY "," K ")" =>
  EquivariantActionGroupoidDescent S (splitTorusOver S (ULift (Fin r))).X hY
    (trivialDmStackGroupAction (splitTorusOver S (ULift (Fin r))) Y) K
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)

/-- The derived pullback along a map of Deligne-Mumford stacks is a left adjoint. -/
theorem dmStackDerivedPullback_isLeftAdjoint {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    (dmStackDerivedPullback g hX hX').IsLeftAdjoint := by
  rw [dmStackDerivedPullback_eq g hX hX']
  exact (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing X'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hX')).derivedAdj.isLeftAdjoint

variable {S : Scheme.{u}} (r : ℕ)
  (Y Z : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
  (hY : IsDeligneMumford (OnBase Y).X) (hZ : IsDeligneMumford (OnBase Z).X)
  (j : StackOver.Hom (OnBase Y) (OnBase Z))

/-- The comparison of the two orders of pullback along the projections of the products with a split
torus and an equivariant map between stacks with trivial actions. -/
def torusProductSquareIso :
    dmStackDerivedPullback j.left hZ hY ⋙ trivialActionDescentPullback r Y hY ≅
      trivialActionDescentPullback r Z hZ ⋙ dmStackDerivedPullback
        (groupSchemeActionProductMap (splitTorusOver S (ULift (Fin r))).X j).left
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Z) hZ)
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY) := by
  let c := actionProductProjectionCell (F := Y) (X := Z) (splitTorusOver S (ULift (Fin r))) j
  exact dmDerivedPullbackSquareOfTwoCell _ _ _ _ c hZ hY _ _

/-- The comparison of the two orders of pullback is the derived pullback square of the
projections. -/
theorem torusProductSquareIso_def :
    let c := actionProductProjectionCell (F := Y) (X := Z) (splitTorusOver S (ULift (Fin r))) j
    torusProductSquareIso r Y Z hY hZ j =
      (by exact dmDerivedPullbackSquareOfTwoCell _ _ _ _ c hZ hY _ _) := by
  rfl

variable {r Y Z hY hZ j}

/-- If the descent automorphism of `K'` is the pullback of the one of `K`, the pullback of a map on
whose source the automorphism of `K` acts by a monomial has the same property. -/
theorem monomial_inclusion_pullback
    {K : DerivedCategory (DifferentialStackModules (OnBase Z).X)}
    {K' : DerivedCategory (DifferentialStackModules (OnBase Y).X)}
    (desc : Desc(S, r, Z, hZ, K)) (desc' : Desc(S, r, Y, hY, K'))
    (ε : K' ≅ (dmStackDerivedPullback j.left hZ hY).obj K)
    (hε : (trivialActionDescentAut r Y hY K' desc').hom ≫
        (trivialActionDescentPullback r Y hY).map ε.hom =
      (trivialActionDescentPullback r Y hY).map ε.hom ≫
        (torusProductSquareIso r Y Z hY hZ j).hom.app K ≫
          (dmStackDerivedPullback
            (groupSchemeActionProductMap (splitTorusOver S (ULift (Fin r))).X j).left
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Z) hZ)
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)).map
              (trivialActionDescentAut r Z hZ K desc).hom ≫
          (torusProductSquareIso r Y Z hY hZ j).inv.app K)
    (ψ : TauCeti.SplitTorus.characterGroup (Fin r))
    {J : DerivedCategory (DifferentialStackModules (OnBase Z).X)} (f : J ⟶ K)
    (h : (trivialActionDescentPullback r Z hZ).map f ≫ (trivialActionDescentAut r Z hZ K desc).hom =
      (trivialActionDescentPullback r Z hZ).map f ≫
        derivedUnitAction (Z := (groupSchemeActionProduct (splitTorusOver S (ULift (Fin r))).X
            (OnBase Z)).X) (splitTorusMonomialMultiplication (OnBase Z) ψ)
          ((trivialActionDescentPullback r Z hZ).obj K)) :
    (trivialActionDescentPullback r Y hY).map ((dmStackDerivedPullback j.left hZ hY).map f ≫ ε.inv) ≫
        (trivialActionDescentAut r Y hY K' desc').hom =
      (trivialActionDescentPullback r Y hY).map
          ((dmStackDerivedPullback j.left hZ hY).map f ≫ ε.inv) ≫
        derivedUnitAction (Z := (groupSchemeActionProduct (splitTorusOver S (ULift (Fin r))).X
            (OnBase Y)).X) (splitTorusMonomialMultiplication (OnBase Y) ψ)
          ((trivialActionDescentPullback r Y hY).obj K') := by
  let W := dmStackDerivedPullback
    (groupSchemeActionProductMap (splitTorusOver S (ULift (Fin r))).X j).left
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Z) hZ)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)
  have hm := dmStackDerivedPullback_map_monomial_of_actFst (OnBase Y) (OnBase Z)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Z) hZ)
    (groupSchemeActionProductMap (splitTorusOver S (ULift (Fin r))).X j).left
    (groupSchemeActionProductMap_projections (splitTorusOver S (ULift (Fin r))).X j).1 ψ
    ((trivialActionDescentPullback r Z hZ).obj K)
  have hr := restricted_endomorphism_comp (torusProductSquareIso r Y Z hY hZ j) f
    (W.map (derivedUnitAction (Z := (groupSchemeActionProduct (splitTorusOver S (ULift (Fin r))).X
      (OnBase Z)).X) (splitTorusMonomialMultiplication (OnBase Z) ψ)
      ((trivialActionDescentPullback r Z hZ).obj K)))
    (W.map (trivialActionDescentAut r Z hZ K desc).hom)
    (fun M => derivedUnitAction (Z := (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase Y)).X)
      (splitTorusMonomialMultiplication (OnBase Y) ψ) M)
    (fun g => derivedUnitAction_naturality g) hm
    ((W.map_comp _ _).symm.trans ((congrArg W.map h).trans (W.map_comp _ _)))
  exact comp_eq_of_conjugate (trivialActionDescentPullback r Y hY) ε
    ((dmStackDerivedPullback j.left hZ hY).map f) _ _ _ _ hε (derivedUnitAction_naturality _) hr

/-- If the descent automorphism of `K'` is the pullback of the one of `K`, each weight summand of
`K'` is the pullback of the weight summand of `K`, compatibly with the inclusions. -/
theorem exists_restrictedWeightSummandIso
    {K : DerivedCategory (DifferentialStackModules (OnBase Z).X)}
    {K' : DerivedCategory (DifferentialStackModules (OnBase Y).X)}
    (desc : Desc(S, r, Z, hZ, K)) (desc' : Desc(S, r, Y, hY, K'))
    (V : SplitTorusWeightSummandsObjData r Z hZ K desc)
    (W : SplitTorusWeightSummandsObjData r Y hY K' desc')
    (ε : K' ≅ (dmStackDerivedPullback j.left hZ hY).obj K)
    (hε : (trivialActionDescentAut r Y hY K' desc').hom ≫
        (trivialActionDescentPullback r Y hY).map ε.hom =
      (trivialActionDescentPullback r Y hY).map ε.hom ≫
        (torusProductSquareIso r Y Z hY hZ j).hom.app K ≫
          (dmStackDerivedPullback
            (groupSchemeActionProductMap (splitTorusOver S (ULift (Fin r))).X j).left
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Z) hZ)
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift (Fin r))) (OnBase Y) hY)).map
              (trivialActionDescentAut r Z hZ K desc).hom ≫
          (torusProductSquareIso r Y Z hY hZ j).inv.app K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ∃ κ : W.summand χ ≅ (dmStackDerivedPullback j.left hZ hY).obj (V.summand χ),
      κ.hom ≫ (dmStackDerivedPullback j.left hZ hY).map (V.split χ).i = (W.split χ).i ≫ ε.hom := by
  classical
  let L := dmStackDerivedPullback j.left hZ hY
  have hL : L.IsLeftAdjoint := dmStackDerivedPullback_isLeftAdjoint j.left hZ hY
  obtain ⟨ho, hm⟩ := derivedWeightProjector_comp_and_monomial r Z hZ desc
  have hie : ∀ ψ, (V.split ψ).i ≫ derivedWeightProjector r Z hZ K desc ψ = (V.split ψ).i := by
    intro ψ
    rw [← V.split_r_i ψ, (V.split ψ).retract_assoc]
  have hi := fun ψ => comp_eq_of_absorb (trivialActionDescentPullback r Z hZ) (V.split ψ).i
    (derivedWeightProjector r Z hZ K desc ψ) _ _ (hm ψ).1 (hie ψ)
  have hcop := dmSmallHasCoproducts (OnBase Z).X
  have hd := V.directSum_isIso
  have key : ε.inv ≫ derivedWeightProjector r Y hY K' desc' χ ≫ ε.hom =
      L.map (derivedWeightProjector r Z hZ K desc χ) := by
    refine map_hom_ext_of_sigma_desc L _ hd fun ψ => ?_
    exact conjugate_projector_on_summand L ε (V.split ψ.down).i _ _
      (derivedWeightProjector_of_monomial_inclusion r Z hZ K desc ψ.down χ _ (hi ψ.down))
      (derivedWeightProjector_of_monomial_inclusion r Y hY K' desc' ψ.down χ _
        (monomial_inclusion_pullback desc desc' ε hε ψ.down _ (hi ψ.down)))
      (L.map_zero _ _)
  refine exists_retract_iso_of_idempotent L (V.split χ) (W.split χ) ε ?_
  exact (congrArg (· ≫ ε.hom) (W.split_r_i χ)).trans (((Iso.inv_comp_eq ε).mp key).trans
    (congrArg (fun x => ε.hom ≫ L.map x) (V.split_r_i χ).symm))

end HodgeAtoms
