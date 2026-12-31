module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_eval
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- The derived pullback of the action of a split-torus monomial is the action of the
pulled-back monomial endomorphism. -/
theorem dmStackDerivedPullback_map_splitTorusMonomial {S : Scheme.{u}} {r : ℕ}
    (Z : StackOver S)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    {R : StackInGroupoids.{u}} (hR : IsDeligneMumford R)
    (u : StackInGroupoids.Hom R (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (χ : Fin r → ℤ)
    (M : DerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)) :
    (dmStackDerivedPullback u hP hR).map
        (derivedUnitAction (Z := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
          (splitTorusMonomialMultiplication Z χ) M) =
      derivedUnitAction
        (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp u
          (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase)) χ)
        ((dmStackDerivedPullback u hP hR).obj M) :=
  dmStackDerivedPullback_map_derivedUnitAction u hP hR
    (dmModulePullback_map_splitTorusMonomial Z hP hR u χ (𝟙_ _)) M

/-- The derived pullback of the action of a split-torus monomial along the unit section of an
action of the split torus is the identity. -/
theorem dmStackDerivedPullback_unitMap_map_splitTorusMonomial {S : Scheme.{u}} (r : ℕ)
    (YOver : StackOver S) (hY : IsDeligneMumford YOver.X)
    (act : DmStackGroupAction (G := (splitTorusOver S (ULift.{u} (Fin r))).X) YOver.X YOver.toBase)
    (χ : Fin r → ℤ)
    (M : DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X YOver).X)) :
    (dmStackDerivedPullback act.unitMap
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) YOver hY) hY).map
        (derivedUnitAction (Z := (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X YOver).X)
          (splitTorusMonomialMultiplication YOver χ) M) =
      𝟙 _ := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X YOver).X
  let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
  have hmod : (dmModulePullback act.unitMap hP hY).map
        ((λ_ (𝟙_ (DifferentialStackModules P))).inv ≫
          (splitTorusMonomialMultiplication YOver χ ▷ 𝟙_ (DifferentialStackModules P)) ≫
          (λ_ (𝟙_ (DifferentialStackModules P))).hom) =
      (λ_ ((dmModulePullback act.unitMap hP hY).obj (𝟙_ (DifferentialStackModules P)))).inv ≫
        (𝟙 (SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing YOver.X.toSchPseudofunctor))) ▷
          (dmModulePullback act.unitMap hP hY).obj (𝟙_ (DifferentialStackModules P))) ≫
        (λ_ ((dmModulePullback act.unitMap hP hY).obj (𝟙_ (DifferentialStackModules P)))).hom := by
    have h : ∀ N : DifferentialStackModules YOver.X,
        (λ_ N).inv ≫ (𝟙 (𝟙_ (DifferentialStackModules YOver.X)) ▷ N) ≫ (λ_ N).hom = 𝟙 N := by
      intro N
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    exact (unitPullback_monomialMul_eq_id r YOver hY act.unitMap act.unitMap_fst χ _).trans
      (h _).symm
  rw [dmStackDerivedPullback_map_derivedUnitAction act.unitMap hP hY hmod M,
    derivedUnitAction_id]

/-- The derived pullback along the split-torus projection of a quasi-coherent object of `D(Y)`
is quasi-coherent. -/
theorem dmStackDerivedPullback_proj_isDmSmallQcoh {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hK : IsDmSmallQcoh hY K) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    IsDmSmallQcoh hP
      ((dmStackDerivedPullback
        (groupSchemeActionProjectionPseudofunctor T.X Y) hY hP).obj K) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X Y).X
  let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
  let p := groupSchemeActionProjectionPseudofunctor T.X Y
  let φp := inducedEtaleRingedToposMorphism p hY hP
  let RZ := structureSheafCommRing Y.X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  obtain ⟨hLim, hColim⟩ := splitTorus_projection_pullback_exact r Y hY hP
  haveI : PreservesFiniteLimits (Sheaf.modulePullback RZ RP φp) := hLim
  haveI : PreservesFiniteColimits (Sheaf.modulePullback RZ RP φp) := hColim
  apply (isDmSmallQcoh_iff hP _).mpr
  intro n
  have hqc : SheafOfModules.isQuasicoherent (ringCatSheaf RZ)
      ((@DerivedCategory.homologyFunctor _ _ _
        (smallEtaleHasDerivedCategory Y.X) n).obj K) :=
    (isDmSmallQcoh_iff hY K).mp hK n
  obtain ⟨i⟩ := nonempty_homology_totalLeftPullback_iso φp K n
  have hqc' := dmModulePullback_isQuasicoherent p hY hP _ hqc
  rw [dmModulePullback_def] at hqc'
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf RP)).prop_of_iso i.symm hqc'

end HodgeAtoms
