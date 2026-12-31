module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_scalars
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_projector_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_projector_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_restriction.abstract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_restriction.monomial
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.summand_transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge

/-!
# Equivariance and the endomorphism given by a linearization

For a trivial action a linearization is an automorphism of the pullback along the projection.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" S "," r ")" => splitTorusOver S (ULift.{0} (Fin r))
local notation "TP(" S "," r "," Y "," hY ")" =>
  groupSchemeActionProduct_isDeligneMumford Tor(S, r) (OnBase Y) hY
local notation "pr(" S "," r "," Y ")" =>
  groupSchemeActionProjectionPseudofunctor (Tor(S, r)).X (OnBase Y)
local notation "Lin(" S "," r "," Y "," hY "," M ")" =>
  DmStackModuleLinearization S (Tor(S, r)).X hY (trivialDmStackGroupAction Tor(S, r) Y)
    TP(S, r, Y, hY) (groupSchemeActionTriple_isDeligneMumford Tor(S, r) (OnBase Y) hY) M
local notation "act[" m ", " L "]" =>
  CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.leftUnitor L).inv
    (CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.whiskerRight m L)
      (MonoidalCategoryStruct.leftUnitor L).hom)

variable {S : Scheme.{0}} {r : ℕ} {Y Z : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S)}
  {hY : IsDeligneMumford (OnBase Y).X} {hZ : IsDeligneMumford (OnBase Z).X}

/-- A map that commutes with the endomorphisms given by two linearizations is equivariant. -/
theorem isEquivariantModuleHom_of_projection {M₁ M₂ : DifferentialStackModules (OnBase Y).X}
    (lin₁ : Lin(S, r, Y, hY, M₁)) (lin₂ : Lin(S, r, Y, hY, M₂)) (f : M₁ ⟶ M₂)
    (h : (dmModulePullback pr(S, r, Y) hY TP(S, r, Y, hY)).map f ≫ lin₂.lin.hom ≫
        (dmModulePullbackCongr hY TP(S, r, Y, hY)
          (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Y)).hom.app M₂ =
      (lin₁.lin.hom ≫ (dmModulePullbackCongr hY TP(S, r, Y, hY)
          (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Y)).hom.app M₁) ≫
        (dmModulePullback pr(S, r, Y) hY TP(S, r, Y, hY)).map f) :
    IsEquivariantModuleHom r Y hY lin₁ lin₂ f := by
  let c := dmModulePullbackCongr hY TP(S, r, Y, hY)
    (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Y)
  refine (isEquivariantModuleHom_iff r Y hY lin₁ lin₂ f).mpr ?_
  apply (cancel_mono (c.hom.app M₂)).mp
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (lin₁.lin.hom ≫ ·) (c.hom.naturality f).symm

/-- The weight projectors commute with the endomorphism given by the linearization. -/
theorem moduleWeightProjector_comm_projection (M : DifferentialStackModules (OnBase Z).X)
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase Z).X.toSchPseudofunctor)) M)
    (lin : Lin(S, r, Z, hZ, M)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (dmModulePullback pr(S, r, Z) hZ TP(S, r, Z, hZ)).map (moduleWeightProjector r Z hZ M hM lin ψ) ≫
        lin.lin.hom ≫ (dmModulePullbackCongr hZ TP(S, r, Z, hZ)
          (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Z)).hom.app M =
      (lin.lin.hom ≫ (dmModulePullbackCongr hZ TP(S, r, Z, hZ)
          (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Z)).hom.app M) ≫
        (dmModulePullback pr(S, r, Z) hZ TP(S, r, Z, hZ)).map
          (moduleWeightProjector r Z hZ M hM lin ψ) := by
  let c := dmModulePullbackCongr hZ TP(S, r, Z, hZ)
    (trivialDmStackGroupAction_smul_eq_proj Tor(S, r) Z)
  have h := (isEquivariantModuleHom_iff r Z hZ lin lin _).mp
    (moduleWeightProjector_isEquivariant r Z hZ M hM lin ψ)
  have hn := c.hom.naturality (moduleWeightProjector r Z hZ M hM lin ψ)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.hom.app M) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (lin.lin.hom ≫ ·) hn

/-- The weight projectors are orthogonal idempotents. -/
theorem moduleWeightProjector_comp_ite [DecidableEq (TauCeti.SplitTorus.characterGroup (Fin r))]
    (M : DifferentialStackModules (OnBase Z).X)
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase Z).X.toSchPseudofunctor)) M)
    (lin : Lin(S, r, Z, hZ, M)) (i l : TauCeti.SplitTorus.characterGroup (Fin r)) :
    moduleWeightProjector r Z hZ M hM lin i ≫ moduleWeightProjector r Z hZ M hM lin l =
      if i = l then moduleWeightProjector r Z hZ M hM lin i else 0 := by
  refine (moduleWeightProjector_comp r Z hZ M hM lin i l).trans ?_
  by_cases h : i = l
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end HodgeAtoms
