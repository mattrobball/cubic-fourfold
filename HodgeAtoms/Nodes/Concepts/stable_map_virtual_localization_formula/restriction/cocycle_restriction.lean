module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.restricted_laws
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.linearization_cocycle_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.module_unit_law

/-!
# Restriction of a linearization along a map of action groupoids

A linearization of a module on the target of a map of action groupoids, whose source has the
trivial action, restricts to a linearization of its pull-back.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

variable {H : Over S} [GrpObj H]

/-- The cocycle law for the restricted isomorphism of a linearization. -/
theorem restrictedCocycleLaw_of_linearization
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (act : DmStackGroupAction (G := H) X toBase)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford (tripDom (G := H) toBase))
    (hsmul : actF.smul = groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
    (i : StackInGroupoids.Hom F X)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBaseF⟩).X
      (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hh : StackInGroupoids.Hom (tripDom (G := G) toBaseF) (tripDom (G := H) toBase))
    (before : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩).vcomp i,
      h.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      actF.smul.vcomp i, h.vcomp act.smul))
    (cu : Cell(F, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.unitMap.vcomp h, i.vcomp act.unitMap))
    (c₀ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.faceDrop.vcomp h, hh.vcomp act.faceDrop))
    (c₁ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      actF.mulWhisker.vcomp h, hh.vcomp act.mulWhisker))
    (c₂ : Cell(tripDom (G := G) toBaseF, (groupSchemeActionProduct H ⟨X, toBase⟩).X;
      (actF.assoc.vcomp actF.actWhisker).vcomp h, hh.vcomp (act.assoc.vcomp act.actWhisker)))
    {Hp : act.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ha : act.unitMap.vcomp act.smul = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor}
    {Ep : actF.unitMap.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {Ea : actF.unitMap.vcomp actF.smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor}
    {H₀₁ : act.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) =
      act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)}
    {H₀₂ : act.faceDrop.vcomp act.smul = (act.assoc.vcomp act.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)}
    {H₂₁ : (act.assoc.vcomp act.actWhisker).vcomp act.smul = act.mulWhisker.vcomp act.smul}
    {E₀₁ : actF.mulWhisker.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) =
      actF.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₀₂ : actF.faceDrop.vcomp actF.smul = (actF.assoc.vcomp actF.actWhisker).vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)}
    {E₂₁ : (actF.assoc.vcomp actF.actWhisker).vcomp actF.smul = actF.mulWhisker.vcomp actF.smul}
    (C : CoherentActionCells (i := i) (hh := hh) before after cu c₀ c₁ c₂ Hp Ha Ep Ea
      H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (M : Mod(X)) (L : DmStackModuleLinearization S H hX act hDX hTX M) :
    twoTermCocycleLaw S G hF actF hDF hTF (fixedModuleDescentIso i h (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
        act.smul (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
        hX hF hDX hDF M L.lin) := by
  refine restrictedCocycleLaw hF hX actF _ act.smul act.unitMap act.mulWhisker
    (act.assoc.vcomp act.actWhisker) act.faceDrop hDF hDX hTF hTX hsmul i h hh before after cu c₀ c₁ c₂
    C M L.lin ?_
  have hexp := twoTermCocycleLaw_expanded S H hX act hDX hTX L.lin L.cocycle
  have hHH : HEq M M := HEq.refl M
  refine cocycleEquation_congr hexp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullback_obj_congr rfl (HEq.rfl)
      (heq_of_eq (dmModulePullback_obj_congr rfl HEq.rfl hHH))
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl L.lin.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl L.lin.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullbackComp_inv_app_heq rfl rfl HEq.rfl hHH
  · exact dmModulePullback_map_heq rfl (dmModulePullback_obj_congr rfl HEq.rfl hHH)
      (dmModulePullback_obj_congr rfl HEq.rfl hHH) (HEq.refl L.lin.inv)
  · exact dmModulePullbackComp_hom_app_heq rfl rfl HEq.rfl hHH
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl rfl HEq.rfl) hHH) _ _

end HodgeAtoms
