module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.unit_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.cocycle_restriction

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

/-- A linearization on the target of a coherent map of action groupoids, with the trivial action on
the source, descends to a linearization of the pull-back of the module. -/
theorem exists_restrictedModuleLinearization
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
    ∃ L' : DmStackModuleLinearization S G hF actF hDF hTF ((dmModulePullback i hX hF).obj M),
      L'.lin = fixedModuleDescentIso i h (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
        act.smul (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
        hX hF hDX hDF M L.lin := by
  exact ⟨⟨_, restrictedUnitLaw_of_linearization hF hX actF act hDF hDX hTF hTX hsmul i h hh
    before after cu c₀ c₁ c₂ C M L,
    restrictedCocycleLaw_of_linearization hF hX actF act hDF hDX hTF hTX hsmul i h hh
    before after cu c₀ c₁ c₂ C M L⟩, rfl⟩

end HodgeAtoms
