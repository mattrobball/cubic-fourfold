module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.module_restriction
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_naturality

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

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

variable {H : Over S} [GrpObj H]

/-- Pulling back each term of an equivariant cochain complex gives a system of
linearizations with equivariant differentials and the prescribed comparison in every degree. -/
theorem exists_restrictedCochainLinearization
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
    (K : CochainComplex (DifferentialStackModules X) ℤ)
    (L : ∀ n, DmStackModuleLinearization S H hX act hDX hTX (K.X n))
    (hd : ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩)
        hX hDX).map (K.d n (n + 1)) ≫ (L (n + 1)).lin.hom =
      (L n).lin.hom ≫ (dmModulePullback act.smul hX hDX).map (K.d n (n + 1))) :
    ∃ L' : ∀ n, DmStackModuleLinearization S G hF actF hDF hTF
        ((dmModulePullback i hX hF).obj (K.X n)),
      (∀ n, (L' n).lin = fixedModuleDescentIso i h
        (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
        hX hF hDX hDF (K.X n) (L n).lin) ∧
      ∀ n, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩)
          hF hDF).map ((dmModulePullback i hX hF).map (K.d n (n + 1))) ≫ (L' (n + 1)).lin.hom =
        (L' n).lin.hom ≫ (dmModulePullback actF.smul hF hDF).map
          ((dmModulePullback i hX hF).map (K.d n (n + 1))) := by
  have term := fun n => exists_restrictedModuleLinearization hF hX actF act hDF hDX hTF hTX
    hsmul i h hh before after cu c₀ c₁ c₂ C (K.X n) (L n)
  choose L' hL using term
  refine ⟨L', hL, fun n => ?_⟩
  rw [hL, hL]
  exact fixedModuleDescentIso_naturality i h
    (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
    (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul before after
    hX hF hDX hDF (K.d n (n + 1)) (L n).lin (L (n + 1)).lin (hd n)

end HodgeAtoms
