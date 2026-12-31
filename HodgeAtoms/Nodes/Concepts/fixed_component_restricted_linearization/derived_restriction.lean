module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_descent_restriction
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_pullback_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory smallEtaleHasDerivedCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}} {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

variable {H : Over S} [GrpObj H]

/-- Pullback of action-groupoid descent along a coherent system of squares. -/
theorem exists_restrictedDerivedDescent
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (actF : DmStackGroupAction (G := G) F toBaseF) (act : DmStackGroupAction (G := H) X toBase)
    (hDF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hDX : IsDeligneMumford (groupSchemeActionProduct H ⟨X, toBase⟩).X)
    (hTF : IsDeligneMumford (tripDom (G := G) toBaseF))
    (hTX : IsDeligneMumford (tripDom (G := H) toBase))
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
    (K : DerivedCategory (DifferentialStackModules X))
    (L : EquivariantActionGroupoidDescent S H hX act K hDX (smallEtaleHasDerivedCategory _)
      hTX (smallEtaleHasDerivedCategory _)) :
    ∃ L' : EquivariantActionGroupoidDescent S G hF actF
        ((dmStackDerivedPullback i hX hF).obj K) hDF (smallEtaleHasDerivedCategory _)
        hTF (smallEtaleHasDerivedCategory _),
      L'.descentIso = fixedObstructionDescentIso i h
        (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
        (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul
        before after hX hF hDX hDF K L.descentIso := by
  refine ⟨{ quasicoherent := ?_
            descentIso := fixedObstructionDescentIso i h
              (groupSchemeActionProjectionPseudofunctor H ⟨X, toBase⟩) act.smul
              (groupSchemeActionProjectionPseudofunctor G ⟨F, toBaseF⟩) actF.smul
              before after hX hF hDX hDF K L.descentIso
            faceDropAction := E₀₂
            descentCocycle := ?_
            descentUnit := ?_ }, rfl⟩
  · exact dmStackDerivedPullback_isDmSmallQcoh i hX hF K L.quasicoherent
  · have hc := L.descentCocycle
    dsimp only at hc ⊢
    rw [actionGroupoidCocycleIso_eq] at hc ⊢
    exact fixedObstructionDescentIso_cocycle i h _ _ _ _ before after hX hF hDX hDF
      hTF hTX hh c₀ c₁ c₂ H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ C.first C.second C.third K L.descentIso hc
  · have hu := L.descentUnit
    dsimp only at hu ⊢
    rw [actionGroupoidUnitIso_eq] at hu ⊢
    exact fixedObstructionDescentIso_unit i h _ _ _ _ before after hX hF hDX hDF
      cu Hp Ha Ep Ea C.unit K L.descentIso hu

end HodgeAtoms
