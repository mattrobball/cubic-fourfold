module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.unit_naturality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restriction_hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.arrow_sum
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.comp
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable
    {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H]
    {X F : StackOver S}
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (a : DmStackGroupAction (G := H) X.X X.toBase)
    (b : DmStackGroupAction (G := G) F.X F.toBase)
    (hXG : IsDeligneMumford (groupSchemeActionProduct H X).X)
    (hFG : IsDeligneMumford (groupSchemeActionProduct G F).X)
    (hXT : IsDeligneMumford (tripDom (G := H) X.toBase))
    (hFT : IsDeligneMumford (tripDom (G := G) F.toBase))
    (i : StackInGroupoids.Hom F.X X.X)
    (coord : StackInGroupoids.Hom (schemeStack G.left) (schemeStack H.left))

set_option quotPrecheck false
local notation "DX(" K ")" => EquivariantActionGroupoidDescent S H hX a K hXG
  (smallEtaleHasDerivedCategory _) hXT (smallEtaleHasDerivedCategory _)
local notation "DF(" K ")" => EquivariantActionGroupoidDescent S G hF b K hFG
  (smallEtaleHasDerivedCategory _) hFT (smallEtaleHasDerivedCategory _)
local notation "Res(" K ", " d ", " e ")" =>
  IsRestrictedActionGroupoidIso i coord (actFst (G := H) X.toBase) (actFst (G := G) F.toBase)
    (groupSchemeActionProjectionPseudofunctor H X) a.smul
    (groupSchemeActionProjectionPseudofunctor G F) b.smul hX hF hXG hFG K
    (EquivariantActionGroupoidDescent.descentIso d) (EquivariantActionGroupoidDescent.descentIso e)

/-- Transport a decomposition of an equivariant arrow along a restriction and an equivariant
comparison of the restricted object, when the moving summand maps to zero. -/
theorem dmEquivariantStageSummand
    (rigid : ∀ α β : Cell((groupSchemeActionProduct G F).X, X.X; b.smul.vcomp i, b.smul.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b.unitMap β → α = β)
    {E A B L : DerivedCategory (DifferentialStackModules X.X)}
    {D M : DerivedCategory (DifferentialStackModules F.X)}
    (d : DX(E)) (dA : DX(A)) (dB : DX(B))
    (v : A ⟶ E) (w : B ⟶ E) (s : IsIso (biprod.desc v w))
    (hv : IsEquivariantDerivedHom hX a dA d v) (hw : IsEquivariantDerivedHom hX a dB d w)
    (dD : DF(D)) (ψ : D ⟶ M)
    {φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L}
    {χ : A ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L}
    (hi : χ = v ≫ φ) (hj : w ≫ φ = 0) :
    let P := @dmStackDerivedPullback X.X F.X i hX hF (smallEtaleHasDerivedCategory _)
      (smallEtaleHasDerivedCategory _)
    ∀ (u : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P.obj L) ⟶ M)
      (dA' : DF(P.obj A)), Res(A, dA, dA') →
    (∃ d' : DF(P.obj E), Res(E, d, d')) →
    (∃ dB' : DF(P.obj B), Res(B, dB, dB')) →
    (∃ κ : P.obj E ≅ D, κ.hom ≫ ψ = dmTruncatedPullback i hX hF φ ≫ u ∧
      ∀ e : DF(P.obj E), Res(E, d, e) → IsEquivariantDerivedHom hF b e dD κ.hom) →
    ∃ (dB' : DF(P.obj B)) (_ : Res(B, dB, dB')) (v' : P.obj A ⟶ D) (w' : P.obj B ⟶ D),
      IsEquivariantDerivedHom hF b dA' dD v' ∧ IsEquivariantDerivedHom hF b dB' dD w' ∧
      IsIso (biprod.desc v' w') ∧ v' ≫ ψ = dmTruncatedPullback i hX hF χ ≫ u ∧ w' ≫ ψ = 0 := by
  intro P u dA' hA he hb hk
  obtain ⟨d', hd'⟩ := he
  obtain ⟨dB', hB⟩ := hb
  obtain ⟨κ, hκ, hδ⟩ := hk
  have r := hδ d' hd'
  have r₁ := isEquivariantDerivedHom_restriction hX hF a b hXG hFG hXT hFT i coord rigid
    dA d v hv dA' d' hA hd'
  have r₂ := isEquivariantDerivedHom_restriction hX hF a b hXG hFG hXT hFT i coord rigid
    dB d w hw dB' d' hB hd'
  exact ⟨dB', hB, P.map v ≫ κ.hom, P.map w ≫ κ.hom, isEquivariantDerivedHom_comp hF b r₁ r,
    isEquivariantDerivedHom_comp hF b r₂ r, dmStageSummand i hX hF v w s κ ψ hi hj hκ⟩

end HodgeAtoms
