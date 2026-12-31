module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.unit_naturality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.restricted_natural
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Pullback of an equivariant map is equivariant for restricted descents whenever the action cells
are determined by their value along the unit. -/
theorem isEquivariantDerivedHom_restriction
    {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]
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
    (rigid : ∀ α β : Cell((groupSchemeActionProduct G F).X, X.X; b.smul.vcomp i, b.smul.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b.unitMap β → α = β)
    {K L : DerivedCategory (DifferentialStackModules X.X)}
    (d : EquivariantActionGroupoidDescent S H hX a K hXG (smallEtaleHasDerivedCategory _)
      hXT (smallEtaleHasDerivedCategory _))
    (e : EquivariantActionGroupoidDescent S H hX a L hXG (smallEtaleHasDerivedCategory _)
      hXT (smallEtaleHasDerivedCategory _))
    (f : K ⟶ L) (hf : IsEquivariantDerivedHom hX a d e f) :
    let P := @dmStackDerivedPullback X.X F.X i hX hF (smallEtaleHasDerivedCategory _)
      (smallEtaleHasDerivedCategory _)
    ∀ (d' : EquivariantActionGroupoidDescent S G hF b (P.obj K) hFG (smallEtaleHasDerivedCategory _)
      hFT (smallEtaleHasDerivedCategory _))
      (e' : EquivariantActionGroupoidDescent S G hF b (P.obj L) hFG (smallEtaleHasDerivedCategory _)
      hFT (smallEtaleHasDerivedCategory _)),
      IsRestrictedActionGroupoidIso i coord (actFst (G := H) X.toBase) (actFst (G := G) F.toBase)
        (groupSchemeActionProjectionPseudofunctor H X) a.smul
        (groupSchemeActionProjectionPseudofunctor G F) b.smul hX hF hXG hFG K d.descentIso d'.descentIso →
      IsRestrictedActionGroupoidIso i coord (actFst (G := H) X.toBase) (actFst (G := G) F.toBase)
        (groupSchemeActionProjectionPseudofunctor H X) a.smul
        (groupSchemeActionProjectionPseudofunctor G F) b.smul hX hF hXG hFG L e.descentIso e'.descentIso →
      IsEquivariantDerivedHom hF b d' e' (P.map f) := by
  intro P d' e' h₁ h₂
  exact (isEquivariantDerivedHom_iff hF b d' e' (P.map f)).mpr
    (IsRestrictedActionGroupoidIso.natural_of_unit
      (fun m n eq c => exists_twoFibreProductCell (groupToBase (G := H)) X.toBase m n eq c)
      b.one_smul rigid h₁ h₂ f ((isEquivariantDerivedHom_iff hX a d e f).mp hf)
      (EquivariantActionGroupoidDescent.unit_naturality hF b d' e' (P.map f)))
end HodgeAtoms
