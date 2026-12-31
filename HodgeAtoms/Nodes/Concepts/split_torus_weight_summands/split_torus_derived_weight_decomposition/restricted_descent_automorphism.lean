module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_summand
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.automorphism
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

/-!
# Restricted descents on a stack with trivial action and on a stack over it

Let a torus act trivially on `L` and `F`. If the descents of the restrictions of a complex on `X` to
`L` and to `F` are both restrictions of one descent on `X`, then the descent automorphism on `F` is
the pullback of the one on `L`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Desc(" k "," r "," Y "," hY "," K ")" =>
  EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor(k, r)).X hY
    (trivialDmStackGroupAction Tor(k, r) Y) K
    (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- If the descents on `L` and on `F` are restrictions of one descent on a separated stack `X`, the
descent automorphism on `F` is the pullback of the one on `L`. -/
theorem trivialActionDescentAut_of_restricted {k : Type} [Field k] {r : ℕ}
    {F L : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsDeligneMumford (OnBase F).X) (hL : IsDeligneMumford (OnBase L).X)
    (X : StackOver (Spec (CommRingCat.of k))) (hX : IsDeligneMumford X.X)
    (hXs : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {TX V : StackInGroupoids.{0}} (hTX : IsDeligneMumford TX) (g : StackInGroupoids.Hom TX V)
    (p act : StackInGroupoids.Hom TX X.X)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X TX)
      (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, X.X;
        m₁.vcomp p, m₂.vcomp p)),
      ∃ s : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s p = b)
    (coord : StackInGroupoids.Hom (schemeStack (Tor(k, r)).X.left) V)
    (j : StackOver.Hom (OnBase F) (OnBase L)) (i : StackInGroupoids.Hom (OnBase L).X X.X)
    (m : StackInGroupoids.Hom (OnBase F).X X.X) (c : Cell((OnBase F).X, X.X; j.left.vcomp i, m))
    {K : DerivedCategory (DifferentialStackModules X.X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback act hX hTX).obj K}
    (descL : Desc(k, r, L, hL, (dmStackDerivedPullback i hX hL).obj K))
    (descF : Desc(k, r, F, hF, (dmStackDerivedPullback m hX hF).obj K))
    (hdL : IsRestrictedActionGroupoidIso (F := (OnBase L).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase L)).X)
      (TX := TX) i coord g
      (actFst (G := (Tor(k, r)).X) (OnBase L).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase L))
      (trivialDmStackGroupAction Tor(k, r) L).smul hX hL hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase L) hL) K δ descL.descentIso)
    (hdF : IsRestrictedActionGroupoidIso (F := (OnBase F).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X)
      (TX := TX) m coord g
      (actFst (G := (Tor(k, r)).X) (OnBase F).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F))
      (trivialDmStackGroupAction Tor(k, r) F).smul hX hF hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF) K δ descF.descentIso) :
    (trivialActionDescentAut r F hF _ descF).hom ≫
        (trivialActionDescentPullback r F hF).map
          (restrictionComparison j.left i m c hX hL hF K).hom =
      (trivialActionDescentPullback r F hF).map
          (restrictionComparison j.left i m c hX hL hF K).hom ≫
        (torusProductSquareIso r F L hF hL j).hom.app _ ≫
          (dmStackDerivedPullback (groupSchemeActionProductMap (Tor(k, r)).X j).left
            (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase L) hL)
            (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF)).map
              (trivialActionDescentAut r L hL _ descL).hom ≫
          (torusProductSquareIso r F L hF hL j).inv.app _ := by
  let T := Tor(k, r)
  let hTL := groupSchemeActionProduct_isDeligneMumford T (OnBase L) hL
  let hTF := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF
  let actL := trivialDmStackGroupAction T L
  let actF := trivialDmStackGroupAction T F
  have EL := trivialDmStackGroupAction_smul_eq_proj T L
  have EF := trivialDmStackGroupAction_smul_eq_proj T F
  let b := actionProductProjectionCell (F := F) (X := L) T j
  have h := IsRestrictedActionGroupoidIso.automorphism_eq_pullback_of_eq j.left i m c
    (groupSchemeActionProductMap T.X j).left EL EF
    (groupSchemeActionProductMap_projections T.X j).1 b (unitProductSquareCell T j)
    actL.unitMap_snd actL.one_smul actF.unitMap_snd actF.one_smul lift
    (fun α β h => torus_cell_eq_of_unit actF hX hXs α β h) hX hL hF hTX hTL hTF hdL hdF
    (descL.mapIso_unit hL actL) (descF.mapIso_unit hF actF)
    (trivialActionDescentAut r L hL _ descL) (trivialActionDescentAut_def r L hL _ descL)
    (trivialActionDescentAut r F hF _ descF) (trivialActionDescentAut_def r F hF _ descF)
    (torusProductSquareIso r F L hF hL j) (torusProductSquareIso_def r F L hF hL j)
  with_reducible refine Eq.trans ?_ (h.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

end HodgeAtoms
