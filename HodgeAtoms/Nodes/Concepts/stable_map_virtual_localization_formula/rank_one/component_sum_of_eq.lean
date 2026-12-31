module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_sum
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api

/-!
# The sum of the component contributions, for a given isogeny in coordinates
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The virtual class is the sum of the pushforwards of the absolute contributions of the components
of the fixed stack. The coordinate change followed by the isogeny is given up to equality. -/
theorem virtualClass_eq_sum_componentTerms_of_eq {k : Type} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (f : Spl(k, 1) ⟶ D.torus.val)
    (hf : (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).hom ≫ D.isogeny = f)
    (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    (hφ : D.theory.phi = φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (D.theory.presentation.cotangentObject D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    [Fintype (ConnectedComponents (StackPoints D.fixed.toStackOver.X))]
    (F : ConnectedComponents (StackPoints D.fixed.toStackOver.X) →
      FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    [∀ c, ConnectedSpace (StackPoints (OnBase (F c)).X)]
    (t : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.fixed.action.action)
    (a : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.ambient.action.action)
    (ha : ∀ c, Nonempty (t c ≫ D.equivariantInclusion ≅ a c))
    (hcomp : ∀ c, IsStackConnectedComponentInclusion (D.mapToFixed (F c) (hF c) (t c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (hF c) D.fixed.isDM (D.mapToFixed (F c) (hF c) (t c)))
    (hq : ∀ c, IsProperMorphismDMStacks (hF c) D.ambient.isDM (D.mapToAmbient (F c) (hF c) (a c)))
    (desc : ∀ c, D.DescentOn (F c) (hF c) (a c))
    (hdesc : ∀ c, IsRestrictedActionGroupoidIso (F := (OnBase (F c)).X) (X := D.space.toStackOver.X)
      (D.mapToAmbient (F c) (hF c) (a c)).left (schemeStackMap f.hom.hom.left)
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
      (actFst (G := (Spl(k, 1)).X) (OnBase (F c)).toBase)
      (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
      (groupSchemeActionProjectionPseudofunctor (Spl(k, 1)).X (OnBase (F c)))
      (trivialDmStackGroupAction Spl(k, 1) (F c)).smul D.space.isDM.1 (hF c).1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase (F c)) (hF c).1)
      D.theory.E D.theory.descent.descentIso (desc c).descentIso)
    (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (F c) (hF c) 1))
    (hx : ∀ c, AbsoluteRestrictedVirtualLocalizationTerm 1 (F c) (hF c) D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (D.mapToAmbient (F c) (hF c) (a c)) D.theory.presentation φ (desc c)
      (trivialEquivariantDMStack (F c) (hF c) 1) (x c))
    (z : (equivariantChowTotalModule D.ambient : Type _))
    (hz : ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
      D.theory.presentation D.theory.phi D.theory.descent z) :
    LocalizedEquivariantChow.tmul D.ambient 1 z =
      ∑ c, localizedEquivariantChowPushforward (trivialEquivariantDMStack (F c) (hF c) 1)
        D.ambient (a c) (hq c) (x c) := by
  have hiso : D.coordinateIsogeny = schemeStackMap f.hom.hom.left := by
    rw [TorusObstructionFixedData.coordinateIsogeny_eq, hf]
  generalize schemeStackMap f.hom.hom.left = q at hiso hdesc
  subst hiso
  exact virtualClass_eq_sum_componentTerms R φ ((D.isFullArrow_iff φ).mpr hφ) F hF t a ha hcomp hp hq desc hdesc x hx z hz

end HodgeAtoms
