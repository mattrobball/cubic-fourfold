module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.action_realization
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.of_components
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.component_class
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.restricted_descent
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.weight_one

/-!
# The virtual class of a fixed obstruction theory on a stack with trivial action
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
local notation "Pt(" k ")" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "toPt(" k "," X ")" =>
  (StackOver.Hom.mk' (StackOver.toBase X) (fun _ _ => rfl) : StackOver.Hom X Pt(k))

open TauCeti.AlgebraicGeometry.Spaces in
/-- On a stack with trivial action, the sum over the components of the virtual classes of the
fixed obstruction theories is the componentwise class of the truncated fixed theory. -/
theorem componentwiseTruncatedVirtualClass_trivialAction {k : Type} [Field k] (r : ℕ)
    (L : FppfSliceStack (Spec (CommRingCat.of k))) (hL : IsSeparatedDMFiniteType (OnBase L))
    [Fintype (ConnectedComponents (StackPoints (OnBase L).X))]
    (C : RelativeDmCotangentPresentation (OnBase L).toBase)
    {K : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL.1 (trivialDmStackGroupAction Spl(k, r) L) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _))
    (W : SplitTorusWeightSummandsObjData r L hL.1 K desc)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL.1 (trivialDmStackGroupAction Spl(k, r) L) (W.summand 1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom hL.1 (trivialDmStackGroupAction Spl(k, r) L) d desc
      (W.split 1).i)
    (φ : W.summand 1 ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hL.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    (F : ConnectedComponents (StackPoints (OnBase L).X) →
      FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    (t : ∀ c, (trivialEquivariantDMStack (F c) (hF c) r).action.action ⟶
      (trivialEquivariantDMStack L hL r).action.action) :
    let i := fun c => coherentActionUnderlyingMap Tor(k, r) (F c)
      (trivialEquivariantDMStack (F c) (hF c) r).action L (trivialEquivariantDMStack L hL r).action (t c)
    (∀ c, IsStackConnectedComponentInclusion (i c).left c) →
    ∀ (proper : ∀ c, IsProperMorphismDMStacks (hF c) hL (i c))
      (cell : ∀ c, ((i c).left ≫ (OnBase L).toBase : (OnBase (F c)).X.toSchPseudofunctor ⟶
        Pt(k).X.toSchPseudofunctor) ≅ (OnBase (F c)).toBase ≫ 𝟙 _)
      (hB : SmoothAlgebraicStackOfDimension Pt(k) 0)
      (E : ∀ c, RelativePerfectObstructionTheory (OnBase (F c)).toBase (hF c).1 hPt(k)) (r₁ r₀ : _ → ℕ)
      (H : ∀ c, BehrendFantechiConeWitness (hF c) hB toPt(k, (OnBase (F c))) (E c) (r₁ c) (r₀ c))
      (κ : ∀ c, @Iso (DerivedCategory (DifferentialStackModules (OnBase (F c)).X)) _
        (DerivedCategory.Q.obj (E c).resolution)
        ((dmStackDerivedPullback (i c).left hL.1 (hF c).1).obj (W.summand 1))),
      (∀ c, (κ c).hom ≫ dmTruncatedPullback (i c).left hL.1 (hF c).1 φ ≫
          (DerivedCategory.TStructure.t.truncGE (-1)).map
            (RelativeDmCotangentDescent hL.1 (hF c).1 hPt(k) hPt(k) (OnBase L).toBase (OnBase (F c)).toBase
              (i c).left
              (𝟙 Pt(k).X.toSchPseudofunctor) (cell c) C (E c).presentation).val =
        (E c).morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) →
      ∀ (e : ∀ _ : ConnectedComponents (StackPoints (OnBase L).X), _)
        (he : ∀ c, IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) (F c) (F c)
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) (F c).val) (𝟙 _) (e c)),
      ComponentwiseTruncatedVirtualClass (trivialEquivariantDMStack L hL r) Spl(k, r)
        (splitTorusOverSpecIso k (ULift (Fin r))).inv
        (trivialDmStackGroupAction Spl(k, r) L) C φ d
        (∑ c, DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup (trivialEquivariantDMStack L hL r) j) _
          (equivariantChowPushforward (trivialEquivariantDMStack (F c) (hF c) r)
            (trivialEquivariantDMStack L hL r) (t c) (proper c) _
            (trivialEquivariantChowLift r (F c) (hF c) (he c) _
              (behrendFantechiVirtualClass (hF c) hB toPt(k, (OnBase (F c))) (E c) (H c))))) := by
  intro i hcomp proper cell hB E r₁ r₀ H κ hcompat e he
  let _ : Fintype (ConnectedComponents
      (StackPoints (trivialEquivariantDMStack L hL r).toStackOver.X)) :=
    inferInstanceAs (Fintype (ConnectedComponents (StackPoints (OnBase L).X)))
  have hsL := (trivialDmStackGroupAction_smul_eq_proj Spl(k, r) L).symm
  have hsF := fun c => (trivialDmStackGroupAction_smul_eq_proj Tor(k, r) (F c)).symm
  have descent := fun c => exists_restrictedTrivialDescent (F c) L (hF c).1 hL.1 (i c)
    (W.summand 1) d hsL (weightOne_descentIso_eq L hL.1 desc W d hd hsL) (hsF c)
  choose dz hdz hres using descent
  exact componentwiseTruncatedVirtualClass_of_components (trivialEquivariantDMStack L hL r)
    Spl(k, r) (splitTorusOverSpecIso k (ULift (Fin r))).inv (trivialDmStackGroupAction Spl(k, r) L) C φ d
    (fun c => trivialEquivariantDMStack (F c) (hF c) r) t hcomp proper
    (fun c => trivialDmStackGroupAction Tor(k, r) (F c))
    (fun c => trivialDmStackGroupAction_realizes Tor(k, r) (F c))
    (fun c => (E c).presentation) cell dz hres (fun c => 0 + (r₀ c : ℤ) - r₁ c) _
    (fun c => trivialAction_isTruncatedEquivariantVirtualClass (F c) (hF c) (he c) hB (E c) (H c) (κ c)
      _ (hcompat c) (dz c) (hsF c) (hdz c))

end HodgeAtoms
