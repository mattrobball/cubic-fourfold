module

public import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.def.chow.trivial_equivariant_chow_lift_evaluation
import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.one_component

/-!
# The virtual class of a truncated obstruction arrow on one stack with trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Pt(" k ")" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "toPt(" k "," X ")" =>
  (StackOver.Hom.mk' (StackOver.toBase X) (fun _ _ => rfl) : StackOver.Hom X Pt(k))

/-- For a trivial torus action, the equivariant lift of the virtual class of an obstruction theory is a
virtual class of every truncated arrow with trivial descent which is the truncated arrow of the theory. -/
theorem trivialAction_isTruncatedEquivariantVirtualClass {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) desc)
    (hB : SmoothAlgebraicStackOfDimension Pt(k) 0)
    (E : RelativePerfectObstructionTheory (OnBase F).toBase hF.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hF hB toPt(k, (OnBase F)) E r₁ r₀)
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (κ : DerivedCategory.Q.obj E.resolution ≅ K)
    (ψ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (E.presentation.cotangentObject hF.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    (hψ : κ.hom ≫ ψ = E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor(k, r)).X
      hF.1 (trivialDmStackGroupAction Tor(k, r) F) K
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor(k, r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (h : groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F) =
      (trivialDmStackGroupAction Tor(k, r) F).smul)
    (hd : d.descentIso = (dmEtaleDerivedTwoMorphism hF.1
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF.1) (eqToIso h)).app K) :
    IsTruncatedEquivariantVirtualClass (trivialEquivariantDMStack F hF r)
      (trivialDmStackGroupAction Tor(k, r) F) E.presentation ψ d (0 + (r₀ : ℤ) - r₁)
      (trivialEquivariantChowLift r F hF hdesc _
        (behrendFantechiVirtualClass hF hB toPt(k, (OnBase F)) E H)) := by
  obtain ⟨A, HA, trunc, hclass⟩ := trivialAction_exists_truncatedFamily F hF hdesc hB E H κ ψ hψ d h hd
    (v := 0 + (r₀ : ℤ) - r₁) rfl
  exact isTruncatedEquivariantVirtualClass_of_family (trivialEquivariantDMStack F hF r)
    (trivialDmStackGroupAction Tor(k, r) F) E.presentation ψ d rfl A HA trunc _ hclass

end HodgeAtoms
