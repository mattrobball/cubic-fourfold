module

public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent.truncated.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.of_cells.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariant_pull
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.one_component
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.quotient_partition
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.of_components
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The class of an absolute obstruction theory from the classes on the components
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Pt(" k ")" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "inc(" Z "," X "," a ")" => coherentActionUnderlyingMap
  (TauCeti.SplitTorus.groupScheme _ (ULift.{0} (Fin _))) (EquivariantDMStack.stack Z)
  (EquivariantDMStack.action Z) (EquivariantDMStack.stack X) (EquivariantDMStack.action X) a

/-- The equivariant virtual class of a mixed family which descends an equivariant obstruction theory is
the componentwise class of the truncated obstruction arrow. -/
theorem componentwiseTruncatedVirtualClass_phi {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    ∀ (act : DmStackGroupAction (G := Tor(k, r).X) X.toStackOver.X X.toStackOver.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := Tor(k, r).X) Pt(k).X Pt(k).toBase)
      (m : EquivariantDmStackMorphism X.toStackOver.X Pt(k).X X.toStackOver.toBase Pt(k).toBase X.toStackOver.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Pt(k)) m X.isDM.1 hPt(k)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) Pt(k)
          (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack
        (inferInstance : Flat Tor(k, r).X.hom))
      (r₁ r₀ : ℕ) {v : ℤ} (hv : v = 0 + (r₀ : ℤ) - r₁)
      (A : EdidinGrahamCompatibleObstructionTheories
        (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) X.stack X.action))
        (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A →
      ∀ z : EquivariantChowGroup X v, HEq z (tequivariantVirtualFundamentalClass hv A H) →
        ComponentwiseTruncatedVirtualClass X Tor(k, r) (𝟙 Tor(k, r)) act E.underlying.presentation E.phi
          E.sourceDescent (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v z) := by
  intro act hact actS m E r₁ r₀ v hv A H hdesc z hz
  have : Finite (ConnectedComponents (StackPoints X.toStackOver.X)) :=
    finite_connectedComponents_of_finiteTypeStack X.toStackOver X.isDM.2.2
  let _ : Fintype (ConnectedComponents (StackPoints X.toStackOver.X)) := Fintype.ofFinite _
  have trunc := isTruncatedMixedObstructionDescent_of_absolute X act actS m E A hdesc
  -- the components, with the restricted action
  choose Z a hinc proper az haz hmor using exists_equivariantComponent_strict X act hact
  let em := fun c => (hmor c).some
  let CZ : ∀ c, RelativeDmCotangentPresentation (Z c).toStackOver.toBase := fun c =>
    RelativeDmCotangentPresentation.ofSmoothAtlas (Z c).isDM.1 hPt(k)
      (Classical.choice hPt(k).nonempty_smoothAtlas)
  let cell : ∀ c, (inc(Z c, X, a c).left ≫ X.toStackOver.toBase :
      (Z c).toStackOver.X.toSchPseudofunctor ⟶ Pt(k).X.toSchPseudofunctor) ≅
        (Z c).toStackOver.toBase ≫ 𝟙 _ := fun c =>
    eqToIso (Over.w inc(Z c, X, a c)) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor (Z c).toStackOver.toBase).symm
  -- the restricted descent
  have descent := fun c => equivariantMorphism_pullbackDescent (C := (Z c).toStackOver)
    (M := X.toStackOver) (em c) (Z c).isDM.1 X.isDM.1
    (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (Z c).toStackOver (Z c).isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) (Z c).toStackOver (Z c).isDM.1)
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
    E.E E.sourceDescent
  choose d hd using descent
  have hcoord : ∀ ρ : Tor(k, r) ⟶ Tor(k, r), ρ = 𝟙 Tor(k, r) →
      ∀ {P : StackInGroupoids} (f : StackInGroupoids.Hom P (schemeStack (Grp.X Tor(k, r)).left)),
        f.vcomp (schemeStackMap ρ.hom.hom.left) = f := by
    intro ρ hρ P f
    have h : ρ.hom.hom.left = 𝟙 _ := by
      subst hρ
      rfl
    rw [h, schemeStackMap_id_eq]
    exact Category.comp_id (obj := StackInGroupoids.{0}) f
  -- the class on each component
  have classes := fun c => exists_restrictedTruncatedVirtualClass (Z c) X (a c)
    (isStackConnectedComponentInclusion_open (hinc c)) act (az c) (haz c) (em c)
    E.underlying.presentation (CZ c) (cell c) E.phi E.sourceDescent (d c) (hd c) hv A H trunc z hz
  choose y hy hres using classes
  have hsum := equivariantChow_eq_sum_components X Z a hinc proper v z y fun b c hb hi =>
    hres c b hb _ (b.mixedMap_eq (Z c) X (a c)).symm hi
  have htotal := (congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) v) hsum).trans
    (map_sum _ _ _)
  rw [htotal]
  exact componentwiseTruncatedVirtualClass_of_components X Tor(k, r) (𝟙 Tor(k, r)) act
    E.underlying.presentation E.phi E.sourceDescent Z a hinc proper az haz CZ cell d
    (fun c => isRestrictedActionGroupoidIso_of_eq (em c).onProduct
      ((em c).onProduct_fst.trans (hcoord _ rfl _).symm) _ _ (hd c))
    (fun _ => v) y hy

end HodgeAtoms
