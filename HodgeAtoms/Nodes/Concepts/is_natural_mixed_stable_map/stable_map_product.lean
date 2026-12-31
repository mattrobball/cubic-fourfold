module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_frame_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_connected
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.AlgebraicGeometry.Group.Cartier

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A product of a stable map component with a scheme admits natural
comparison of pointwise isomorphic maps to a separated DM target. -/
theorem iso_of_pointwise_on_stableMap_product
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {Z : StackOver Base} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {P : StackInGroupoids.{0}} (U : Over Base)
    (p : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X)
    (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ (stableMapDMRealization Y n β).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) ≅ b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell (stableMapDMRealization Y n β).toBase (schemeStackMap U.hom) p b e)
    (f g : P.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (point : ∀ x, ∃ i : (map f).obj x ≅ (map g).obj x, i.hom.base = 𝟙 x.base) :
    Nonempty (f ≅ g) := by
  obtain ⟨pres⟩ := Y.projective.nonempty_presentation
  let N := pres.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (pres.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact pres.immersion_toBase)
  have : _root_.AlgebraicGeometry.IsClosedImmersion pres.immersion := pres.isClosedImmersion
  have : _root_.AlgebraicGeometry.IsClosedImmersion j.left := inferInstanceAs
    (_root_.AlgebraicGeometry.IsClosedImmersion (pres.immersion ≫ (standardProjectiveComparison N).inv))
  let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
  let := ComplexPoint.secondCountableTopology Y.over
  let Ttop := TopCat.of (ComplexPoint Y.over)
  let d : ℤ := ((Ttop.singularKronecker ℤ 2
    ((cochainModelComparison ℤ Ttop 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  have hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
  have hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
  by_cases hempty : d < 0 ∨ d = 0 ∧ n ≤ 2
  · have h := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} Y n β hG hS N j hempty).1
    have empty (x : P.toSchPseudofunctor.CoGrothendieck) : IsEmpty x.base := by
      let z := ((map p).obj x).fiber
      have he : z.1.base.left = x.base := z.2
      rw [← he]
      exact ⟨fun t => (h z.1.base ⟨t⟩).false z.1.fiber⟩
    choose i hi using point
    refine strongTransIso_of_mapIso f g (NatIso.ofComponents i ?_) hi
    intro x y m
    refine Hom.ext _ _ ?_ ?_
    · change m.base ≫ (i y).hom.base = (i x).hom.base ≫ m.base
      calc m.base ≫ (i y).hom.base
          = m.base ≫ 𝟙 y.base := by rw [hi y]
        _ = m.base := Category.comp_id m.base
        _ = 𝟙 x.base ≫ m.base := (Category.id_comp m.base).symm
        _ = (i x).hom.base ≫ m.base := by rw [hi x]
    · exact (empty_fiber_iso_and_subsingleton Z.X (empty x) _ _).2.elim _ _
  have hdeg : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hstable : 3 ≤ 3 * d.toNat + n := by omega
  obtain ⟨_, _, _, _, act, _, _, _, _, _, _, _, a, _, θ, hθ, _⟩ :=
    HilbertGraph.homologicalDegreeComponent_frameCase.{0} Y n β N j d.toNat hdeg hstable
  have := generalLinear_geometricallyConnected ℂ (3 * d.toNat + n - 1)
  haveI : Smooth (TauCeti.GeneralLinear.groupScheme ℂ (3 * d.toNat + n - 1)).X.hom :=
    TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero
      (TauCeti.GeneralLinear.groupScheme ℂ (3 * d.toNat + n - 1)).X

  exact iso_of_pointwise_on_quotient_product hDM hSep hG hS _ _ θ hθ U p b e sq f g point

end HodgeAtoms.Stack
