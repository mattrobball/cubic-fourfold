module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteTransitivity
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMarkedSquareAssembly.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_arrow.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Extract a marked absolute obstruction theory with a prescribed property detected by the relative projection on the same universal square. -/
theorem stableMapAbsoluteArrowWithProperty
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (Q : let S := Spec (CommRingCat.of ℂ)
         let M := stableMapDMRealization Y n β
         let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
         let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
         let hGX := groupSchemeActionProduct_isDeligneMumford T M hM
         let hGY := (groupSchemeActionProduct_isDeligneMumford T base
           (schemeStack_isDeligneMumford S)).isAlgebraicStack
         ∀ (a : DmStackGroupAction (G := T.X) base.X base.toBase)
           (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a),
           EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
             (inferInstance : Flat T.X.hom) → Prop)
    (hin : stableMapRelativeEquivariantInputs Y T hT n β act hS Q) :
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let hGX := groupSchemeActionProduct_isDeligneMumford T M hM
    let hGY := (groupSchemeActionProduct_isDeligneMumford T base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    ∃ (a : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : a.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
        (inferInstance : Flat T.X.hom)),
      IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM hS E.underlying ∧ Q a m E := by
  intro S M base hM hGX hGY
  let W := Σ a : DmStackGroupAction (G := T.X) base.X base.toBase,
    Σ m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a,
    Σ pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
      (inferInstance : Flat T.X.hom), PLift (a.smul = groupSchemeActionProjectionPseudofunctor T.X base ∧ Q a m pot)
  let E := fun w : W => w.2.2.1.underlying
  suffices hh : ∃ w : W, IsStableMapAbsoluteObstructionArrow Y n β (M := M) hM hS (E w) by
    obtain ⟨w, hw⟩ := hh
    exact ⟨w.1, w.2.2.2.down.1, w.2.1, w.2.2.1, hw, w.2.2.2.down.2⟩
  refine stableMapAbsoluteArrow_of_marking Y n β hM hS E ?_
  have ha := stableMapMarkedSquareAssembly Y T hT n β act hS Q hin
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ ha
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hb, hall⟩ := hex
  obtain ⟨hf, pF, ⟨trans⟩⟩ := stableMapAbsoluteTransitivity Y n β hS g q D hb
  obtain ⟨abs, a, htr, m, pot, marked, j, hj, hQ⟩ := hall hf pF trans
  exact ⟨D, hf, pF, trans, abs, ⟨a, m, pot, ⟨htr, hQ⟩⟩, marked, j, hb, hj⟩

end HodgeAtoms
