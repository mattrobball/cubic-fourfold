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

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Action descent makes both maps into the relative cotangent object equivariant. Each marked absolute theory with an equivariant relative projection then satisfies Q. -/
def equivariantRelativeArrows
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    {B : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (h : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (hf : (stableMapDMRealization Y n β).toBase = g.vcomp h)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (rel : RelativePerfectObstructionTheory g hM hB)
    (pF : RelativeDmCotangentPresentation (stableMapDMRealization Y n β).toBase)
    (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF)) :
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let a := act.descendedAction
    ∀
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase a actS)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (_et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS)
      (_Q : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hG hGS
        (inferInstance : Flat T.X.hom) → Prop), Prop := by
  intro S M base a actS m hG hGS et Q
  exact
    ∃ (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (dE : EquivariantActionGroupoidDescent S T.X hM a (DerivedCategory.Q.obj rel.resolution)
        hG (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a
        (rel.presentation.cotangentObject hM hB) hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _)),
      IsEquivariantDerivedHom hM a dE dL rel.morphism ∧
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          dL (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS)) ∧
      ∀ (abs : StableMapAbsoluteObstructionTheory g h M.toBase hf hM hB hS rel pF trans)
        (pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hG hGS
          (inferInstance : Flat T.X.hom))
        (marked : pot.underlying.presentation = pF)
        (j : pot.E ≅ abs.homotopyFiber.fiber),
        pot.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom et →
        IsEquivariantDerivedHom hM a pot.sourceDescent dE
          (j.hom ≫ abs.homotopyFiber.inclusion) → Q pot

end HodgeAtoms
