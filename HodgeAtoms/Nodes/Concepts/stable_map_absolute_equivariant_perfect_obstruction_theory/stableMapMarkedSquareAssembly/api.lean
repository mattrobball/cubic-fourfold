module
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariantRelativeArrows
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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteSquareMarkedInclusion

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Complete the equivariant relative arrows to an absolute marked theory and retain any property detected by the equivariance of the relative projection. -/
theorem stableMapMarkedSquareAssembly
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
    stableMapUniversalSquareWith Y n β (some (fun {_B C} g q =>
      letI := degreeStableMapProperty_isClosed Y n β
      let U := StackInGroupoids.twoFiberProduct g q
      let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
        TauCeti.Stack.twoFiberProduct.fst g q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd g q
      ∃ D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          (stableMapDMRealization Y n β) g q π ρ
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        ∀ (hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b)
          (pF : RelativeDmCotangentPresentation (stableMapDMRealization Y n β).toBase)
          (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
            D.pot.presentation (hf ▸ pF)),
          let S := Spec (CommRingCat.of ℂ)
          let M := stableMapDMRealization Y n β
          let base : StackOver S := ⟨schemeStack S, Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor⟩
          let hGX := groupSchemeActionProduct_isDeligneMumford T M D.hM
          let hGY := (groupSchemeActionProduct_isDeligneMumford T base
            (schemeStack_isDeligneMumford S)).isAlgebraicStack
          let transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
              (eqn : f = f') (A : RelativeDmCotangentPresentation f) :
              (eqn ▸ A : RelativeDmCotangentPresentation f').cotangentObject D.hM hS =
                A.cotangentObject D.hM hS := by cases eqn; rfl
          ∃ (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot pF trans)
            (baseAction : DmStackGroupAction (G := T.X) base.X base.toBase)
            (_trivial : (baseAction.smul : (groupSchemeActionProduct T.X base).X.toSchPseudofunctor ⟶
              base.X.toSchPseudofunctor) = groupSchemeActionProjectionPseudofunctor T.X base)
            (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase
              act.descendedAction baseAction)
            (pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m D.hM hS hGX hGY
              (inferInstance : Flat T.X.hom))
            (marked : pot.underlying.presentation = pF)
            (j : pot.E ≅ abs.homotopyFiber.fiber),
            pot.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
              A.cotangentObject D.hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF) ∧
            Q baseAction m pot)) := by
  unfold stableMapRelativeEquivariantInputs at hin
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ hin
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hb, h⟩ := hex
  refine ⟨D, hb, ?_⟩
  intro hf pF trans S M base hGX hGY transport
  obtain ⟨a, ha, m, hT₃, dE, dL, hφ, hr, test⟩ := h hf pF trans
  obtain ⟨abs, pot, marked, j, hj, hi⟩ :=
    stableMapAbsoluteSquareMarkedInclusion Y T hT n β act g D.b hf D.hM D.hB hS D.pot pF
      trans D.hB_dim a m hGX hGY (transport hf pF) hT₃ dE dL hφ hr
  exact ⟨abs, a, ha, m, pot, marked, j, hj, test abs pot marked j hj hi⟩

end HodgeAtoms
