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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.post_source
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.invariant_cotangent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.faces
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem trivialDmActionOfSliceBase {S : Scheme.{0}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S))
    (b : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X (schemeStack S))
    (e : b = (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase) :
    ∃ a : DmStackGroupAction (G := T.X) (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X b,
      a.smul = groupSchemeActionProjectionPseudofunctor T.X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, b⟩ := by
  subst b
  exact ⟨trivialDmStackGroupAction T Y, trivialDmStackGroupAction_smul_eq_proj T Y⟩

/-- The postcomposition action gives compatible descents on the relative obstruction complex and relative cotangent complex, equivariant for the obstruction arrow and the cotangent change of base. -/
theorem stableMapRelativeEquivariantInputs_of_equivariantTarget
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (ha : stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
      let M := stableMapDMRealization Y n β
      let U := twoFibreProductStack p q
      let π := TauCeti.Stack.twoFiberProduct.fst p q
      ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q)
          Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        ∃ (R : StackInGroupoids.Hom M.X B)
          (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p R)
          (hp : act.descendedAction.smul.vcomp R = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp R)
          (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p R q ψ act.descendedAction hp)
          (b : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)),
          Nonempty (EquivariantDmStackMorphism U (schemeStack Y.scheme)
            (π.vcomp M.toBase) (schemeStackMap Y.structureMap) D.F K.action b))))
    : stableMapRelativeEquivariantInputs Y T hT n β act hS (fun _ _ _ => True) := by
  unfold stableMapRelativeEquivariantInputs
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_
    ha
  intro hBG hBS hCG hCS g q hg hq hex
  obtain ⟨D, hb, p, ψ, hi, K, y, ⟨mF⟩⟩ := hex
  refine ⟨D, hb, ?_⟩
  intro hf pF trans S M base hGX hGY transport
  let B := StackOver.ofSlice (prestableCurveStack n S) hBG hBS
  have eb : D.b = B.toBase := eq_of_heq hb
  obtain ⟨b, hb'⟩ := trivialDmActionOfSliceBase T
    ⟨prestableCurveStack n S, hBG, hBS⟩ D.b eb
  let B' : StackOver S := ⟨B.X, D.b⟩
  have hGB : IsAlgebraicStack (groupSchemeActionProduct T.X B').X :=
    twoFibreProduct_isAlgebraicStack (schemeOverStack T.X).toBase D.b
      (schemeStack_isDeligneMumford T.X.left).isAlgebraicStack hS D.hB
  have ht : IsDeligneMumford (tripDom (G := T.X) M.toBase) :=
    dmStackFibreProduct_isDeligneMumford (gSqToS (G := T.X)) M.toBase
      (gSq_isDeligneMumford T) (schemeStack_isDeligneMumford S) D.hM
  obtain ⟨s, hs, m, r, P, P', dL, _, he, hc⟩ :=
    equivariantCotangentForInvariant (X := M) (B := B') g p act.descendedAction b hb'
      ψ hf hi D.hM D.hB hS hGX hGB hGY inferInstance ht D.pot.presentation
  have hm := cotangentInvariantFaces (X := M) (B := B') r D.hM D.hB hGX hGB P P'
    inferInstance hb' hi ht ψ D.pot.presentation dL he
  refine ⟨s, hs, m, ?_⟩
  unfold equivariantRelativeArrows
  suffices hE : ∃ dE : EquivariantActionGroupoidDescent S T.X D.hM act.descendedAction
      (DerivedCategory.Q.obj D.pot.resolution) hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom D.hM act.descendedAction dE dL D.pot.morphism by
    obtain ⟨dE, hφ⟩ := hE
    exact ⟨ht, dE, dL, hφ, fun F' => hc pF F' (transport hf pF) trans.chartComparison,
      fun _ _ _ _ _ _ => trivial⟩
  have hqb : q.vcomp D.b = D.h := hom_schemeStack_eq_of_iso (Classical.choice D.valid.2.1)
  obtain ⟨t, ht'⟩ := trivialDmActionOfSliceBase T
    ⟨(universalPrestableCurve n).over S, hCG, hCS⟩ D.h
    (hqb.symm.trans ((congrArg (fun i => q.vcomp i) eb).trans hq))
  have source := stableMapPostcompositionSource (M := M) T K D r t ht' mF hGX hGB ht P' dL
  exact source hm

end HodgeAtoms
