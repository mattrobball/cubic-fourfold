module
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRestrictedNaturalAssembly.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativePostcompositionDescent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMarkedSquareAssembly.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.FinEnum.Option
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
public import Std.Sat.CNF.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "OnBase" Z:max => StackOver.ofSlice (Z).val (Z).property.1 (Z).property.2

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- In relative stable-map theory data, the structure map of the moduli stack is `g` followed by
the base structure map `D.b`. -/
theorem stableMapRelativePOT_structure_eq
    {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y] (baseDim : ℤ)
    (M : StackOver S) {B C U : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom M.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp g) (ρ.vcomp q))
    (L : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop)
    (D : StableMapRelativePOTData y baseDim M g q π ρ eComm L) :
    M.toBase = g.vcomp D.b :=
  (hom_schemeStack_eq_of_iso (Classical.choice D.valid.2.2.1)).symm

/-- First part: on the actual universal stable-map family, the full absolute fiber arrow admits a
postcomposition-equivariant two-term bundle presentation on the DM stack.
Second part: for every homomorphism `ρ` from a coordinate split torus to `T`, the stack of stable
maps with the restricted action has an equivariant perfect obstruction theory with bundles of
constant ranks that is the natural one: absolutely, and after descent to every mixed space, where
it is the stable-map theory of the associated bundle (`IsNaturalStableMapObstructionTheory`). -/
@[blueprint "stable_map_absolute_equivariant_perfect_obstruction_theory"]
theorem stableMapAbsoluteEquivariantPOT
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))) :
    (stableMapUniversalSquareWith Y n β (some (fun {B C} g q =>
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
              A.cotangentObject D.hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF)))) ∧
    ∀ (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T),
      let S := Spec (CommRingCat.of ℂ)
      let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
      let hT' : IsSplitTorusOver T' :=
        ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T hT n β ρ
      let M := X.toStackOver
      let act' : DmStackGroupAction (G := T'.X) M.X M.toBase :=
        (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hbase := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T' base
        (schemeStack_isDeligneMumford S)).isAlgebraicStack
      ∃ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
        (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act' actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hbase hGX hGS
          (inferInstance : Flat T'.X.hom))
        (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ ∧
          IsNaturalStableMapObstructionTheory Y T hT ρ n β E := by
  refine ⟨?_, fun r ρ => stableMapRestrictedNaturalAssembly Y T hT r ρ n β⟩
  have h := stableMapMarkedSquareAssembly Y T hT n β act hS (fun _ _ _ => True)
    (stableMapRelativePostcompositionDescent Y T hT n β act hS)
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ h
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hb, hall⟩ := hex
  refine ⟨D, hb, ?_⟩
  intro hf pF trans
  obtain ⟨abs, a, ha, m, E, marked, j, hj, _⟩ := hall hf pF trans
  exact ⟨abs, a, ha, m, E, marked, j, hj⟩

end HodgeAtoms
