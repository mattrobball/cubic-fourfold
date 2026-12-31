module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.low_degree_of_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.values
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_to_base

/-! # The square of the absolute theory

The stack of stable maps of degree `β` to a smooth projective complex variety, with the curves and
the target map on the universal curve, and the low degree conditions on the obstruction complex. All
stacks of curves are described as products over all schemes. -/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "pr₁[" M ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) M)
local notation "pr₂[" C ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) C)
local notation "after₂[" C ";" p "," q ";" h "]" => Pseudofunctor.StrongTrans.vcomp
  (F := StackInGroupoids.toSchPseudofunctor (twoFibreProductStack p q))
  (G := StackInGroupoids.toSchPseudofunctor C) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q) h

set_option cleanup.letToHave false in
/-- For the stack `M` of stable maps of degree `β` to `Y` there are the stack `B` of prestable
curves over `ℂ` and its universal curve `C`, given as products by `b`, `s` and `c`, `t`, the map
`p : M ⟶ B` of the family of curves `τ`, and the target map `F` with its values, such that the
obstruction complex of the square maps to the cotangent complex by an isomorphism on `H⁰` and an
epimorphism on `H⁻¹`. -/
theorem exists_absoluteSquare_lowDegree (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (hG : ∀ V : (Over S₀)ᵒᵖ, IsGroupoid ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨V⟩))
    (hS : (degreeStableMapProperty Y n β).fullsubcategory.IsStack (Scheme.fppfTopology.over S₀)) :
    let M := (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS).X
    ∃ (B C : StackInGroupoids.{0})
      (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (s : StackInGroupoids.Hom B (schemeStack S₀))
      (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (t : StackInGroupoids.Hom C (schemeStack S₀))
      (q : StackInGroupoids.Hom C B)
      (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
      (p : StackInGroupoids.Hom M B)
      (τ : ∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
      (hM : IsDeligneMumford M) (hU : IsDeligneMumford (twoFibreProductStack p q))
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
      (eF : Cell(twoFibreProductStack p q, schemeStack S₀;
        F.vcomp (schemeStackMap Y.structureMap), after₂[C; p, q; t]))
      (hρ : IsRepresentableWith (F := (twoFibreProductStack p q).toSchPseudofunctor)
        (G := C.toSchPseudofunctor) (fun _ _ _ => True) pr₂[C; p, q])
      (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q) (S := M) pr₁[M; p, q]),
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod' fib[t,T]).IsEquivalence) ∧
        Nonempty (Cell(C, schemeStack S₀; q ≫ s, t)) ∧
        Nonempty (Cell(M, schemeStack S₀; p ≫ s,
          (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS).toBase)) ∧
        IsRepresentableWith (HoldsViaSome @Flat) q ∧
        (∀ (x y : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck)
          (f : x ⟶ y),
          markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b)).map f) ≫ (τ y).hom =
            (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (degreeStableMapProperty Y n β)
              ((sliceExtensionTotalComparison
                (degreeStableMapProperty Y n β).fullsubcategory).map f))) ∧
        (∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
          (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
            (MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
        (∀ (x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck)
          (i : Fin n),
          yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
              (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
            yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
        (∀ (T : Scheme.{0})
          (A : M.toSchPseudofunctor.obj ⟨op T⟩)
          (x : C.toSchPseudofunctor.obj ⟨op T⟩) (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj x),
          (fib[F,⟨op T⟩].obj ⟨A, x, j⟩).down.as =
            yoneda.preimage ((fib[c,⟨op T⟩].obj x).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
                fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
              (show (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩
                from A).1.fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (show (sliceExtension
                  (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩ from A).1.base.hom) ∧
        IsNormalizedSchemeTraceFamily tr ∧
        StableMapObstructionComplexWith (U := twoFibreProductStack p q) Y.structureMap p q
          pr₁[M; p, q] pr₂[C; p, q] (twoFibreProductComm.{0, 1} p q)
          hM hU hB hC hρ t F eF system hc (fun condition => ∀ a a' aS, condition a a' aS)
          (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M]) 0).map φ) ∧
            Epi ((DerivedCategory.homologyFunctor (Mod[M]) (-1)).map φ)) := by
  -- Use one proof of closedness, so that all forms of the stack of stable maps agree as written.
  have hcl : hClosed = degreeStableMapProperty_isClosed Y n β := rfl
  subst hcl
  intro M
  have hY := cotangentObstructionComparisonTests Y n β
  rw [stableMapUniversalSquareWith_eq] at hY
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, hiM, hiB, hiC, -, -, -, -, -,
    hq, -, hComp⟩ := hY
  obtain ⟨-, -, -, -, -, iU, eAbs, eπ, ep, -, -, -, -, hCell, hTests⟩ := hComp
  let B := (StackOver.ofSlice (prestableCurveStack n S₀) hBG hBS).X
  let C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over S₀) hCG hCS).X
  -- Pass between the two names of the stack of stable maps in one step for each map.
  let p₁ : StackInGroupoids.Hom (StackOver.ofSlice _ hG hS).X B := p
  let p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B := p₁
  let q' : StackInGroupoids.Hom C B := q
  let eAbs₁ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0} p₁ q').comp catULift.{1} := eAbs
  let eAbs' : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0} p' q').comp catULift.{1} := eAbs₁
  have hTests' : cotangentObstructionComparisonOnTests Y n β p' q'
      (StackOver.ofSlice ((universalPrestableCurve.{0} n).over S₀) hCG hCS).toBase iU eAbs' := hTests
  obtain ⟨hM, hU, hB, hC, F, eF, hρ, tr, system, hc, hF, htr, hObs⟩ :=
    exists_stableMapObstructionComplexWith_of_tests Y n β p' q' _ iU eAbs' hTests'
  have hF' := fun {T : Scheme.{0}} (k : T ⟶ S₀) x =>
    onComparison_point_eq Y n β p' q' iU eAbs' F hF ⟨op (Over.mk k)⟩ x
  let F₁ : StackInGroupoids.Hom (twoFibreProductStack p₁ q') (schemeStack Y.scheme) := F
  have hF₁ : ∀ {T : Scheme.{0}} (k : T ⟶ S₀) x,
      (fib[F₁,⟨op T⟩].obj (show (TauCeti.Stack.twoFiberProduct.{1, 0} p₁ q').obj ⟨op T⟩ from
        fib[eAbs₁,⟨op T⟩].obj (fib[iU,⟨op (Over.mk k)⟩].obj x))).down.as =
        universalTargetCodomainPoint Y
          (fib[universalTargetMorphism Y n β,⟨op (Over.mk k)⟩].obj x) := fun k x => hF' k x
  obtain ⟨c, e, τ, hb, hc₁, h1, h2, h3, hv⟩ := exists_absoluteTarget_values Y n β
    (hClosed := degreeStableMapProperty_isClosed Y n β) p₀ mp hBG hiM hiB
    hiC p q b ib ip iq F₁
    (fun {T} k x => fib[eAbs,⟨op T⟩].obj (fib[iU,⟨op (Over.mk k)⟩].obj x))
    (fun {T} k x => hF₁ k x)
    (fun {T} k x => by
      obtain ⟨m, hm, hcell⟩ := hCell (Over.mk k) x
      exact ⟨m, ULiftHom.down.mapIso ((Cat.Hom.toNatIso (eπ ⟨op (Over.mk k)⟩)).app x),
        ULiftHom.down.mapIso ((Cat.Hom.toNatIso (ep ⟨op (Over.mk k)⟩)).app x), hm, hcell⟩)
  refine ⟨B, C, b, sliceToBase (prestableCurveStack n S₀), c,
    sliceToBase ((universalPrestableCurve.{0} n).over S₀), q, e, p, τ, ?_⟩
  exact ⟨hM, hU, hB, hC, F, eF, hρ, tr, system, hc, hb, hc₁,
    nonempty_comp_sliceToBase_iso hiC hiB _ q ⟨iq⟩, nonempty_comp_sliceToBase_iso hiM hiB p₀ p ⟨ip⟩,
    hq, h1, h2, h3, hv, htr, hObs⟩

end HodgeAtoms.Stack
