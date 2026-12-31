module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.values
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_to_base
public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary obstruction theory and its evaluation formula can be
chosen on the same marked family, retaining the universal comparison square. -/
theorem verticalOrdinaryValues (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hG : ∀ V : (Over SC)ᵒᵖ, IsGroupoid ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨V⟩))
    (hS : (degreeStableMapProperty Y n β).fullsubcategory.IsStack (Scheme.fppfTopology.over SC)) :
    let M := (stableMapDMRealization Y n β).X
    ∃ (D' : StackOver SC) (hD : SmoothAlgebraicStackOfDimension D' ((n : ℤ) - 3))
      (C : StackInGroupoids.{0}) (pO : StackOver.Hom (stableMapDMRealization Y n β) D')
      (q : St[C] ⟶ St[D'.X])
      (A₀ : StableMapRelativePOTData (U := twoFibreProductStack pO.left q)
        Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) pO.left q
        (TauCeti.Stack.twoFiberProduct.fst pO.left q) (TauCeti.Stack.twoFiberProduct.snd pO.left q)
        (twoFibreProductComm pO.left q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β pO.left q h F)),
      A₀.b = D'.toBase ∧
      (∀ P : ∀ {G E : StackInGroupoids.{0}},
        StackInGroupoids.Hom M G → StackInGroupoids.Hom E G → Prop,
        P pO.left q → stableMapUniversalSquareWith Y n β (some P)) ∧
      let B := D'.X
      let M₁ := (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS).X
      let p : StackInGroupoids.Hom M₁ B := pO.left
      let s := D'.toBase
      let t := A₀.h
      let F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme) := A₀.F
      ∃ (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[(CategoryStruct.comp (obj := SchPseudofunctor.{0})
            (X := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (Y := B.toSchPseudofunctor) (Z := markedCurveStack.{0} n) p b),⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence) ∧
        (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod' fib[t,T]).IsEquivalence) ∧
        Nonempty (Cell(C, schemeStack SC; q ≫ s, t)) ∧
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
          (A : M₁.toSchPseudofunctor.obj ⟨op T⟩)
          (x : C.toSchPseudofunctor.obj ⟨op T⟩) (j : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj x),
          (fib[F,⟨op T⟩].obj ⟨A, x, j⟩).down.as =
            yoneda.preimage ((fib[c,⟨op T⟩].obj x).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app x ≫
                fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
              (show (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩
                from A).1.fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (show (sliceExtension
                  (degreeStableMapProperty Y n β).fullsubcategory).obj ⟨op T⟩ from A).1.base.hom) := by
  intro M
  have hU0 := stableMapRelativePOT_onComparisonBase Y n β
  have hU1 := hU0
  rw [stableMapUniversalSquareWith_eq] at hU1
  refine hU1.elim fun p₀ h₁ => h₁.elim fun mp₀ h₂ => h₂.elim fun hBGs h₃ =>
    h₃.elim fun hBSs h₄ => h₄.elim fun hCGs h₅ => h₅.elim fun hCSs h₆ =>
    h₆.elim fun iM h₇ => h₇.elim fun iB h₈ => h₈.elim fun iC h₉ =>
    h₉.elim fun pS h₁₀ => h₁₀.elim fun qS h₁₁ => h₁₁.elim fun bCurve h₁₂ =>
    h₁₂.elim fun ib h₁₃ => h₁₃.elim fun ip h₁₄ => h₁₄.elim fun iq hData => ?_
  have hiM := hData.1
  have hiB := hData.2.1
  have hiC := hData.2.2.1
  have hDM := hData.2.2.2.1
  have hBalg := hData.2.2.2.2.1
  have hCalg := hData.2.2.2.2.2.1
  have hFaith := hData.2.2.2.2.2.2.1
  have hRepP := hData.2.2.2.2.2.2.2.1
  have hRepQ := hData.2.2.2.2.2.2.2.2.1
  have hFamily := hData.2.2.2.2.2.2.2.2.2.1
  have hc0 := hData.2.2.2.2.2.2.2.2.2.2
  refine hc0.elim fun hUG ha => ha.elim fun hUS hb =>
    hb.2.2.2.elim fun iU hi => hi.elim fun eAbs he =>
    he.elim fun eπ hep => hep.elim fun ep' hFinal => ?_
  have hDMU := hb.1
  have hRep := hb.2.1
  have hPB := hb.2.2.1
  obtain ⟨hnat1, hnat2, hiU, heAbs, hcell, hexA⟩ := hFinal
  obtain ⟨A, hAbHEq, hAh, honA⟩ := hexA
  have hab : A.b = (StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs).toBase :=
    eq_of_heq hAbHEq
  have hD : SmoothAlgebraicStackOfDimension
      (StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs) ((n : ℤ) - 3) := by
    have heq : (⟨(StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs).X, A.b⟩ :
        StackOver SC) = StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs := by
      rw [hab]
    rw [← heq]
    exact A.hB_dim
  let p : StackOver.Hom (stableMapDMRealization Y n β)
      (StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs) :=
    Over.homMk pS (by
      have hw : A.pOver.left.vcomp A.b = (stableMapDMRealization Y n β).toBase := A.pOver.w
      rw [A.hpOver, hab] at hw
      exact hw)
  let q₁ : StackInGroupoids.Hom
      (StackOver.ofSlice ((universalPrestableCurve.{0} n).over SC) hCGs hCSs).X
      (StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs).X := qS
  have hH : ∀ P : ∀ {G E : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X G →
      StackInGroupoids.Hom E G → Prop,
      P p.left q₁ → stableMapUniversalSquareWith Y n β (some P) := by
    intro P hP
    rw [stableMapUniversalSquareWith_eq]
    refine ⟨p₀, mp₀, hBGs, hBSs, hCGs, hCSs, iM, iB, iC, pS, qS, bCurve, ib, ip, iq,
      hiM, hiB, hiC, hDM, hBalg, hCalg, hFaith, hRepP, hRepQ, hFamily, ?_⟩
    refine ⟨?_, hP⟩
    apply Exists.intro hUG
    apply Exists.intro hUS
    refine ⟨hDMU, hRep, hPB, ?_⟩
    apply Exists.intro iU
    apply Exists.intro eAbs
    apply Exists.intro eπ
    apply Exists.intro ep'
    exact ⟨hnat1, hnat2, hiU, heAbs, hcell⟩
  let B := (StackOver.ofSlice (prestableCurveStack n SC) hBGs hBSs).X
  let C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over SC) hCGs hCSs).X
  let p₁ : StackInGroupoids.Hom (StackOver.ofSlice _ hG hS).X B := pS
  let p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B := p₁
  let q' : StackInGroupoids.Hom C B := qS
  let eAbs₁ : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0} p₁ q').comp catULift.{1} := eAbs
  let eAbs' : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct.{1, 0} p' q').comp catULift.{1} := eAbs₁
  refine ⟨_, hD, C, p, q₁, A, hab, hH, ?_⟩
  have hF' := fun {T : Scheme.{0}} (k : T ⟶ SC) x =>
    onComparison_point_eq Y n β p' q' iU eAbs' A.F honA ⟨op (Over.mk k)⟩ x
  let F₁ : StackInGroupoids.Hom (twoFibreProductStack p₁ q') (schemeStack Y.scheme) := A.F
  obtain ⟨c, e, τ, hb₁, hc₁, h1, h2, h3, hv⟩ := exists_absoluteTarget_values Y n β
    (hClosed := degreeStableMapProperty_isClosed Y n β) p₀ mp₀ hBGs hiM hiB
    hiC pS qS bCurve ib ip iq F₁
    (fun {T} k x => fib[eAbs,⟨op T⟩].obj (fib[iU,⟨op (Over.mk k)⟩].obj x))
    (fun {T} k x => hF' k x)
    (fun {T} k x => by
      obtain ⟨m, hm, hcell⟩ := hcell (Over.mk k) x
      exact ⟨m, ULiftHom.down.mapIso ((Cat.Hom.toNatIso (eπ ⟨op (Over.mk k)⟩)).app x),
        ULiftHom.down.mapIso ((Cat.Hom.toNatIso (ep' ⟨op (Over.mk k)⟩)).app x), hm, hcell⟩)
  refine ⟨bCurve, c, e, τ, hb₁, ?_, ?_, h1, h2, h3, hv⟩
  · rw [hAh]
    exact hc₁
  · rw [hAh]
    exact nonempty_comp_sliceToBase_iso hiC hiB _ qS ⟨iq⟩

end HodgeAtoms.Stack
