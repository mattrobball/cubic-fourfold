module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.package_target
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_action
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_over_base

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Relative obstruction data on a single universal square, together with the
invariant forgetful representative, the lifted action with its gluing formula
and equivariance of the actual universal target of the obstruction data. -/
theorem stableMapRelativePOT_equivariantTarget
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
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
            (π.vcomp M.toBase) (schemeStackMap Y.structureMap) D.F K.action b))) := by
  have h := stableMapRelativePOT_onComparisonBase Y n β
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  refine h.elim fun p₀ h₁ => h₁.elim fun mp h₂ => h₂.elim fun hBG h₃ =>
    h₃.elim fun hBS h₄ => h₄.elim fun hCG h₅ => h₅.elim fun hCS h₆ =>
    h₆.elim fun iM h₇ => h₇.elim fun iB h₈ => h₈.elim fun iC h₉ =>
    h₉.elim fun p h₁₀ => h₁₀.elim fun q h₁₁ => h₁₁.elim fun bCurve h₁₂ =>
    h₁₂.elim fun ib h₁₃ => h₁₃.elim fun ip h₁₄ => h₁₄.elim fun iq hData => ?_
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1, hData.2.2.2.2.1, hData.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hc := hData.2.2.2.2.2.2.2.2.2.2
  refine hc.elim fun hUG ha => ha.elim fun hUS hb =>
    hb.2.2.2.elim fun iU hi => hi.elim fun eAbs he =>
    he.elim fun eπ hep => hep.elim fun ep' hFinal => ?_
  refine ⟨⟨hUG, hUS, hb.1, hb.2.1, hb.2.2.1,
      iU, eAbs, eπ, ep', hFinal.1, hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.1,
      hFinal.2.2.2.2.1⟩, ?_⟩
  let := degreeStableMapProperty_isClosed Y n β
  refine hFinal.2.2.2.2.2.elim fun D hD => ?_
  refine ⟨D, hD.1, ?_⟩
  let M := stableMapDMRealization Y n β
  let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
  let C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
  refine postcompDataOfSliceComparison Y T hT n β act p₀ mp hBG hBS hCG hCS iM iB iC p q ip iq
    hData.1 hData.2.1 iU eAbs eπ ep' hFinal.2.2.1 hFinal.2.2.2.1 hFinal.2.2.2.2.1
    _ _ ?_ ?_ _ ?_ iM HEq.rfl hData.1 D.F hD.2.2 ?_
  · exact (fun {X₁ X₂ Y₁ : SchPseudofunctor.{0}} (hX : X₁ = X₂)
          (u : X₁ ⟶ Y₁) =>
          show HEq (Eq.rec (motive := fun X _ => X ⟶ Y₁) u hX) u from by
            cases hX; rfl) (Y₁ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor)
            (X₁ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (X₂ := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
            (congrArg sliceExtension rfl) p
  · exact HEq.rfl
  · with_reducible exact cast_heq _ _
  · exact stableMapUniversalTargetOverBase Y.structureMap ((n : ℤ) - 3) M
      (B := B) (C := C) _ _ _ _ _ D

end HodgeAtoms.Stack
