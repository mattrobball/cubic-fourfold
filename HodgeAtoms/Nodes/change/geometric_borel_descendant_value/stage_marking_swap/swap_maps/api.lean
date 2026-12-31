module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.api

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_reindex
import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation.reindex.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.string
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.mixed_line_reindex
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.equivalence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.def.api
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open CategoryTheory.MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver (Spec (CommRingCat.of ℂ)))

/-- Exchanging two adjacent markings at a geometric mixed stage: the target transposition and
its represented image `q`, the proper mixed endomorphism `r` covering it, the evaluation cell,
conditional virtual invariance, the exchange of psi operations, and their commutativity. -/
theorem mixedSwap_maps
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    ∀ (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
      (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s D →
      ∀ (i j : Fin n), j.val = i.val + 1 →
      ∃ (p : D.P ⟶ D.P) (q : StackOver.Hom (Rep D.P) (Rep D.P))
        (r : StackOver.Hom (D.M PUnit.unit) (D.M PUnit.unit))
        (hr : IsProperMorphismDMStacks (D.hM PUnit.unit) (D.hM PUnit.unit) r),
        complexAnalytification.map p ≫ D.p = D.p ∧
        (∀ t, complexAnalytification.map p ≫ D.pr t = D.pr (Equiv.swap i j t)) ∧
        q.left = schemeStackMap p.left ∧
        Nonempty (((show (D.M PUnit.unit).X.toSchPseudofunctor ⟶ (D.M PUnit.unit).X.toSchPseudofunctor
        from r.left) ≫ (show (D.M PUnit.unit).X.toSchPseudofunctor ⟶ (Rep D.P).X.toSchPseudofunctor
        from (D.ev PUnit.unit).left)) ≅ (show (D.M PUnit.unit).X.toSchPseudofunctor ⟶
          (Rep D.P).X.toSchPseudofunctor from (show (D.M PUnit.unit).toOver ⟶ (Rep D.P).toOver from D.ev PUnit.unit ≫ q).left)) ∧
        r.left.IsFiberwiseEquiv ∧
        ((let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
        let M := X.toStackOver
        let q := stackActionQuotientForget T X.stack X.action
        let D := absoluteEdidinGrahamMixedSpaces q
        let j := M.chowDimension + 1
        let ap := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
        let hM := (X.comparisons j).mixedDM ap
        ∀ (Z : Over ap.pair.quotient.left)
          (cover : ap.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map ap.pair.quotient.hom).obj Z)
          (_ : letI := ap.pair.torsorObject.act
            IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := ap.pair.torsorObject.E))
              (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
              ap.pair.torsorObject.π Z cover)
          (smooth : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (s : ℤ))
          (f₁ : StackOver.Hom (ap.mixed q) (ap.mixed D.baseAction))
          (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
          (r₁₁ r₀₁ : ℕ)
          (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
          (_ : ap.pair.dimension = s + 1)
          (sm : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (0 + ap.pair.dimension - 1))
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) sm f₁ E₁)
          (σ : Equiv.Perm (Fin n)),
          letI := degreeStableMapProperty_isClosed Y n β
          let A := degreeStableMapCoherentAction Y T hT n β
          ∀ (t : A.action ⟶ A.action),
      (∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom) →
      (∀ {i j} (f : i ⟶ j) (x : A.action.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
            (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨j.as.base⟩).toCatHom.toFunctor.obj
            ((A.action.map f).toFunctor.obj x)))) →
      let r : StackOver.Hom (ap.mixed q) (ap.mixed q) :=
        stackActionMixedQuotientMapAlong T X.stack X.action ap.classifying X.stack X.action
          (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T)) (A := A) (A' := A) t)
      ∀ (hr : IsProperMorphismDMStacks hM hM r), r.left.IsFiberwiseEquiv →
      let k := (r₀₁ : ℤ) - r₁₁ + s
      let hk : k = (s : ℤ) + r₀₁ - r₁₁ := by dsimp [k]; omega
      let G := H₁.presentation
      let z := (Equiv.ofBijective _ (hk.symm ▸ G.homotopy)).symm
        (closedSubstackFundamentalChowClass G.bundle G.bundleDM
          (G.cone.subcone.inverseImage G.quotient.left) (k + r₁₁))
      chowProperPushforward ℂ k hM hM r hr z = z) →
        chowProperPushforward ℂ (D.v PUnit.unit + s) (D.hM PUnit.unit) (D.hM PUnit.unit) r hr
            ((Equiv.ofBijective _ (D.homotopy PUnit.unit)).symm (D.cone PUnit.unit)) =
          (Equiv.ofBijective _ (D.homotopy PUnit.unit)).symm (D.cone PUnit.unit)) ∧
        (∀ u d z, chowProperPushforward ℂ (d-1) (D.hM PUnit.unit) (D.hM PUnit.unit) r hr (D.psi PUnit.unit u d z) =
          D.psi PUnit.unit (Equiv.swap i j u) d (chowProperPushforward ℂ d (D.hM PUnit.unit) (D.hM PUnit.unit) r hr z)) ∧
        (∀ u v d z, D.psi PUnit.unit v (d-1) (D.psi PUnit.unit u d z) = D.psi PUnit.unit u (d-1) (D.psi PUnit.unit v d z)) := by
  repeat intro
  rename_i hModObj hMulAction hCSMul n s β D hD i j hij
  obtain ⟨actS, hactS, m, E, r₁, r₀, A, H, hNat, hRanks, _, hDesc, hDim, hB, H', _, hSA⟩ := hD
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, hAss, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  have hT : IsSplitTorusOver T :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  have hM : IsSeparatedDMFiniteType
      ((mkStandardStablePair (k := ℂ) (r := 1) (X₀.toStackOver.chowDimension + 1)
        X₀.toStackOver.chowDimension (s + 1) (by omega)).mixed
        (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1)))
          X₀.stack X₀.action)) :=
    (EquivariantDMStack.comparisons X₀ (X₀.toStackOver.chowDimension + 1)).mixedDM _
  let := degreeStableMapProperty_isClosed Y n β
  let σ := Equiv.swap i j
  let K := degreeStableMapCoherentAction Y T hT n β
  obtain ⟨w, hw, hnat, he, hc⟩ := exists_degreeStableMapCoherentAction_reindex_curve Y T hT n β σ
  let t := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T)) (A := K) (A' := K) w
  let a := mkStandardStablePair (k := ℂ) (r := 1) (X₀.toStackOver.chowDimension + 1)
    X₀.toStackOver.chowDimension (s + 1) (by omega)
  have hr := stableMapMixedEndomorphism_proper Y T hT n β (𝟙 T) _ a.classifying hM t
  have hEquiv : (stackActionMixedQuotientMapAlong T X₀.stack X₀.action a.classifying X₀.stack X₀.action t).left.IsFiberwiseEquiv := by
    have hw' : ∀ b, (w.app b).toFunctor.IsEquivalence := by
      intro b
      rw [hw]
      have hh := markedMapReindexSlice_isEquivalence Y.structureMap n
        (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ.symm h) b.as.base.unop
      rw [markedMapReindexSlice_app] at hh
      exact hh
    have ht : ∀ b, (t.app b).toFunctor.IsEquivalence := by
      unfold t
      rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
      intro b
      exact hw' _
    exact @stackActionMixedQuotientMapAlong_isFiberwiseEquiv _ T _ _ _ X₀.stack X₀.action _ a.classifying
      X₀.stack X₀.action t ht
  obtain ⟨hp, hpr⟩ := geometricBorelEvaluationProjections_reindex s n n _ Yb eB eY (Equiv.swap i j)
  refine ⟨(Over.map _).map (Pi.lift (f := fun _ : Fin n => Yb) fun u =>
      Pi.π (fun _ : Fin n => Yb) (Equiv.swap i j u)),
    StackOver.Hom.mk' (schemeStackMap
      ((Over.map _).map (Pi.lift (f := fun _ : Fin n => Yb) fun u =>
        Pi.π (fun _ : Fin n => Yb) (Equiv.swap i j u))).left) ?_,
    stackActionMixedQuotientMapAlong _ _ _ _ _ _ t, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T' x
    obtain ⟨⟨φ⟩⟩ := x
    show pt (yoneda.obj _) (((Rep _).toBase.app _).toFunctor.obj
        (((schemeStackMap _).app _).toFunctor.obj ⟨⟨φ⟩⟩)) =
      pt (yoneda.obj _) (((Rep _).toBase.app _).toFunctor.obj ⟨⟨φ⟩⟩)
    show ((φ ≫ _) ≫ Over.hom _) = (φ ≫ Over.hom _)
    exact (Category.assoc _ _ _).trans (congrArg (fun h => φ ≫ h) (Over.w _))
  · exact hp
  · exact hpr
  · rfl
  · have e := IsStableMapMixedEvaluationProduct.ev_reindex Y T hT (𝟙 T) n β _ _ Yb
      hM hP br yr ev marks i (Equiv.swap i j)
      (stackActionMixedQuotientMapAlong _ _ _ _ _ _ t) (fun k => by
        obtain ⟨e⟩ := stableMapChowEvaluation_reindex_of_labelled Y T hT n β (𝟙 T) σ w he k
        exact mixedQuotientMapComposition X₀ X₀ (schemeActionEquivariantChowStack T Y.over (𝟙 T))
          t (stableMapChowEvaluation Y T hT n β (𝟙 T) k)
          (stableMapChowEvaluation Y T hT n β (𝟙 T) (σ k)) e a.classifying)
    exact ⟨eqToIso e⟩
  · exact hEquiv
  · have hRaw := IsNaturalStableMapObstructionTheory.mixed_arrow hNat hRanks hDesc a Yb cover hAss
    intro hVirtual
    have hResult := hVirtual Yb cover hAss hB (A.diagram.stage a) (A.stage a)
      r₁ r₀ H' hDim (A.stageBase a) hRaw σ w hw hnat hr hEquiv
    dsimp only [stableMapFiniteBorelStage]
    exact hResult
  · intro u d z
    have h := mixed_marked_line_reindex Y T hT n β (𝟙 T) σ (σ u) w hc a lines hM hr inv d z
    rw [show σ (σ u) = u from Equiv.swap_apply_self i j u] at h
    exact h
  · intro u' v' d z
    exact @firstChernChowOperation_commutativity ℂ _ _ _ _ _ (inv v') (inv u') d z

/-- Exchanging two adjacent markings at a geometric mixed stage: the target transposition and
its represented image `q`, the proper mixed endomorphism `r` covering it, the evaluation cell,
the exchange of psi operations, and their commutativity. -/
theorem exists_mixed_stage_marking_swap_maps
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    ∀ (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
      (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s D →
      ∀ (i j : Fin n), j.val = i.val + 1 →
      ∃ (p : D.P ⟶ D.P) (q : StackOver.Hom (Rep D.P) (Rep D.P))
        (r : StackOver.Hom (D.M PUnit.unit) (D.M PUnit.unit))
        (hr : IsProperMorphismDMStacks (D.hM PUnit.unit) (D.hM PUnit.unit) r),
        complexAnalytification.map p ≫ D.p = D.p ∧
        (∀ t, complexAnalytification.map p ≫ D.pr t = D.pr (Equiv.swap i j t)) ∧
        q.left = schemeStackMap p.left ∧
        Nonempty (((show (D.M PUnit.unit).X.toSchPseudofunctor ⟶ (D.M PUnit.unit).X.toSchPseudofunctor
        from r.left) ≫ (show (D.M PUnit.unit).X.toSchPseudofunctor ⟶ (Rep D.P).X.toSchPseudofunctor
        from (D.ev PUnit.unit).left)) ≅ (show (D.M PUnit.unit).X.toSchPseudofunctor ⟶
          (Rep D.P).X.toSchPseudofunctor from (show (D.M PUnit.unit).toOver ⟶ (Rep D.P).toOver from D.ev PUnit.unit ≫ q).left)) ∧
        r.left.IsFiberwiseEquiv ∧
        (∀ u d z, chowProperPushforward ℂ (d-1) (D.hM PUnit.unit) (D.hM PUnit.unit) r hr (D.psi PUnit.unit u d z) =
          D.psi PUnit.unit (Equiv.swap i j u) d (chowProperPushforward ℂ d (D.hM PUnit.unit) (D.hM PUnit.unit) r hr z)) ∧
        (∀ u v d z, D.psi PUnit.unit v (d-1) (D.psi PUnit.unit u d z) = D.psi PUnit.unit u (d-1) (D.psi PUnit.unit v d z)) := by
  intro n s β D hD i j hij
  obtain ⟨p, q, r, hr, hp, hpr, hq, he, hEq, -, hψ, hc⟩ := mixedSwap_maps Y n s β D hD i j hij
  exact ⟨p, q, r, hr, hp, hpr, hq, he, hEq, hψ, hc⟩

end HodgeAtoms
