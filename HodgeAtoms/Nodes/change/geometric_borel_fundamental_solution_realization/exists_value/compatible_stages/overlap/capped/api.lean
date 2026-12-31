module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.capped_pullback.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.virtual_class
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.psi
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change_public.behrendFantechiVirtualClass_smoothBaseChange
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- The two mixed virtual cycles, capped by the same cotangent word, coincide on the overlap. -/
theorem commonFst_stageCappedCycle
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s t : ℕ) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
    let c := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (t + 1) (by dsimp [j]; omega)
    let h := X.comparisons j
    ∀ {actS1 : DmStackGroupAction (G := (T).X) base.X base.toBase}
      {m1 : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS1}
      (E1 : EquivariantPerfectObstructionTheory (X := M) (Y := base) m1 X.isDM.1 hS hGX hGS (inferInstance : Flat (T).X.hom))
      (r₁₁ r₀₁ : ℕ) (A1 : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁₁ r₀₁)
      (H1 : EdidinGrahamVirtualConeHypotheses A1)
      (_ : IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E1) (_ : E1.underlying.HasRanks r₁₁ r₀₁)
      (_ : IsAbsoluteMixedObstructionDescent X E1 A1)
    {actS2 : DmStackGroupAction (G := (T).X) base.X base.toBase}
      {m2 : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS2}
      (E2 : EquivariantPerfectObstructionTheory (X := M) (Y := base) m2 X.isDM.1 hS hGX hGS (inferInstance : Flat (T).X.hom))
      (r₁₂ r₀₂ : ℕ) (A2 : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁₂ r₀₂)
      (H2 : EdidinGrahamVirtualConeHypotheses A2)
      (_ : IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E2) (_ : E2.underlying.HasRanks r₁₂ r₀₂)
      (_ : IsAbsoluteMixedObstructionDescent X E2 A2)
      (S1 : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s))
      (B1 : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
      (W1 : BehrendFantechiConeWitness (h.mixedDM a) B1 (A1.diagram.stage a)
        (A1.stage a) r₁₁ r₀₁)
      (_ : HEq W1 (H1.stage a))
      (_ : IsStableMapAssociatedBorelStage Y T hT (𝟙 T) n β a s S1 (h.mixedDM a)
        (a.mixed D.baseAction) B1 (A1.diagram.stage a) (A1.stage a) r₁₁ r₀₁ W1)
      (S2 : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) (borelApproximation (ComplexPoint Y.over) t)
        (borelApproximation PUnit t))
      (B2 : SmoothAlgebraicStackOfDimension (c.mixed D.baseAction) (t : ℤ))
      (W2 : BehrendFantechiConeWitness (h.mixedDM c) B2 (A2.diagram.stage c)
        (A2.stage c) r₁₂ r₀₂)
      (_ : HEq W2 (H2.stage c))
      (_ : IsStableMapAssociatedBorelStage Y T hT (𝟙 T) n β c t S2 (h.mixedDM c)
        (c.mixed D.baseAction) B2 (A2.diagram.stage c) (A2.stage c) r₁₂ r₀₂ W2)
      (_ : (r₀₁ : ℤ) - r₁₁ = (r₀₂ : ℤ) - r₁₂)
      (k : Fin n → ℕ) (r r' : ℤ)
      (hr : (stageCappedCycle S1 PUnit.unit k).1 = r)
      (hr' : (stageCappedCycle S2 PUnit.unit k).1 = r')
      (e : r' + a.pair.dimension = r + c.pair.dimension)
      (u : S1.M PUnit.unit = a.mixed q) (u' : S2.M PUnit.unit = c.mixed q),
      rationalChowReindex e
        (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c) (a.commonSnd c q)
          (h.sndFlat a c) a.pair.dimension (h.sndDim a c) r'
          (cast (congrArg (fun Z : StackOver S => rationalChowGroup Z.X r') u')
            (hr' ▸ (stageCappedCycle S2 PUnit.unit k).2))) =
        rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
          (h.fstFlat a c) c.pair.dimension (h.fstDim a c) r
          (cast (congrArg (fun Z : StackOver S => rationalChowGroup Z.X r) u)
            (hr ▸ (stageCappedCycle S1 PUnit.unit k).2)) := by
  intro hT X M act base hS hGX hGS q D j a c h actS1 m1 E1 r₁₁ r₀₁ A1 H1 hN1 hR1 hD1
    actS2 m2 E2 r₁₂ r₀₂ A2 H2 hN2 hR2 hD2 S1 B1 W1 hw1 hs1 S2 B2 W2 hw2 hs2 he k
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lines1, inv1, eq1⟩ :=
    IsStableMapAssociatedBorelStage.unfold _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs1
  obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lines2, inv2, eq2⟩ :=
    IsStableMapAssociatedBorelStage.unfold _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs2
  have da := mkStandardStablePair_rankOne_dimension j M.chowDimension s (by dsimp [j]; omega)
  have dc := mkStandardStablePair_rankOne_dimension j M.chowDimension t (by dsimp [j]; omega)
  change a.pair.dimension = s + 1 at da
  change c.pair.dimension = t + 1 at dc
  have hd1 : (s : ℤ) = 0 + (a.pair.dimension : ℤ) - (1 : ℕ) := by omega
  have hd2 : (t : ℤ) = 0 + (c.pair.dimension : ℤ) - (1 : ℕ) := by omega
  have hv := commonFst_virtualClass_eq_commonSnd_virtualClass Y n β s t E1 r₁₁ r₀₁ A1 H1 hN1 hR1 hD1
    E2 r₁₂ r₀₂ A2 H2 hN2 hR2 hD2 (by omega)
  have hw₁ := behrendFantechiVirtualClass_eq_of_heq_witness hd1 (h.mixedDM a) B1 (A1.stageBase a)
    _ _ W1 (H1.stage a) hw1
  have hw₂ := behrendFantechiVirtualClass_eq_of_heq_witness hd2 (h.mixedDM c) B2 (A2.stageBase c)
    _ _ W2 (H2.stage c) hw2
  have hk1 : (r₀₁ : ℤ) - r₁₁ + s = (s : ℤ) + r₀₁ - r₁₁ := by omega
  have hk2 : (r₀₂ : ℤ) - r₁₂ + t = (t : ℤ) + r₀₂ - r₁₂ := by omega
  have hc1 := coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass (h.mixedDM a) B1 _ _ W1 _ hk1
  have hc2 := coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass (h.mixedDM c) B2 _ _ W2 _ hk2
  rw [hw₁, rationalChowReindex_trans] at hc1
  rw [hw₂, rationalChowReindex_trans] at hc2
  have transport {i i' l l' : ℤ} (hi : i = i') (hl : l = l')
      (x : rationalChowGroup (a.mixed q).X i) (y : rationalChowGroup (c.mixed q).X l)
      (e : i + c.pair.dimension = l + a.pair.dimension)
      (e' : i' + c.pair.dimension = l' + a.pair.dimension)
      (F : ∀ d : ℤ, rationalChowGroup (a.mixed q).X d →ₗ[ℚ]
        rationalChowGroup (a.common c q).X (d + c.pair.dimension))
      (G : ∀ d : ℤ, rationalChowGroup (c.mixed q).X d →ₗ[ℚ]
        rationalChowGroup (a.common c q).X (d + a.pair.dimension))
      (hxy : rationalChowReindex e (F i x) = G l y) :
      rationalChowReindex e' (F i' (rationalChowReindex hi x)) =
        G l' (rationalChowReindex hl y) := by
    subst hi hl
    rwa [rationalChowReindex_self, rationalChowReindex_self]
  rw [eq1, eq2]
  intro r r' hr hr' e u u'
  refine stageCappedCycle_flatPullback _ _ PUnit.unit PUnit.unit k (h.comparisonDM a c)
    c.pair.dimension a.pair.dimension (a.commonFst c q) (h.fstFlat a c) (h.fstDim a c)
    (a.commonSnd c q) (h.sndFlat a c) (h.sndDim a c) ?_ ?_ ?_ r r' hr hr' e
  · change (r₀₁ : ℤ) - r₁₁ + s + c.pair.dimension = (r₀₂ : ℤ) - r₁₂ + t + a.pair.dimension
    omega
  · exact (congrArg (fun x => rationalChowReindex _ (rationalChowFlatPullback (h.comparisonDM a c)
        (h.mixedDM a) (a.commonFst c q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _ x)) hc1).trans
      ((transport _ _ _ _ _ _ _ _ hv).trans
        (congrArg (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c) (a.commonSnd c q)
          (h.sndFlat a c) a.pair.dimension (h.sndDim a c) _) hc2.symm))
  · intro i l l' x y d d' hxy
    exact @commonFst_psi_eq_commonSnd_psi Y T hT _ _ _ _ 1 (𝟙 T) n β _ _ a c i h
      (lines1 i).val (lines2 i).val (lines1 i).property (lines2 i).property (inv1 i) (inv2 i)
      l l' x y d d' hxy

end HodgeAtoms.Stack
