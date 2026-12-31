module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.fourfold_chern_degree
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.proper_projection
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.proper
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.SurfaceEulerCharacteristic
import StacksFrontier.AlgebraicGeometry.Perfect.InvertibleFibreEulerConstant
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.ProjectionFormulaAffine.IsIso0FZE
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PullbackUnitModule
import TauCeti.AlgebraicGeometry.Chow.Pushforward
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- The integral proper degree of a zero-cycle class is preserved by proper pushforward. -/
theorem properDegreeOfZeroCycles_map (k : Type*) [Field k] {X Y : Scheme}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    ∀ α : ChowGroup X 0,
      (HodgeAtoms.Chow.properDegreeOfZeroCycles k Y).1 (HodgeAtoms.Chow.ChowGroup.map k p α) =
        (HodgeAtoms.Chow.properDegreeOfZeroCycles k X).1 α := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (Y ↘ Spec (.of k))).mp inferInstance
  intro α
  obtain ⟨γ, rfl⟩ := cycleClass_surjective α
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass,
    HodgeAtoms.Chow.properDegreeOfZeroCycles_cycleClass,
    HodgeAtoms.Chow.properDegreeOfZeroCycles_cycleClass]
  exact cyclesDegree_cyclesMap k p γ

/-- The twofold first Chern cap operator commutes with proper pushforward of 2-cycles. -/
theorem chernCapPow_two_map (k : Type*) [Field k] {X Y : Scheme}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p]
    (L : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L]
    (α : ChowGroup X 2) :
    haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        ((Scheme.Modules.pullback p).obj L) :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback p L
    ChernOperators.chernCapPow k L 2 0
        (Eq.mp (congrArg (ChowGroup Y) (zero_add ((2 : ℕ) : ℤ)).symm)
          (HodgeAtoms.Chow.ChowGroup.map k p α)) =
      HodgeAtoms.Chow.ChowGroup.map k p
        (ChernOperators.chernCapPow k ((Scheme.Modules.pullback p).obj L) 2 0
          (Eq.mp (congrArg (ChowGroup X) (zero_add ((2 : ℕ) : ℤ)).symm) α)) := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      ((Scheme.Modules.pullback p).obj L) :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback p L
  have h1 : ∀ (n : ℤ) (a : ChowGroup X (n + 1)),
      HodgeAtoms.Chow.ChowGroup.chernCap k L (n := n) (HodgeAtoms.Chow.ChowGroup.map k p a) =
        HodgeAtoms.Chow.ChowGroup.map k p
          (HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback p).obj L) (n := n) a) := by
    intro n a
    obtain ⟨γ, rfl⟩ := cycleClass_surjective a
    rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass,
      HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass,
      HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
    exact (HodgeAtoms.Chow.FirstChernCapCommute.properChowPushforward_cyclesChernCap_pullback
      k p L (n := n) γ).symm
  rw [ChernOperators.chernCapPow_succ_apply, ChernOperators.chernCapPow_succ_apply,
    ChernOperators.chernCapPow_zero_apply, ChernOperators.chernCapPow_succ_apply,
    ChernOperators.chernCapPow_succ_apply, ChernOperators.chernCapPow_zero_apply]
  have hcast : ∀ (n m : ℤ) (h : n = m) (a : ChowGroup X n),
      Eq.mp (congrArg (ChowGroup Y) h) (HodgeAtoms.Chow.ChowGroup.map k p a) =
        HodgeAtoms.Chow.ChowGroup.map k p (Eq.mp (congrArg (ChowGroup X) h) a) := by
    intro n m h a
    cases h
    rfl
  rw [hcast, hcast]
  have step1 := h1 (0 + (1 : ℕ))
    (Eq.mp (congrArg (ChowGroup X) (show (0 : ℤ) + ((2 : ℕ) : ℤ) = (0 : ℤ) + (1 : ℕ) + 1 by omega))
      (Eq.mp (congrArg (ChowGroup X) (zero_add ((2 : ℕ) : ℤ)).symm) α))
  rw [step1, hcast]
  have step2 := h1 (0 + (0 : ℕ))
    (Eq.mp (congrArg (ChowGroup X) (show (0 : ℤ) + ((1 : ℕ) : ℤ) = (0 : ℤ) + (0 : ℕ) + 1 by omega))
      (HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback p).obj L)
        (Eq.mp (congrArg (ChowGroup X) (show (0 : ℤ) + ((2 : ℕ) : ℤ) = (0 : ℤ) + (1 : ℕ) + 1 by omega))
          (Eq.mp (congrArg (ChowGroup X) (zero_add ((2 : ℕ) : ℤ)).symm) α))))
  rw [step2, hcast]
  all_goals norm_num

/-- For a closed immersion of an integral surface into a locally Noetherian complex scheme,
the closed-subscheme 2-cycle is the proper pushforward of the fundamental 2-cycle of the surface. -/
theorem closedSubschemeCycle_eq_cyclesMap_id {X W : Scheme.{0}}
    [IsLocallyNoetherian X] [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
    [W.Over (Spec (CommRingCat.of ℂ))] [X.Over (Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))]
    (j : W ⟶ X) [j.IsOver (Spec (CommRingCat.of ℂ))] [IsClosedImmersion j]
    (hDim : topologicalKrullDim W = 2) :
    HodgeAtoms.Chow.closedSubschemeCycle j 2 =
      cyclesMap ℂ j (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) 2) := by
  classical
  have h1 := HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint j 2 hDim
  have h2 := HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint (𝟙 W) 2 hDim
  have hξ : genericPoint W ∈ pointsOfDimension W 2 :=
    (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint ℂ hDim).2 rfl
  have hdeg : j.residueDegree (genericPoint W) = 1 :=
    Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion j (genericPoint W)
  apply Subtype.ext
  change (HodgeAtoms.Chow.closedSubschemeCycle j ((2 : ℕ) : ℤ) : AlgebraicCycle X ℤ) =
    (cyclesMap ℂ j (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) ((2 : ℕ) : ℤ)) : AlgebraicCycle X ℤ)
  rw [h1, h2]
  have hmem : Function.locallyFinsuppWithin.single (genericPoint W) (1 : ℤ) ∈
      cyclesOfDimension W ((2 : ℕ) : ℤ) := by
    have := (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 W) ((2 : ℕ) : ℤ)).2
    rw [h2] at this
    exact this
  have hmap := cyclesMap_single (k := ℂ) j (x := genericPoint W) (n := (1 : ℤ)) hmem
  have hdimj : j (genericPoint W) ∈ pointsOfDimension X ((2 : ℕ) : ℤ) := by
    have := (HodgeAtoms.Chow.closedSubschemeCycle j ((2 : ℕ) : ℤ)).2
    rw [h1] at this
    exact (mem_cyclesOfDimension_iff.mp this) (by simp)
  change Function.locallyFinsuppWithin.single (j (genericPoint W)) (1 : ℤ) =
    (cyclesMap ℂ j ⟨Function.locallyFinsuppWithin.single (genericPoint W) (1 : ℤ), hmem⟩ :
      AlgebraicCycle X ℤ)
  rw [hmap, hdeg]
  simp

/-- The rational degree of `(1 ⊗ z)` equals the rational cast of the integral degree of `z`. -/
theorem properDegreeOfZeroCycles_snd_one_tmul (k : Type*) [Field k] (P : Scheme)
    [P.Over (Spec (.of k))] [IsProper (P ↘ Spec (.of k))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
    ∀ z : ChowGroup P 0,
      (HodgeAtoms.Chow.properDegreeOfZeroCycles k P).2 ((1 : ℚ) ⊗ₜ[ℤ] z) =
        ((HodgeAtoms.Chow.properDegreeOfZeroCycles k P).1 z : ℚ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of k))
  intro z
  dsimp only [HodgeAtoms.Chow.properDegreeOfZeroCycles]
  simp

/-- The mixed intersection degree `(z, h^2)` of the actual surface fibers of a
`CubicSurfaceFamily` is constant across all complex parameters of the family. -/
theorem cubicFamily_hyperplane_degree_eq (F : CubicSurfaceFamily)
    (b b' : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t t' : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left) (ht' : t' ≫ F.toB = b'.left)
    (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
      pullback «def.parameter_space_of_cubics».2.2.2 b.left) [IsClosedImmersion j]
    (hj1 : j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
      pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
        F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2)
    (hj2 : j ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left =
      pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t)
    (j' : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ⟶
      pullback «def.parameter_space_of_cubics».2.2.2 b'.left) [IsClosedImmersion j']
    (hj1' : j' ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b'.left =
      pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ≫
        F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2)
    (hj2' : j' ≫ pullback.snd «def.parameter_space_of_cubics».2.2.2 b'.left =
      pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t') :
    let π := «def.parameter_space_of_cubics».2.2.2
    let a := F.i ≫ pullback.fst F.toB π
    let X := cubicFiberX b
    letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
    let T := TopCat.of (ComplexPoint X)
    let h := hyperplaneClass X (cubicFiberEmbedding b)
    let hsq := (singularCohomologyCupPower T h).1 2
    let jX : pullback a t ⟶ X.left := j
    let z := projectiveCohomologicalClass X 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle jX 2))
    let X' := cubicFiberX b'
    letI : X'.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X'.hom⟩
    let geometry' := cubicFiberGeometry b'
    letI : IsClosedImmersion (cubicFiberEmbedding b').left :=
      (cubicFiberEmbedding_left b').symm ▸ geometry'.2.1
    letI : AlgebraicGeometry.IsIntegral X'.left := geometry'.2.2.1
    letI : IsLocallyNoetherian X'.left := geometry'.2.2.2.1
    letI : IsProjective X'.hom := geometry'.2.2.2.2.1
    letI : LocallyOfFiniteType (X'.left ↘ Spec (CommRingCat.of ℂ)) := geometry'.2.2.2.2.2.1
    letI : Smooth X'.hom := geometry'.2.2.2.2.2.2.1
    letI : SmoothOfRelativeDimension 4 X'.hom := geometry'.2.2.2.2.2.2.2
    let T' := TopCat.of (ComplexPoint X')
    let h' := hyperplaneClass X' (cubicFiberEmbedding b')
    let hsq' := (singularCohomologyCupPower T' h').1 2
    let jX' : pullback a t' ⟶ X'.left := j'
    let z' := projectiveCohomologicalClass X' 4 2
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle jX' 2))
    fourfoldIntersection X z hsq = fourfoldIntersection X' z' hsq' := by
  classical
  let π := «def.parameter_space_of_cubics».2.2.2
  let a := F.i ≫ pullback.fst F.toB π
  -- Properness, flatness, and finite presentation of `a : F.W ⟶ F.T`
  have hProperUniv : IsProper «def.parameter_space_of_cubics.universal_hypersurface».hom :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.1
  have hLfpUniv :
      LocallyOfFinitePresentation «def.parameter_space_of_cubics.universal_hypersurface».hom :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
  have hProperπ : IsProper π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback hProperUniv
  have hLfpπ : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback hLfpUniv
  have : IsProper π := hProperπ
  have : LocallyOfFinitePresentation π := hLfpπ
  have : IsClosedImmersion F.i := F.isClosedImmersion_i
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  have : Smooth (F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom) := F.smooth_T
  have : IsLocallyNoetherian F.T :=
    LocallyOfFiniteType.isLocallyNoetherian (F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom)
  have : IsLocallyNoetherian (pullback F.toB π) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst F.toB π)
  have : IsProper a := inferInstanceAs (IsProper (F.i ≫ pullback.fst F.toB π))
  have : Flat a := F.flat
  have : LocallyOfFinitePresentation a :=
    inferInstanceAs (LocallyOfFinitePresentation (F.i ≫ pullback.fst F.toB π))
  -- Global line bundle `L_W` on `F.W` pulled back from `O_{ℙ⁵}(1)`
  let embW : F.W ⟶ (standardProjectiveO1 5).1.left :=
    F.i ≫ pullback.snd F.toB π ≫
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom
        «def.parameter_space_of_cubics».2.1.ι ≫ universalAmbientProjection
  let LW : F.W.Modules := (Scheme.Modules.pullback embW).obj (standardProjectiveO1 5).2.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible F.W LW :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback embW (standardProjectiveO1 5).2.obj
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible F.W.presheaf
      F.W.ringCatSheaf.property LW :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      F.W.presheaf F.W.ringCatSheaf.property LW).1
      (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible ⟨LW, inferInstance⟩)
  -- Express each fiber's `(z, h^2)` in terms of `eulerSum` of pullbacks of `LW ⊗ LW`, `LW`, `O`
  have hfiber : ∀ (b₀ : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (t₀ : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht₀ : t₀ ≫ F.toB = b₀.left)
      (j₀ : pullback a t₀ ⟶ pullback π b₀.left) [IsClosedImmersion j₀]
      (hj1₀ : j₀ ≫ pullback.fst π b₀.left = pullback.fst a t₀ ≫ F.i ≫ pullback.snd F.toB π)
      (hj2₀ : j₀ ≫ pullback.snd π b₀.left = pullback.snd a t₀),
      let X₀ := cubicFiberX b₀
      letI : X₀.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X₀.hom⟩
      let g₀ := cubicFiberGeometry b₀
      letI : IsClosedImmersion (cubicFiberEmbedding b₀).left :=
        (cubicFiberEmbedding_left b₀).symm ▸ g₀.2.1
      letI : AlgebraicGeometry.IsIntegral X₀.left := g₀.2.2.1
      letI : IsLocallyNoetherian X₀.left := g₀.2.2.2.1
      letI : IsProjective X₀.hom := g₀.2.2.2.2.1
      letI : LocallyOfFiniteType (X₀.left ↘ Spec (CommRingCat.of ℂ)) := g₀.2.2.2.2.2.1
      letI : Smooth X₀.hom := g₀.2.2.2.2.2.2.1
      letI : SmoothOfRelativeDimension 4 X₀.hom := g₀.2.2.2.2.2.2.2
      let T₀ := TopCat.of (ComplexPoint X₀)
      let h₀ := hyperplaneClass X₀ (cubicFiberEmbedding b₀)
      let hsq₀ := (singularCohomologyCupPower T₀ h₀).1 2
      let jX₀ : pullback a t₀ ⟶ X₀.left := j₀
      let z₀ := projectiveCohomologicalClass X₀ 4 2
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle jX₀ 2))
      fourfoldIntersection X₀ z₀ hsq₀ =
        ((Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
            (pullback.snd a t₀) ((Scheme.Modules.pullback (pullback.fst a t₀)).obj
              (Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj LW LW)) -
          Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
            (pullback.snd a t₀) ((Scheme.Modules.pullback (pullback.fst a t₀)).obj LW) -
          Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
            (pullback.snd a t₀) ((Scheme.Modules.pullback (pullback.fst a t₀)).obj LW) +
          Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
            (pullback.snd a t₀) ((Scheme.Modules.pullback (pullback.fst a t₀)).obj
              (SheafOfModules.unit F.W.ringCatSheaf)) : ℤ) : ℚ) := by
    intro b₀ t₀ ht₀ j₀ hj₀ hj1₀ hj2₀
    dsimp only
    let X₀ := cubicFiberX b₀
    let : X₀.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X₀.hom⟩
    let g₀ := cubicFiberGeometry b₀
    have : IsClosedImmersion (cubicFiberEmbedding b₀).left :=
      (cubicFiberEmbedding_left b₀).symm ▸ g₀.2.1
    have : AlgebraicGeometry.IsIntegral X₀.left := g₀.2.2.1
    have : IsLocallyNoetherian X₀.left := g₀.2.2.2.1
    have : IsProjective X₀.hom := g₀.2.2.2.2.1
    have : LocallyOfFiniteType (X₀.left ↘ Spec (CommRingCat.of ℂ)) := g₀.2.2.2.2.2.1
    have : Smooth X₀.hom := g₀.2.2.2.2.2.2.1
    have : SmoothOfRelativeDimension 4 X₀.hom := g₀.2.2.2.2.2.2.2
    have : IsProper (X₀.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (IsProper X₀.hom)
    have : T2Space (ComplexPoint X₀) := AlgebraicGeometry.IsProjective.complexPoint_t2Space
    have : SecondCountableTopology (ComplexPoint X₀) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology X₀
    have : IsSeparated X₀.hom := inferInstance
    have hSepX₀ : X₀.left.IsSeparated :=
      ⟨by rw [show terminal.from X₀.left = X₀.hom ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance⟩
    have htC₀ : t₀ ≫ F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
        «def.parameter_space_of_cubics».1.hom = 𝟙 _ := by
      rw [← Category.assoc, ht₀]
      exact Over.w b₀
    have : AlgebraicGeometry.IsIntegral (pullback a t₀) := (F.fiber_integral t₀ htC₀).1
    have hDim₀ : topologicalKrullDim ↥(pullback (C := Scheme.{0}) a t₀) = (2 : WithBot ℕ∞) :=
      (F.fiber_integral t₀ htC₀).2
    let jX₀ : pullback a t₀ ⟶ X₀.left := j₀
    have : IsClosedImmersion jX₀ := hj₀
    have : IsLocallyNoetherian (pullback a t₀) := LocallyOfFiniteType.isLocallyNoetherian jX₀
    let : (pullback a t₀).Over (Spec (CommRingCat.of ℂ)) := ⟨pullback.snd a t₀⟩
    have : jX₀.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hj2₀⟩
    have : IsProper (pullback a t₀ ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (IsProper (pullback.snd a t₀))
    let LX₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf X₀.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (cubicFiberEmbedding b₀).left).obj
        (standardProjectiveO1 5).2
    have hh₀ : hyperplaneClass X₀ (cubicFiberEmbedding b₀) =
        rationalAlgebraicLineBundleFirstChernClass X₀ hSepX₀ LX₀ :=
      hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass X₀ (cubicFiberEmbedding b₀)
    rw [hh₀]
    rw [fourfoldIntersection_projectiveCohomologicalClass_cup_chernCapPow X₀ hSepX₀ LX₀
      (HodgeAtoms.Chow.closedSubschemeCycle jX₀ 2)]
    rw [properDegreeOfZeroCycles_snd_one_tmul]
    congr 1
    rw [closedSubschemeCycle_eq_cyclesMap_id (j := jX₀) hDim₀,
      ← HodgeAtoms.Chow.ChowGroup.map_cycleClass,
      chernCapPow_two_map ℂ jX₀ LX₀.obj,
      properDegreeOfZeroCycles_map ℂ jX₀]
    let M₀ : (pullback a t₀).Modules := (Scheme.Modules.pullback jX₀).obj LX₀.obj
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (pullback a t₀) M₀ :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback jX₀ LX₀.obj
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (pullback a t₀).presheaf
        (pullback a t₀).ringCatSheaf.property M₀ :=
      (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
        (pullback a t₀).presheaf (pullback a t₀).ringCatSheaf.property M₀).1
        (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible ⟨M₀, inferInstance⟩)
    rw [← properDegree_chernCapPow_eq_intersectionNumber (pullback a t₀) hDim₀ M₀]
    change Stacks.AlgebraicGeometry.intersectionNumber ℂ (pullback.snd a t₀)
        (𝟙 (pullback a t₀)) 2 hDim₀.le (fun _ : Fin 2 => M₀) = _
    rw [Stacks.AlgebraicGeometry.intersectionNumber_two_eq_eulerCharacteristic ℂ
        (pullback.snd a t₀) hDim₀.le (fun _ : Fin 2 => M₀)]
    -- Identify `M₀` with `(pullback.fst a t₀)^* LW` via `hj1₀`
    have hcomp : jX₀ ≫ (cubicFiberEmbedding b₀).left = pullback.fst a t₀ ≫ embW := by
      rw [cubicFiberEmbedding_left b₀]
      exact (Category.assoc j₀ (pullback.fst π b₀.left) _).symm.trans
        ((congrArg (· ≫ _) hj1₀).trans
          ((Category.assoc (pullback.fst a t₀) (F.i ≫ pullback.snd F.toB π) _).trans
            (congrArg (pullback.fst a t₀ ≫ ·) (Category.assoc F.i (pullback.snd F.toB π) _))))
    have eM : M₀ ≅ (Scheme.Modules.pullback (pullback.fst a t₀)).obj LW :=
      ((Scheme.Modules.pullbackComp jX₀ (cubicFiberEmbedding b₀).left).app _).trans
        (((Scheme.Modules.pullbackCongr hcomp).app _).trans
          ((Scheme.Modules.pullbackComp (pullback.fst a t₀) embW).symm.app _))
    have eM2 : Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj M₀ M₀ ≅
        (Scheme.Modules.pullback (pullback.fst a t₀)).obj
          (Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj LW LW) :=
      (Stacks.SheafOfModules.Invertible.tensorProductIso (pullback a t₀).presheaf
        (pullback a t₀).ringCatSheaf.property eM eM).trans
        (Stacks.ProjectionFormula.pullbackTensorIso (pullback.fst a t₀) LW LW).symm
    have eU : SheafOfModules.unit (pullback a t₀).ringCatSheaf ≅
        (Scheme.Modules.pullback (pullback.fst a t₀)).obj
          (SheafOfModules.unit F.W.ringCatSheaf) :=
      (Stacks.FundamentalGroup.pullbackUnitIso (pullback.fst a t₀)).symm
    change Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
        (pullback.snd a t₀) (Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj M₀ M₀) -
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
        (pullback.snd a t₀) M₀ -
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
        (pullback.snd a t₀) M₀ +
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum ℂ
        (pullback.snd a t₀) (SheafOfModules.unit (pullback a t₀).ringCatSheaf) = _
    rw [Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_congr ℂ _ eM2,
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_congr ℂ _ eM,
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_congr ℂ _ eU]
  dsimp only
  rw [hfiber b t ht j hj1 hj2, hfiber b' t' ht' j' hj1' hj2']
  have hsq1 := IsPullback.of_hasPullback a t
  have hsq2 := IsPullback.of_hasPullback a t'
  have h2 := Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_eq_of_isPullback_of_isInvertible
    a (Stacks.AlgebraicGeometry.Scheme.Modules.tensorObj LW LW) t t' (pullback.fst a t) (pullback.snd a t) hsq1
    (pullback.fst a t') (pullback.snd a t') hsq2
  have h1 := Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_eq_of_isPullback_of_isInvertible
    a LW t t' (pullback.fst a t) (pullback.snd a t) hsq1
    (pullback.fst a t') (pullback.snd a t') hsq2
  have h0 := Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum_eq_of_isPullback_of_isInvertible
    a (SheafOfModules.unit F.W.ringCatSheaf) t t' (pullback.fst a t) (pullback.snd a t) hsq1
    (pullback.fst a t') (pullback.snd a t') hsq2
  rw [h2, h1, h0]

end HodgeAtoms
