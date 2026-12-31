module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

/-- A finite cover representing a given cycle as the transfer of a flat lift. -/
def bigJFixed_cover_data
    (ρ : T ⟶ T) (X₀ : AffineEquivariantDMStack ℂ 1)
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (i : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action i))
    (j : ℤ) (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X j)
    (s : ℕ) (hc : X₀.toStackOver.chowDimension - j < ((s+1 : ℕ) : ℤ))
    (D : StackOver S) (l : ℤ) (v : rationalChowGroup D.X l) (d : ℕ) : Prop :=
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) j X₀.toStackOver.chowDimension (s+1) hc
    let W := a₀.mixed (qMap X₀)
    let hW := (X₀.comparisons j).mixedDM a₀
    ∃ (a : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
      (hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j < (a.codim : ℤ))
      (hr : 1 ≤ a.pair.dimension),
    let b : EdidinGrahamStablePair (K := ℂ) 1 j (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension :=
      ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
    let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
      F X.stack (trivialEquivariantDMStack F hF 1).action X.action hF X.isDM i
    let M := a.mixed (stackActionQuotientForget T X.stack X.action)
    let f := stackActionMixedQuotientMapAlong T F (trivialEquivariantDMStack F hF 1).action a.classifying X.stack X.action i
    let k := j + (a.pair.dimension : ℤ) - 1
    ∃ (g : a.pair.quotient ⟶ a₀.pair.quotient) (q : StackOver.Hom M W)
      (hq : IsProperMorphismDMStacks H.2.1 hW q)
      (z : rationalChowGroup W.X k),
      a.pair.dimension = s+1 ∧ Nonempty (a.pair.quotient ≅ a₀.pair.quotient) ∧
      IsFinite g.left ∧ Flat g.left ∧ 0 < d ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d ∧
      IsTwoCartesian (StackOver.twoFibreProductSnd (qMap X) a.classifying).left q.left
        (schemeStackMap g.left) (StackOver.twoFibreProductSnd (qMap X₀) a₀.classifying).left ∧
      (∃ (c : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
          (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
        (D : StackOver.Hom (stackActionQuotient T X.stack X.action)
          (stackActionQuotient T X₀.stack X₀.action)),
        IsTorsorQuotientCoconeEvaluationId T X₀.stack
          (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action c (𝟙 _) ∧
        HEq (stackActionQuotientChangeGroupMap T ρ X₀.stack X₀.action c) D ∧
        Nonempty ((q.left ≫ (a₀.toQuotient (qMap X₀)).left :
          M.X.toSchPseudofunctor ⟶ (stackActionQuotient T X₀.stack X₀.action).X.toSchPseudofunctor) ≅
          (a.toQuotient (qMap X)).left ≫ D.left)) ∧
      HEq v z ∧
    (d : ℚ) • z = chowProperPushforward ℂ k H.2.1 hW q hq
      (chowProperPushforward ℂ k H.1 H.2.1 f (H.2.2.2.1 H.1 H.2.1 hi)
        (rationalChowReindex (by dsimp only [k, b]; omega)
          (rationalChowFlatPullback H.1 hF (trivialActionMixedProjection 1 F hdesc b)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.1 (b.pair.dimension-1)
            (trivialActionMixedStageProjection 1 F hF hdesc b).2.2.1 j x)))

theorem bigJFixed_transferred_cycle_data
    (ρ : T ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (X₀ : AffineEquivariantDMStack ℂ 1) (hX₀ : Nonempty (GeometricPoint X₀.toStackOver.X))
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (i : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action i))
    (hZ : Nonempty (GeometricPoint (StackOver.ofSlice F.val F.property.1 F.property.2).X)) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (j : ℤ) (x : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X j)
    (hres : X₀.restrictGroup ρ = X) (w : EquivariantChowGroup X₀ j)
    (hw : HEq (equivariantChowHomologicalRestriction ρ X₀ j w)
      (equivariantChowPushforward (trivialEquivariantDMStack F hF 1) X i hi j
        (trivialEquivariantChowLift 1 F hF hdesc j x)))
    (s : ℕ) (hc : X₀.toStackOver.chowDimension - j < ((s+1 : ℕ) : ℤ))
    (hc' : X.toStackOver.chowDimension - j < ((s+1 : ℕ) : ℤ))
    (hcF : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - j < ((s+1 : ℕ) : ℤ)) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) j X₀.toStackOver.chowDimension (s+1) hc
    ∀ (D : StackOver S), a₀.mixed (qMap X₀) = D → ∀ l : ℤ, j + (s : ℤ) = l →
      ∃ (d : ℕ) (v : rationalChowGroup D.X l), 0 < d ∧
        HEq (equivariantChowEval X₀ j hX₀ a₀ w) v ∧
        bigJFixed_cover_data ρ X₀ F hF hdesc X i hi j x s hc D l v d := by
  intro a₀ D heq l hl
  obtain ⟨a, ha, hr, g, d, q, hq, z, hdim, hbase, hgf, hgl, hd, hg, hsq, hcell, hz, hcycle⟩ :=
    bigJFixed_transferred_cycle ρ hρ X₀ hX₀ F hF hdesc X i hi hZ hX j x hres w hw s hc hc' hcF
  have hk : j + (a.pair.dimension : ℤ) - 1 = l := by omega
  have hty := congrArg₂ (fun (W : StackOver S) (k : ℤ) => rationalChowGroup W.X k) heq hk
  refine ⟨d, cast hty z, hd, hz.trans (cast_heq hty z).symm, ?_⟩
  exact ⟨a, ha, hr, g, q, hq, z, hdim, hbase, hgf, hgl, hd, hg, hsq, hcell, cast_heq hty z, hcycle⟩

end HodgeAtoms
