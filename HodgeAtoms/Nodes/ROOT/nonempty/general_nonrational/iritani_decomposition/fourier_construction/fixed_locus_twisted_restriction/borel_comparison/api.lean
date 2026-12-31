module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.associated_cycle.api
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
import all HodgeAtoms.Nodes.Concepts.good_pair_principal_projection

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Changing the stability index of an approximation leaves the mixed
stable-map obstruction arrow unchanged. -/
theorem bigJFixed_mixed_reindex (Y : SmoothProjectiveComplexVariety)
    [ModObj (T1).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {j d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 j d)
    (v : ℤ) (hb : d - v < (a.codim : ℤ)) :
    let hT : IsSplitTorusOver T1 := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let q := stackActionQuotientForget T1 X.stack X.action
    let b : EdidinGrahamStablePair (K := ℂ) 1 v d :=
      ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
    ∀ (Z : Over a.pair.quotient.left)
      (cov : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
      (hM : IsSeparatedDMFiniteType (a.mixed q)) (B : StackOver S0)
      {t : ℤ} (sm : SmoothAlgebraicStackOfDimension B t)
      (f : StackOver.Hom (a.mixed q) B)
      (E : RelativePerfectObstructionTheory f.left hM.1 sm.1),
      IsMixedStableMapObstructionArrow Y T1 hT (𝟙 T1) n β b Z cov hM B sm f E →
      IsMixedStableMapObstructionArrow Y T1 hT (𝟙 T1) n β a Z cov hM B sm f E := by
  intro hT X q b Z cov hM B t sm f E h
  obtain ⟨hy, Φ, hΦ, hn, p₀, mp, hBG, hBS, hCG, hCS, he⟩ :=
    (isMixedStableMapObstructionArrow_iff Y T1 hT (𝟙 T1) n β b Z cov hM B sm f E).mp h
  refine (isMixedStableMapObstructionArrow_iff Y T1 hT (𝟙 T1) n β a Z cov hM B sm f E).mpr
    ⟨hy, Φ, hΦ, ?_, p₀, mp, hBG, hBS, hCG, hCS, he⟩
  exact bigJFixed_natural_reindex Y T1 hT (𝟙 T1) n β a v hb Z cov Φ hn

/-- At every standard approximation in the stable range for the virtual dimension,
the cycle used before capping by descendants in a geometric Borel stage is the
evaluation of the equivariant virtual fundamental class of any natural descent. -/
theorem bigJFixed_borel_comparison
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s))
    (h : IsGeometricStableMapBorelStage Y n β s stage) :
    let hT : IsSplitTorusOver T1 := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T1 hT n β).descendedAction
    let base : StackOver S0 := ⟨schemeStack S0, 𝟙 (schemeStack S0).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S0).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T1 M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T1 base (schemeStack_isDeligneMumford S0)).isAlgebraicStack
    let q := stackActionQuotientForget T1 X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let v := gwVirtualDimension Y n β
    ∀ (hc : M.chowDimension - v < (↑(s+1) : ℤ))
      (actS : DmStackGroupAction (G := (T1).X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T1).X.hom))
      (r₁ r₀ : ℕ) (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A),
      IsNaturalStableMapObstructionTheory Y T1 hT (𝟙 T1) n β E →
      E.underlying.HasRanks r₁ r₀ → IsAbsoluteMixedObstructionDescent X E A →
      ∀ hv : v = 0 + (r₀ : ℤ) - r₁,
        HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
          ((tequivariantVirtualFundamentalClass hv A H).val
            (mkStandardStablePair (k := ℂ) (r := 1) v M.chowDimension (s+1) hc)) := by
  intro hT X M act base hS hGX hGS q D v hc actS m E r₁ r₀ A H hNat hr hd hv
  let j := M.chowDimension + 1
  let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
  let b := mkStandardStablePair (k := ℂ) (r := 1) v M.chowDimension (s+1) hc
  obtain ⟨_, _, _, _, t₁, t₀, B, _, hn, ht, hdim, hb, hsize, sm, W, _, hst⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β s stage h
  have initial := bigJFixed_associated_cycle Y T1 hT (𝟙 T1) n β a s stage
    _ _ sm (B.diagram.stage a) (B.stage a) t₁ t₀ W hst
  refine initial.trans ?_
  rw [tequivariantVirtualFundamentalClass_val]
  refine HEq.trans ?_ (rationalChowReindex_heq _ _).symm
  obtain ⟨Z, cov, hass⟩ := hn.exists_associated_bundle ht hb a
  let hM := (X.comparisons j).mixedDM a
  have compare (d e : ℤ) (hd' : d = s) (he : e = s)
      (sm₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d)
      (sm₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) e)
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (L : RelativePerfectObstructionTheory f.left hM.1 sm₂.1)
      (V : BehrendFantechiConeWitness hM sm₂ f L r₁ r₀)
      (h₁ : IsMixedStableMapObstructionArrow Y T1 hT (𝟙 T1) n β a Z cov hM
        (a.mixed D.baseAction) sm₁ (B.diagram.stage a) (B.stage a))
      (h₂ : IsMixedStableMapObstructionArrow Y T1 hT (𝟙 T1) n β a Z cov hM
        (a.mixed D.baseAction) sm₂ f L) :
      HEq (behrendFantechiVirtualClass hM sm (B.diagram.stage a) (B.stage a) W)
        (behrendFantechiVirtualClass hM sm₂ f L V) := by
    subst d e
    have hh := mixedStableMapVirtualClass_unique Y n s β Z cov hass sm
      (B.diagram.stage a) f (B.stage a) L t₁ t₀ r₁ r₀ W V h₁ h₂ (by dsimp [v] at hv; omega)
    exact hh.heq.trans (rationalChowReindex_heq _ _)
  change a.pair.dimension = s + 1 at hsize
  have hs : (0 : ℤ) + a.pair.dimension - 1 = s := by rw [hsize]; omega
  have hm := bigJFixed_mixed_reindex Y n β a v hc Z cov hM (a.mixed D.baseAction) (A.stageBase b)
    (A.diagram.stage b) (A.stage b) (hNat.mixed_arrow hr hd b Z cov hass)
  exact compare _ _ hs hs (B.stageBase a) (A.stageBase b) (A.diagram.stage b) (A.stage b)
    (H.stage b) (hn.mixed_arrow ht hb a Z cov hass) hm

end HodgeAtoms
