module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Any `IsStableMapQuotientMarkedLine` module pulls back along any morphism from a Deligne–Mumford
stack to an invertible sheaf of modules on the small étale site. -/
theorem isInvertible_pullback_quotientMarkedLine
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (i : Fin n) {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (p : StackInGroupoids.Hom W (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT n β ρ).stack
      (stableMapEquivariantChowStack Y T hT n β ρ).action).X)
    {L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT n β ρ).stack
      (stableMapEquivariantChowStack Y T hT n β ρ).action).X}
    (hL : IsStableMapQuotientMarkedLine Y T hT n β ρ i L) :
    TauCeti.SheafOfModules.IsInvertible (R := structureSheaf W.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L)) := by
  let Htor := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let M := stableMapEquivariantChowStack Y T hT n β ρ
  let Q := stackActionQuotient Htor M.stack M.action
  obtain ⟨hG, hS, hB, d, j, b, curveLine, _, _, _, hRep, ⟨eL⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L).mp hL
  let L' : StackFiniteLocallyFreeModule Q.X :=
    stackFiniteLocallyFree_pullback (Z := Q.X) (Y := ⟨markedCurveStack n, hG, hS⟩) b curveLine
  have hRankL' : ∀ (y : Q.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (L'.pullback y).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank b curveLine 1
      (IsPrestableMarkedCotangentRepresentation.rank_eq_one i hG hS hRep)
  have hRankP : ∀ (x : W.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback p L').pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank p L' 1 hRankL'
  have hEtale' : EtaleModuleHasRank
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p L')) 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hW _ 1 hRankP
  obtain ⟨eEtale⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso
    (stackFiniteLocallyFree_pullbackCarrierIso p eL)
  exact etaleModuleHasRank_one_isInvertible _ (etaleModuleHasRank_of_iso eEtale.symm hEtale')

/-- The homotopy-inverse virtual cycle of a `BehrendFantechiConeWitness` in degree `m + s` (where
`m = r₀ - r₁`) equals the reindexed `behrendFantechiVirtualClass` of that witness. -/
theorem coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {s : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B s)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (k : ℤ) (hk : k = s + (r₀ : ℤ) - r₁) :
    let cone := H.presentation
    let hBij : Function.Bijective
        (rationalChowFlatPullback cone.bundleDM hX cone.projection cone.projectionFlat r₁
          cone.projectionDim k) := hk.symm ▸ cone.homotopy
    (Equiv.ofBijective _ hBij).symm
        (closedSubstackFundamentalChowClass cone.bundle cone.bundleDM
          (cone.cone.subcone.inverseImage cone.quotient.left) (k + r₁)) =
      rationalChowReindex hk.symm (behrendFantechiVirtualClass hX hB p E H) := by
  subst hk
  dsimp only [rationalChowReindex]
  let cone := H.presentation
  let V : StackOver (Spec (CommRingCat.of K)) := ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩
  let πV : StackOver.Hom V X := Over.homMk H.V₁.proj rfl
  obtain ⟨hV, hfV, hrV, _⟩ := H.bundle_geometry
  have hbf := behrendFantechiVirtualClass_eq_coneChart hX hB p E H hV hfV hrV
  rw [hbf]
  apply (Equiv.ofBijective _ cone.homotopy).injective
  rw [Equiv.apply_symm_apply]
  symm
  change rationalChowFlatPullback cone.bundleDM hX cone.projection cone.projectionFlat r₁
      cone.projectionDim (s + (r₀ : ℤ) - r₁)
      (coneChartZeroSectionClass X hX r₁ H.M₁ H.V₁ hV hfV hrV
        (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
          H.bundleEq)
          (cone.cone.subcone.inverseImage cone.quotient.left))
        (s + (r₀ : ℤ) - r₁)) =
    closedSubstackFundamentalChowClass cone.bundle cone.bundleDM
      (cone.cone.subcone.inverseImage cone.quotient.left) (s + (r₀ : ℤ) - r₁ + r₁)
  have hPullV :
      rationalChowFlatPullback hV hX πV hfV r₁ hrV (s + (r₀ : ℤ) - r₁)
        (coneChartZeroSectionClass X hX r₁ H.M₁ H.V₁ hV hfV hrV
          (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
            H.bundleEq)
            (cone.cone.subcone.inverseImage cone.quotient.left))
          (s + (r₀ : ℤ) - r₁)) =
      closedSubstackFundamentalChowClass V hV
        (cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
          H.bundleEq)
          (cone.cone.subcone.inverseImage cone.quotient.left))
        (s + (r₀ : ℤ) - r₁ + r₁) := by
    unfold coneChartZeroSectionClass
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r₁ H.M₁ H.V₁ hV hfV hrV
      (s + (r₀ : ℤ) - r₁) _
  -- Transport `hPullV` along `H.bundleEq : cone.bundle = V` and `H.projectionEq : H.bundleEq ▸ cone.projection = πV`.
  have hgen :
      ∀ (Y : StackOver (Spec (CommRingCat.of K))) (hEq : cone.bundle = Y)
        (proj : StackOver.Hom Y X) (hProj : hEq ▸ cone.projection = proj)
        (hY : IsSeparatedDMFiniteType Y)
        (hfY : IsFlatMorphismDMStacks proj.left)
        (hrY : IsPureRelativeDimensionDMStacks proj.left r₁)
        (z : rationalChowGroup X.X (s + (r₀ : ℤ) - r₁)),
        rationalChowFlatPullback hY hX proj hfY r₁ hrY (s + (r₀ : ℤ) - r₁) z =
          closedSubstackFundamentalChowClass Y hY
            (cast (congrArg (fun Z : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Z.X) hEq)
              (cone.cone.subcone.inverseImage cone.quotient.left))
            (s + (r₀ : ℤ) - r₁ + r₁) →
        rationalChowFlatPullback cone.bundleDM hX cone.projection cone.projectionFlat r₁
            cone.projectionDim (s + (r₀ : ℤ) - r₁) z =
          closedSubstackFundamentalChowClass cone.bundle cone.bundleDM
            (cone.cone.subcone.inverseImage cone.quotient.left) (s + (r₀ : ℤ) - r₁ + r₁) := by
    rintro _ rfl _ rfl hY hfY hrY z h
    exact h
  exact hgen V H.bundleEq πV H.projectionEq hV hfV hrV _ hPullV

/-- Folding two families of degree-lowering Chow operators that agree on every marking and degree
along any list of markings starting from equal cycles produces equal capped cycles. -/
theorem foldl_psi_eq_of_eq {M : StackInGroupoids.{0}} {n : ℕ}
    (psi₁ psi₂ : Fin n → ∀ t : ℤ, rationalChowGroup M t →ₗ[ℚ] rationalChowGroup M (t - 1))
    (hpsi : ∀ i t, psi₁ i t = psi₂ i t)
    (powers : List (Fin n))
    (init₁ init₂ : Σ t : ℤ, rationalChowGroup M t) (hinit : init₁ = init₂) :
    powers.foldl (fun (cycle : Σ t, rationalChowGroup M t) i =>
        ⟨cycle.1 - 1, psi₁ i cycle.1 cycle.2⟩) init₁ =
      powers.foldl (fun (cycle : Σ t, rationalChowGroup M t) i =>
        ⟨cycle.1 - 1, psi₂ i cycle.1 cycle.2⟩) init₂ := by
  subst hinit
  induction powers generalizing init₁ with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, hpsi i init₁.1]
    exact ih _

end HodgeAtoms
