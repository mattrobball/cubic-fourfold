module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_axioms_basic
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.WeilThreeAxioms
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.Blowup
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.FirstChernClassSetup
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Projective
import StacksFrontier.AlgebraicGeometry.DeRham.BlowupSmoothCentreForms
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedSmoothPullback
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedSmoothPullbackComposition
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowdown_push_pull.cap_naturality
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Other.AlgebraicGeometry.ComplexPoint.ManifoldOrientation
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains
import SymplecticGeometry.AlgebraicTopology.Cohomology.ChangeOfValues

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open scoped Manifold ContDiff

namespace HodgeAtoms.BettiWeil

/-- For a smooth projective complex scheme `X` of relative dimension `d`, rational Betti
cohomology `H^p(X(ℂ); ℚ)` vanishes in every degree `p > 2d`. -/
theorem subsingleton_bettiNatPiece_of_gt
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [SmoothOfRelativeDimension d X.obj.hom] {p : ℕ} (hp : 2 * d < p) :
    Subsingleton (bettiNatPiece X p) := by
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : CompactSpace (ComplexPoint X.obj) := IsProjective.complexPoint_compactSpace
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X.obj) := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    obtain ⟨z, rfl⟩ := he
    obtain ⟨z', rfl⟩ := he'
    have h := (AlgebraicGeometry.ComplexPoint.contDiffOn_localChart_transition X.obj d z z').restrict_scalars ℝ
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      CompTriple.comp_eq, Function.id_comp, Function.comp_id, Set.preimage_id,
      Set.range_id, Set.inter_univ] using h.of_le (by simp)
  have hfin : Module.finrank ℝ (Fin d → ℂ) < p := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    exact hp
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 2 (ComplexPoint X.obj) := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    obtain ⟨z, rfl⟩ := he
    obtain ⟨z', rfl⟩ := he'
    have h := (AlgebraicGeometry.ComplexPoint.contDiffOn_localChart_transition X.obj d z z').restrict_scalars ℝ
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      CompTriple.comp_eq, Function.id_comp, Function.comp_id, Set.preimage_id,
      Set.range_id, Set.inter_univ] using h.of_le (by simp)
  have hdR : Subsingleton (TauCeti.deRhamCohomology 𝓘(ℝ, Fin d → ℂ) (ComplexPoint X.obj) p) :=
    TauCeti.subsingleton_deRhamCohomology_of_finrank_lt 𝓘(ℝ, Fin d → ℂ) (ComplexPoint X.obj) hfin
  have hbij := TauCeti.bijective_deRhamHom 𝓘(ℝ, Fin d → ℂ) (ComplexPoint X.obj) p
  have hR : Subsingleton ((bettiSpace X).singularCohomology
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) p) :=
    hbij.2.subsingleton
  have hR' : Subsingleton ((ModuleCat.restrictScalars (algebraMap ℤ ℝ)).obj
      ((bettiSpace X).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) p)) := hR
  have hZR : Subsingleton ((bettiSpace X).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℝ) p) :=
    ((bettiSpace X).singularCohomologyIntChainsIso ℝ p).toLinearEquiv.symm.toEquiv.subsingleton
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  let iM : ModuleCat.of ℤ ℚ ⟶ ModuleCat.of ℤ ℝ :=
    ModuleCat.ofHom ((Algebra.linearMap ℚ ℝ).restrictScalars ℤ)
  let πM : ModuleCat.of ℤ ℝ ⟶ ModuleCat.of ℤ ℚ :=
    ModuleCat.ofHom (π.restrictScalars ℤ)
  have hiπ : iM ≫ πM = 𝟙 (ModuleCat.of ℤ ℚ) := by
    ext q
    exact LinearMap.congr_fun hπ q
  have hret :
      (bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ iM p ≫
      (bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ πM p =
      𝟙 _ := by
    rw [← TopCat.singularCohomologyValueMap_comp, hiπ, TopCat.singularCohomologyValueMap_id]
  have hZQ : Subsingleton ((bettiSpace X).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ) p) := by
    let Qp := (bettiSpace X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ) p
    refine ⟨fun x y => ?_⟩
    have hx : ((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ πM p).hom
        (((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ iM p).hom x) = x :=
      congrArg (fun f : Qp ⟶ Qp => f.hom x) hret
    have hy : ((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ πM p).hom
        (((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ iM p).hom y) = y :=
      congrArg (fun f : Qp ⟶ Qp => f.hom y) hret
    rw [← hx, ← hy, Subsingleton.elim
      (((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ iM p).hom x)
      (((bettiSpace X).singularCohomologyValueMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ iM p).hom y)]
  exact ((bettiSpace X).singularCohomologyIntChainsIso ℚ p).toLinearEquiv.toEquiv.subsingleton

/-- Coordinatewise formula for the rational Betti cohomology pullback `bettiPull f`. -/
theorem bettiPull_apply {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory}
    (f : X ⟶ Y) (a : bettiCohomology Y) (p : ℕ) :
    (bettiPull f a) p = (TopCat.singularCohomologyMap (bettiMap f) p).hom (a p) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n x =>
    rw [bettiPull_of]
    by_cases h : n = p
    · subst h; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Pullback in rational Betti cohomology along a birational morphism between smooth projective
integral complex varieties of the same dimension `d` is injective. -/
theorem bettiPull_injective_of_birational
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left] [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension d X.obj.hom] [SmoothOfRelativeDimension d Y.obj.hom]
    (f : X ⟶ Y) (hbir : Scheme.BirationalOver f.hom.left (𝟙 Y.obj.left)) :
    Function.Injective (bettiPull f) := by
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsProjective Y.obj.hom := bettiIsProjective Y
  have : IsProper X.obj.hom := inferInstance
  have : IsProper Y.obj.hom := inferInstance
  have : IsProper f.hom.left := by
    have : IsProper (f.hom.left ≫ Y.obj.hom) := by rw [Over.w f.hom]; infer_instance
    exact IsProper.of_comp f.hom.left Y.obj.hom
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : T2Space (ComplexPoint Y.obj) := IsProjective.complexPoint_t2Space
  have : CompactSpace (ComplexPoint X.obj) := IsProjective.complexPoint_compactSpace
  have : CompactSpace (ComplexPoint Y.obj) := IsProjective.complexPoint_compactSpace
  have hFund : AlgebraicTopology.Singular.homologyMap ℚ (2 * d) (bettiMap f)
      (HodgeAtoms.rationalFundamentalClass d X.obj) =
      HodgeAtoms.rationalFundamentalClass d Y.obj :=
    HodgeAtoms.rationalFundamentalClass_map_of_birational d X.obj Y.obj f.hom hbir
  intro a b hab
  have hdeg : ∀ p : ℕ, (TopCat.singularCohomologyMap (bettiMap f) p).hom (a p) =
      (TopCat.singularCohomologyMap (bettiMap f) p).hom (b p) := by
    intro p
    rw [← bettiPull_apply, ← bettiPull_apply, hab]
  ext p
  by_cases hp : p ≤ 2 * d
  · set q := 2 * d - p
    have hpq : p + q = 2 * d := by omega
    let hCY := HodgeAtoms.complexChartTauOrientation d (ComplexPoint Y.obj)
    let : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint Y.obj) := Classical.choose hCY
    let oY := Classical.choose (Classical.choose_spec hCY)
    have hbij := HodgeAtoms.tauCap_capFundamentalClass_bijective (K := ℚ) (M := ComplexPoint Y.obj)
      p q hpq oY
    have hcoeffY : HodgeAtoms.rationalFundamentalClass d Y.obj =
        HodgeAtoms.coefficientFundamentalClass ℚ (2 * d) (ComplexPoint Y.obj) oY :=
      HodgeAtoms.rationalFundamentalClass_eq_coeff d Y.obj
    apply hbij.1
    dsimp only
    rw [← hcoeffY, ← hFund]
    change (((bettiSpace Y).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        p q (2 * d) hpq (a p)).hom
        (AlgebraicTopology.Singular.homologyMap ℚ (2 * d) (bettiMap f)
          (HodgeAtoms.rationalFundamentalClass d X.obj))) =
      (((bettiSpace Y).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        p q (2 * d) hpq (b p)).hom
        (AlgebraicTopology.Singular.homologyMap ℚ (2 * d) (bettiMap f)
          (HodgeAtoms.rationalFundamentalClass d X.obj)))
    rw [← HodgeAtoms.homologyMap_singularCap_pullback_all ℚ (bettiMap f) hpq (a p),
        ← HodgeAtoms.homologyMap_singularCap_pullback_all ℚ (bettiMap f) hpq (b p),
        hdeg p]
  · have : Subsingleton (bettiNatPiece Y p) := subsingleton_bettiNatPiece_of_gt Y d (by omega)
    exact Subsingleton.elim (a p) (b p)

/-- The blowup morphism `b : Bl_Z X ⟶ X` restricts to an isomorphism over the open complement
`X \ Z` of the center `Z`. -/
theorem isIso_blowupHom_restrict_compl
    (Z X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (i : Z ⟶ X) [IsClosedImmersion i.hom.left] :
    IsIso ((SmoothProjectiveScheme.blowupHom i).hom.left ∣_
      (⟨(Set.range i.hom.left.base)ᶜ,
        i.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : X.obj.left.Opens)) := by
  let b := SmoothProjectiveScheme.blowupHom i
  let W : X.obj.left.Opens :=
    ⟨(Set.range i.hom.left.base)ᶜ, i.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hIsoW_alg : IsIso (Stacks.AlgebraicGeometry.blowUpToBase i.hom.left.ker ∣_ W) :=
    Stacks.DeRham.isIso_blowUpToBase_restrict_compl_range (i := i.hom.left)
  let eBl : Stacks.AlgebraicGeometry.blowUp i.hom.left.ker ≅
      (SmoothProjectiveScheme.blowupObj i).obj.left :=
    Stacks.AlgebraicGeometry.blowUpIso i.hom.left.ker
  have heBl : eBl.hom ≫ b.hom.left = Stacks.AlgebraicGeometry.blowUpToBase i.hom.left.ker :=
    Stacks.AlgebraicGeometry.blowUpIso_hom_blowUpToBase i.hom.left.ker
  have hUeq : (eBl.hom ⁻¹ᵁ (b.hom.left ⁻¹ᵁ W)) =
      (Stacks.AlgebraicGeometry.blowUpToBase i.hom.left.ker ⁻¹ᵁ W) := by
    ext x
    change b.hom.left.base (eBl.hom.base x) ∈ W ↔ _
    have hcomp_base : (eBl.hom ≫ b.hom.left).base x =
        (Stacks.AlgebraicGeometry.blowUpToBase i.hom.left.ker).base x :=
      congrArg (fun g : Stacks.AlgebraicGeometry.blowUp i.hom.left.ker ⟶ X.obj.left => g.base x)
        heBl
    have hpt : b.hom.left.base (eBl.hom.base x) = (eBl.hom ≫ b.hom.left).base x := rfl
    rw [hpt, hcomp_base]
    rfl
  have hres : (eBl.hom ∣_ (b.hom.left ⁻¹ᵁ W)) ≫ (b.hom.left ∣_ W) =
      ((Stacks.AlgebraicGeometry.blowUp i.hom.left.ker).isoOfEq hUeq).hom ≫
      (Stacks.AlgebraicGeometry.blowUpToBase i.hom.left.ker ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, morphismRestrict_ι_assoc, Scheme.isoOfEq_hom_ι_assoc, heBl]
  have : IsIso (eBl.hom ∣_ (b.hom.left ⁻¹ᵁ W)) := inferInstance
  have hcomp : IsIso ((eBl.hom ∣_ (b.hom.left ⁻¹ᵁ W)) ≫ (b.hom.left ∣_ W)) := by
    rw [hres]; infer_instance
  exact IsIso.of_isIso_comp_left (eBl.hom ∣_ (b.hom.left ⁻¹ᵁ W)) (b.hom.left ∣_ W)

/-- For each connected component `U` of `X` and a smooth nowhere-dense center `Z ↪ X`, there is
a connected component `Y` of `Bl_Z X` mapping birationally onto `U` compatibly with the blowup
morphism `b : Bl_Z X ⟶ X`. -/
theorem exists_component_birational_blowup
    (Z X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (i : Z ⟶ X) [IsClosedImmersion i.hom.left]
    (hnd : IsNowhereDense (Set.range i.hom.left.base))
    (c : _root_.ConnectedComponents X.obj.left) :
    let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left c
    let hU : IsClopen (U : Set X.obj.left) :=
      ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, U.isOpen⟩
    ∃ (Y : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
      (_ : AlgebraicGeometry.IsIntegral Y.obj.left)
      (_ : AlgebraicGeometry.IsIntegral (clopenSubobject X U hU).obj.obj.left)
      (_ : SmoothOfRelativeDimension d Y.obj.hom)
      (_ : SmoothOfRelativeDimension d (clopenSubobject X U hU).obj.obj.hom)
      (f : Y ⟶ (clopenSubobject X U hU).obj) (ιV : Y ⟶ SmoothProjectiveScheme.blowupObj i),
      f ≫ (clopenSubobject X U hU).hom = ιV ≫ SmoothProjectiveScheme.blowupHom i ∧
      Scheme.BirationalOver f.hom.left (𝟙 (clopenSubobject X U hU).obj.obj.left) := by
  intro U hU
  let b := SmoothProjectiveScheme.blowupHom i
  let X' := SmoothProjectiveScheme.blowupObj i
  let XU := clopen X U hU
  let ιU := (clopenSubobject X U hU).hom
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : IsLocallyNoetherian X'.obj.left := LocallyOfFiniteType.isLocallyNoetherian X'.obj.hom
  obtain ⟨z₀, hz₀c⟩ := ConnectedComponents.surjective_coe c
  have hz₀U : z₀ ∈ U := by
    show ConnectedComponents.mk z₀ = c
    exact hz₀c
  have : Nonempty U.toScheme := ⟨⟨z₀, hz₀U⟩⟩
  have : PreconnectedSpace U.toScheme :=
    Stacks.Chow.preconnectedSpace_connectedComponentOpens c
  have : ConnectedSpace U.toScheme := ⟨inferInstance⟩
  have : Smooth (U.ι ≫ X.obj.hom) := inferInstance
  have hIntXU : AlgebraicGeometry.IsIntegral U.toScheme :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace (U.ι ≫ X.obj.hom)
  obtain ⟨d, hdXU⟩ :=
    AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ X.obj.hom)
  have : SmoothOfRelativeDimension d (U.ι ≫ X.obj.hom) := hdXU
  let W : X.obj.left.Opens :=
    ⟨(Set.range i.hom.left.base)ᶜ, i.hom.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hIsoW : IsIso (b.hom.left ∣_ W) := isIso_blowupHom_restrict_compl Z X i
  have hUW_ne : ((U ⊓ W : X.obj.left.Opens) : Set X.obj.left).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : (U : Set X.obj.left) ⊆ Set.range i.hom.left.base := by
      intro x hx
      by_contra hnx
      have : x ∈ ((U ⊓ W : X.obj.left.Opens) : Set X.obj.left) := ⟨hx, hnx⟩
      rw [hempty] at this
      exact this
    have hint : (U : Set X.obj.left) ⊆ interior (closure (Set.range i.hom.left.base)) :=
      interior_maximal (hsub.trans subset_closure) U.isOpen
    rw [hnd] at hint
    exact hint hz₀U
  obtain ⟨x₀, hx₀U, hx₀W⟩ := hUW_ne
  let y₀W : (b.hom.left ⁻¹ᵁ W).toScheme := (inv (b.hom.left ∣_ W)).base ⟨x₀, hx₀W⟩
  let y₀ : X'.obj.left := y₀W.1
  have hy₀_map : b.hom.left.base y₀ = x₀ := by
    have h : ((b.hom.left ∣_ W).base y₀W).1 = x₀ := by
      have h0 := congrArg (fun g : W.toScheme ⟶ W.toScheme => (g.base ⟨x₀, hx₀W⟩).1)
        (IsIso.inv_hom_id (b.hom.left ∣_ W))
      exact h0
    have h1 := congrArg (fun g : (b.hom.left ⁻¹ᵁ W).toScheme ⟶ X.obj.left => g.base y₀W)
      (morphismRestrict_ι b.hom.left W)
    exact h1.symm.trans h
  let c' : _root_.ConnectedComponents X'.obj.left := ConnectedComponents.mk y₀
  let V : X'.obj.left.Opens := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X'.obj.left c'
  have hV : IsClopen (V : Set X'.obj.left) :=
    ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X'.obj.left c', V.isOpen⟩
  let Y := clopen X' V hV
  let ιV := (clopenSubobject X' V hV).hom
  have hy₀V : y₀ ∈ V := rfl
  have : Nonempty V.toScheme := ⟨⟨y₀, hy₀V⟩⟩
  have : PreconnectedSpace V.toScheme :=
    Stacks.Chow.preconnectedSpace_connectedComponentOpens c'
  have : ConnectedSpace V.toScheme := ⟨inferInstance⟩
  have : Smooth (V.ι ≫ X'.obj.hom) := inferInstance
  have hIntY : AlgebraicGeometry.IsIntegral V.toScheme :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace (V.ι ≫ X'.obj.hom)
  obtain ⟨d', hdY⟩ :=
    AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace (V.ι ≫ X'.obj.hom)
  have : SmoothOfRelativeDimension d' (V.ι ≫ X'.obj.hom) := hdY
  have hmaps : Set.range (V.ι ≫ b.hom.left) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have hconn_img : b.hom.left.continuous.connectedComponentsMap c' = c := by
      show ConnectedComponents.mk (b.hom.left.base y₀) = c
      rw [hy₀_map]; exact hx₀U
    have := Stacks.AlgebraicGeometry.Scheme.Hom.mapsTo_connectedComponentOpens b.hom.left c' y.2
    rwa [hconn_img] at this
  have hU_open : IsOpenImmersion U.ι := inferInstance
  let f₀ : V.toScheme ⟶ U.toScheme := @IsOpenImmersion.lift _ _ _ U.ι (V.ι ≫ b.hom.left) hU_open hmaps
  have hf₀_ι : f₀ ≫ U.ι = V.ι ≫ b.hom.left :=
    @IsOpenImmersion.lift_fac _ _ _ U.ι (V.ι ≫ b.hom.left) hU_open hmaps
  let f : Y ⟶ XU := ObjectProperty.homMk (Over.homMk f₀ (by
    change f₀ ≫ U.ι ≫ X.obj.hom = V.ι ≫ b.hom.left ≫ X.obj.hom
    rw [← Category.assoc, hf₀_ι, Category.assoc]))
  have hf_comp : f ≫ ιU = ιV ≫ b :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf₀_ι)
  let UW_in_U : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  let UW_in_Y : V.toScheme.Opens := f₀ ⁻¹ᵁ UW_in_U
  have hUW_in_U_ne : (UW_in_U : Set U.toScheme).Nonempty := ⟨⟨x₀, hx₀U⟩, hx₀W⟩
  have hUW_in_Y_ne : (UW_in_Y : Set V.toScheme).Nonempty := by
    refine ⟨⟨y₀, hy₀V⟩, ?_⟩
    show (f₀ ≫ U.ι).base ⟨y₀, hy₀V⟩ ∈ W
    rw [hf₀_ι]
    show b.hom.left.base y₀ ∈ W
    rw [hy₀_map]; exact hx₀W
  let g_raw : UW_in_U.toScheme ⟶ X'.obj.left :=
    (U.ι ∣_ W) ≫ inv (b.hom.left ∣_ W) ≫ (b.hom.left ⁻¹ᵁ W).ι
  have hInv_maps : Set.range g_raw ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    have : Nonempty UW_in_U := ⟨⟨⟨x₀, hx₀U⟩, hx₀W⟩⟩
    have : IrreducibleSpace UW_in_U.toScheme :=
      Topology.IsOpenEmbedding.irreducibleSpace UW_in_U.isOpen.isOpenEmbedding_subtypeVal
    have hConn_img : _root_.IsConnected (Set.range g_raw.base) :=
      isConnected_range g_raw.continuous
    have hy₀_in_range : y₀ ∈ Set.range g_raw.base := by
      refine ⟨⟨⟨x₀, hx₀U⟩, hx₀W⟩, ?_⟩
      change ((b.hom.left ⁻¹ᵁ W).ι.base ((inv (b.hom.left ∣_ W)).base ((U.ι ∣_ W).base ⟨⟨x₀, hx₀U⟩, hx₀W⟩))) = y₀
      have hU_pt : (U.ι ∣_ W).base ⟨⟨x₀, hx₀U⟩, hx₀W⟩ = ⟨x₀, hx₀W⟩ := by
        apply Subtype.ext
        exact congrArg (fun g : UW_in_U.toScheme ⟶ X.obj.left => g.base ⟨⟨x₀, hx₀U⟩, hx₀W⟩)
          (morphismRestrict_ι U.ι W)
      rw [hU_pt]
      rfl
    have hsub := hConn_img.isPreconnected.subset_connectedComponent hy₀_in_range
    intro z hz
    show ConnectedComponents.mk z = ConnectedComponents.mk y₀
    exact ConnectedComponents.coe_eq_coe'.mpr (hsub hz)
  have hV_open : IsOpenImmersion V.ι := inferInstance
  let g_to_Y : UW_in_U.toScheme ⟶ V.toScheme :=
    @IsOpenImmersion.lift _ _ _ V.ι g_raw hV_open hInv_maps
  have hg_to_Y_ι : g_to_Y ≫ V.ι = g_raw :=
    @IsOpenImmersion.lift_fac _ _ _ V.ι g_raw hV_open hInv_maps
  have hg_f₀ : g_to_Y ≫ f₀ = UW_in_U.ι := by
    rw [← cancel_mono U.ι, Category.assoc, hf₀_ι, ← Category.assoc, hg_to_Y_ι]
    dsimp only [g_raw]
    rw [Category.assoc, Category.assoc]
    have h1 : (b.hom.left ⁻¹ᵁ W).ι ≫ b.hom.left = (b.hom.left ∣_ W) ≫ W.ι :=
      (morphismRestrict_ι b.hom.left W).symm
    rw [h1, IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  have hg_range : Set.range g_to_Y ⊆ Set.range UW_in_Y.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u, rfl⟩
    change f₀.base (g_to_Y.base u) ∈ UW_in_U
    have h1 : f₀.base (g_to_Y.base u) = (g_to_Y ≫ f₀).base u := rfl
    rw [h1, hg_f₀]
    exact u.2
  have hUWY_open : IsOpenImmersion UW_in_Y.ι := inferInstance
  let gInv : UW_in_U.toScheme ⟶ UW_in_Y.toScheme :=
    @IsOpenImmersion.lift _ _ _ UW_in_Y.ι g_to_Y hUWY_open hg_range
  have hgInv_hom : gInv ≫ (f₀ ∣_ UW_in_U) = 𝟙 UW_in_U.toScheme := by
    rw [← cancel_mono UW_in_U.ι, Category.assoc, Category.id_comp, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, hg_f₀]
  have hhom_gInv : (f₀ ∣_ UW_in_U) ≫ gInv = 𝟙 UW_in_Y.toScheme := by
    rw [← cancel_mono UW_in_Y.ι, ← cancel_mono V.ι, Category.assoc, Category.assoc,
      Category.id_comp, IsOpenImmersion.lift_fac_assoc, hg_to_Y_ι]
    dsimp only [g_raw]
    have hbW_open : IsOpenImmersion (b.hom.left ⁻¹ᵁ W).ι := inferInstance
    have hrange_UWY : Set.range (UW_in_Y.ι ≫ V.ι) ⊆ Set.range (b.hom.left ⁻¹ᵁ W).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      have hy : (f₀ ≫ U.ι).base y.1 ∈ W := y.2
      change b.hom.left.base (V.ι.base y.1) ∈ W
      have h1 : b.hom.left.base (V.ι.base y.1) = (V.ι ≫ b.hom.left).base y.1 := rfl
      rw [h1, ← hf₀_ι]
      exact hy
    let lUWY : UW_in_Y.toScheme ⟶ (b.hom.left ⁻¹ᵁ W).toScheme :=
      @IsOpenImmersion.lift _ _ _ (b.hom.left ⁻¹ᵁ W).ι (UW_in_Y.ι ≫ V.ι) hbW_open hrange_UWY
    have h2 : UW_in_Y.ι ≫ V.ι = lUWY ≫ (b.hom.left ⁻¹ᵁ W).ι :=
      (@IsOpenImmersion.lift_fac _ _ _ (b.hom.left ⁻¹ᵁ W).ι (UW_in_Y.ι ≫ V.ι) hbW_open
        hrange_UWY).symm
    conv_rhs => rw [h2]
    rw [← Category.assoc (U.ι ∣_ W), ← Category.assoc (f₀ ∣_ UW_in_U)]
    congr 1
    rw [← cancel_mono (b.hom.left ∣_ W), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← cancel_mono W.ι, Category.assoc, morphismRestrict_ι,
      Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      IsOpenImmersion.lift_fac_assoc, Category.assoc, hf₀_ι]
  let eOpen : UW_in_Y.toScheme ≅ UW_in_U.toScheme :=
    ⟨f₀ ∣_ UW_in_U, gInv, hhom_gInv, hgInv_hom⟩
  have : Nonempty UW_in_Y.toScheme := ⟨hUW_in_Y_ne.choose, hUW_in_Y_ne.choose_spec⟩
  have hd_eq : d' = d := by
    have h0Y : SmoothOfRelativeDimension 0 UW_in_Y.ι := by
      have : Etale UW_in_Y.ι := inferInstance
      rwa [AlgebraicGeometry.Etale.eq_smoothOfRelativeDimension_zero] at this
    have h0U : SmoothOfRelativeDimension 0 UW_in_U.ι := by
      have : Etale UW_in_U.ι := inferInstance
      rwa [AlgebraicGeometry.Etale.eq_smoothOfRelativeDimension_zero] at this
    have h0e : SmoothOfRelativeDimension 0 eOpen.hom := by
      have : IsIso eOpen.hom := Iso.isIso_hom eOpen
      have : Etale eOpen.hom := inferInstance
      rwa [AlgebraicGeometry.Etale.eq_smoothOfRelativeDimension_zero] at this
    have : SmoothOfRelativeDimension d' (UW_in_Y.ι ≫ (V.ι ≫ X'.obj.hom)) := by
      simpa using (inferInstance : SmoothOfRelativeDimension (0 + d') (UW_in_Y.ι ≫ (V.ι ≫ X'.obj.hom)))
    have : SmoothOfRelativeDimension d (UW_in_Y.ι ≫ (V.ι ≫ X'.obj.hom)) := by
      have : UW_in_Y.ι ≫ (V.ι ≫ X'.obj.hom) = eOpen.hom ≫ UW_in_U.ι ≫ (U.ι ≫ X.obj.hom) := by
        rw [← Category.assoc, morphismRestrict_ι_assoc, Category.assoc, ← Category.assoc f₀ U.ι,
          hf₀_ι, Category.assoc]
        rfl
      rw [this]
      have : SmoothOfRelativeDimension d (UW_in_U.ι ≫ (U.ι ≫ X.obj.hom)) := by
        simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (UW_in_U.ι ≫ (U.ι ≫ X.obj.hom)))
      simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (eOpen.hom ≫ UW_in_U.ι ≫ (U.ι ≫ X.obj.hom)))
    exact AlgebraicGeometry.SmoothOfRelativeDimension.eq_of_nonempty
      (UW_in_Y.ι ≫ (V.ι ≫ X'.obj.hom))
  subst hd_eq
  refine ⟨Y, d', hIntY, hIntXU, hdY, hdXU, f, ιV, hf_comp, ?_⟩
  have hPreY : PreirreducibleSpace V.toScheme := inferInstance
  have hPreU : PreirreducibleSpace U.toScheme := inferInstance
  refine ⟨⟨UW_in_Y, ?_, UW_in_U, ?_, eOpen⟩, ?_⟩
  · exact dense_iff_inter_open.2 fun S hS hSne =>
      (hPreY.isPreirreducible_univ S _ hS UW_in_Y.isOpen
        (hSne.imp fun _ h => ⟨trivial, h⟩) (hUW_in_Y_ne.imp fun _ h => ⟨trivial, h⟩)).imp
        fun _ h => h.2
  · exact dense_iff_inter_open.2 fun S hS hSne =>
      (hPreU.isPreirreducible_univ S _ hS UW_in_U.isOpen
        (hSne.imp fun _ h => ⟨trivial, h⟩) (hUW_in_U_ne.imp fun _ h => ⟨trivial, h⟩)).imp
        fun _ h => h.2
  · show eOpen.hom ≫ UW_in_U.ι ≫ 𝟙 U.toScheme = UW_in_Y.ι ≫ f₀
    rw [Category.comp_id]
    exact morphismRestrict_ι f₀ UW_in_U

/-- On each connected component `U` of `X`, if a Betti cohomology class `a` pulls back to `0` on
the blowup `Bl_Z X` along a smooth nowhere-dense center `Z`, then `a` restricts to `0` on `U`. -/
theorem bettiPull_blowup_component_eq_zero
    (Z X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (i : Z ⟶ X) [IsClosedImmersion i.hom.left]
    (hnd : IsNowhereDense (Set.range i.hom.left.base))
    (c : _root_.ConnectedComponents X.obj.left) :
    let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left c
    let hU : IsClopen (U : Set X.obj.left) :=
      ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, U.isOpen⟩
    ∀ a : bettiCohomology X,
      bettiPull (SmoothProjectiveScheme.blowupHom i) a = 0 →
      bettiPull (clopenSubobject X U hU).hom a = 0 := by
  intro U hU a ha
  obtain ⟨Y, d, _, _, _, _, f, ιV, hf_comp, hbir⟩ :=
    exists_component_birational_blowup Z X i hnd c
  have hinj := bettiPull_injective_of_birational Y (clopenSubobject X U hU).obj d f hbir
  have hpull : bettiPull f (bettiPull (clopenSubobject X U hU).hom a) =
      bettiPull ιV (bettiPull (SmoothProjectiveScheme.blowupHom i) a) := by
    ext p
    rw [bettiPull_apply, bettiPull_apply, bettiPull_apply, bettiPull_apply]
    have h1 : bettiMap (f ≫ (clopenSubobject X U hU).hom) =
        bettiMap (ιV ≫ SmoothProjectiveScheme.blowupHom i) := congrArg bettiMap hf_comp
    rw [bettiMap_comp, bettiMap_comp] at h1
    have h2 := congrArg (fun g : bettiSpace Y ⟶ bettiSpace X =>
      (TopCat.singularCohomologyMap g p).hom (a p)) h1
    simpa [TopCat.singularCohomologyMap_comp] using h2
  apply hinj
  rw [map_zero, hpull, ha, map_zero]

/-- **Axiom (A7)**: pullback along the blowing up of a smooth projective complex scheme in a
smooth nowhere-dense center is injective in rational Betti cohomology. -/
theorem betti_blowupAxiom : bettiFirstChernClassData.BlowupAxiom := by
  intro Z X i _ hnd
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsNoetherian X.obj.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : Finite (_root_.ConnectedComponents X.obj.left) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace
  let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left
  have hU : ∀ c, IsClopen (U c : Set X.obj.left) := fun c =>
    ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, (U c).isOpen⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (_root_.ConnectedComponents X.obj.left)
  have hbij := bettiFirstChernClassData.bijective_pull_clopen betti_coproductAxiom X (Fin n)
    (fun j => U (e.symm j)) (fun j => hU (e.symm j))
    (fun j j' hjj' =>
      Stacks.AlgebraicGeometry.Scheme.disjoint_connectedComponentOpens X.obj.left
        (e.symm.injective.ne hjj'))
    (by
      rw [← Stacks.AlgebraicGeometry.Scheme.iSup_connectedComponentOpens X.obj.left]
      exact e.symm.surjective.iSup_comp fun c => U c)
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  apply hbij.1
  funext j
  change bettiPull (clopenSubobject X (U (e.symm j)) (hU (e.symm j))).hom a =
    bettiPull (clopenSubobject X (U (e.symm j)) (hU (e.symm j))).hom 0
  rw [map_zero]
  exact bettiPull_blowup_component_eq_zero Z X i hnd (e.symm j) a ha

end HodgeAtoms.BettiWeil
