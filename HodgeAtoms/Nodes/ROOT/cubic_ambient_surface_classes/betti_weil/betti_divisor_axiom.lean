module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_blowup_axiom
public import HodgeAtoms.Nodes.«def».line_bundle_section_divisor
public import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionZeroScheme
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.section_divisor_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_pushforward
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.GenericPoints
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.NormalConeClosedImmersion
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.WeilCohomology.ChernClasses.InvertibleTensor
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.GraphCodimension
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedSmoothPullback
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.RingTheory.OrderOfVanishing

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory Opposite
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms.BettiWeil

/-- Cap-cup associativity for a degree-`2` rational singular cohomology class:
`(a ⌣ v) ⌢ x = a ⌢ (v ⌢ x)`. -/
theorem singularCap_singularCup_two (T : TopCat.{0}) {r q m : ℕ} (h0 : r + 2 + q = m)
    (a : T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) r)
    (v : T.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) 2)
    (x : AlgebraicTopology.Singular.Homology ℚ T m) :
    (T.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        (r + 2) q m h0
        (T.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
          r 2 (r + 2) rfl a v)).hom x =
      (T.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        r q (r + q) rfl a).hom
        ((T.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
          2 (r + q) m (by omega) v).hom x) := by
  let I := Injective.under
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj T)
  let ι := Injective.ι
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj T)
  apply (ModuleCat.mono_iff_injective ι).1 inferInstance
  obtain ⟨c, hc⟩ := (T.singularKronecker_bijective ℚ (R := 𝟙_ (ModuleCat.{0} ℚ)) (M := I) q).2 ι
  rw [← hc]
  have h1 := congrArg (fun φ : _ ⟶ I => φ.hom x)
    (TopCat.singularCap_comp_singularKronecker T ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (r + 2) q m h0
      (T.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        r 2 (r + 2) rfl a v) c)
  have h2 := congrArg (fun φ : _ ⟶ I => φ.hom
      ((T.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        2 (r + q) m (by omega) v).hom x))
    (TopCat.singularCap_comp_singularKronecker T ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      r q (r + q) rfl a c)
  have h3 := congrArg (fun φ : _ ⟶ I => φ.hom x)
    (TopCat.singularCap_comp_singularKronecker T ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      2 (r + q) m (by omega) v
      (T.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ I).hom r q (r + q) rfl a c))
  change (T.singularCap ℚ (λ_ _).inv (λ_ _).hom (r + 2) q m h0 _ ≫
      T.singularKronecker ℚ q c).hom x =
    (T.singularCap ℚ (λ_ _).inv (λ_ _).hom r q (r + q) rfl a ≫
      T.singularKronecker ℚ q c).hom _
  rw [h1, h2]
  change (T.singularKronecker (R := 𝟙_ (ModuleCat.{0} ℚ)) (M := I) ℚ m _).hom x =
    (T.singularCap ℚ (λ_ _).inv (λ_ _).hom 2 (r + q) m (by omega) v ≫
      T.singularKronecker (R := 𝟙_ (ModuleCat.{0} ℚ)) (M := I) ℚ (r + q) _).hom x
  rw [h3]
  congr 2
  have hu : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv := by simp [unitors_inv_equal]
  have hcomm := T.singularCup_gradedComm_tensorUnit ℚ
    (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (by simp [unitors_inv_equal])
    (p := 2) (q := r) (n := r + 2) (by omega) v a
  have hsign : ((-1 : ℤ) ^ (2 * r)) •
      T.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        2 r (r + 2) (by omega) v a =
      T.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        2 r (r + 2) (by omega) v a := by
    rw [Even.neg_one_pow ⟨r, by ring⟩, one_zsmul]
  rw [hsign] at hcomm
  rw [hcomm]
  have hassoc : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ▷ 𝟙_ _ ≫
      (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ 𝟙_ (ModuleCat.{0} ℚ) ◁ (λ_ (𝟙_ _)).inv := by
    rw [← leftUnitor_inv_naturality, leftUnitor_tensor_inv]
  have hassocμ : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ I ≫ (λ_ I).hom =
      (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) I).hom ≫
        𝟙_ (ModuleCat.{0} ℚ) ◁ (λ_ I).hom ≫ (λ_ I).hom := by simp
  congr 1
  exact T.singularCup_assoc ℚ hassoc hassocμ (by omega) h0 rfl (by omega) v a c

/-- The rational Betti first Chern class of the structure sheaf `𝒪_X` vanishes. -/
theorem bettiC1OfSheaf_unit_eq_zero (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (hU : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf X.obj.left.ringCatSheaf.property
      (SheafOfModules.unit X.obj.left.ringCatSheaf)) :
    bettiC1OfSheaf X (SheafOfModules.unit X.obj.left.ringCatSheaf) hU = 0 := by
  have hU_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property (SheafOfModules.unit X.obj.left.ringCatSheaf) :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property _).1 hU
  rw [← bettiC1Piece_picardClass X _ hU]
  change bettiC1Piece X
    (picardClassOf X.obj.left (SheafOfModules.unit X.obj.left.ringCatSheaf) hU_ag) = 0
  rw [Stacks.WeilCohomology.picardClassOf_unit hU_ag, map_zero]

/-- For an effective Cartier divisor `D` on a smooth projective integral complex variety `X` of
dimension `k + 1`, the canonical section `1_D ∈ Γ(𝒪_X(D), ⊤)` is nonzero and its native Weil
divisor has coefficient `0` at every codimension-one point outside `D.supportSet`. -/
theorem divisorSheaf_section_ne_zero_and_coeff_zero_outside
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (k : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension (k + 1) X.obj.hom]
    (D : X.obj.left.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property (Stacks.Divisors.divisorSheaf D)) :
    have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left
        (Stacks.Divisors.divisorSheaf D) :=
      toTauCetiInvertible_obj (Stacks.Divisors.divisorSheaf D) hL ▸
        (toTauCetiInvertible (Stacks.Divisors.divisorSheaf D) hL).property
    ∃ hs : Stacks.Divisors.divisorSheafGlobalSection D ≠ 0,
      ∀ E₀ : CodimensionOnePoint X.obj.left, (E₀ : X.obj.left) ∉ D.supportSet →
        WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
          (Stacks.Divisors.divisorSheaf D) (Stacks.Divisors.divisorSheafGlobalSection D) hs) E₀ = 0 := by
  have : Stacks.Divisors.IsEffectiveCartierDivisor D := hD
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsNoetherian X.obj.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : ∀ x : X.obj.left, IsRegularLocalRing (X.obj.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.obj.hom x
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left
      (Stacks.Divisors.divisorSheaf D) :=
    toTauCetiInvertible_obj (Stacks.Divisors.divisorSheaf D) hL ▸
      (toTauCetiInvertible (Stacks.Divisors.divisorSheaf D) hL).property
  have hzero : Stacks.AlgebraicGeometry.zeroScheme X.obj.left (Stacks.Divisors.divisorSheaf D)
      (Stacks.Divisors.divisorSheafGlobalSection D) = D :=
    Stacks.Divisors.zeroScheme_canonicalSection D
  have hs : Stacks.Divisors.divisorSheafGlobalSection D ≠ 0 := by
    intro h0
    have hbot : D = ⊥ := by
      rw [← hzero]
      apply Scheme.IdealSheafData.ext
      funext U
      rw [Stacks.AlgebraicGeometry.zeroScheme_ideal]
      change Ideal.span _ = ⊥
      rw [Ideal.span_eq_bot]
      rintro a ⟨φ, rfl⟩
      rw [h0, map_zero, map_zero]
    have hmem : genericPoint X.obj.left ∈ D.supportSet := by
      rw [hbot, Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
      simp only [Scheme.IdealSheafData.support_bot]
      exact Set.mem_univ _
    exact Stacks.AlgebraicGeometry.notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor
      D hD (by rw [genericPoints_eq_singleton]; rfl) hmem
  refine ⟨hs, fun E₀ hE₀not => ?_⟩
  obtain ⟨V, t, hE₀V⟩ :=
    Scheme.Modules.exists_mem_trivialization (Stacks.Divisors.divisorSheaf D) (E₀ : X.obj.left)
  have : Nonempty V := ⟨⟨E₀, hE₀V⟩⟩
  obtain ⟨_, ⟨W, hWaff, rfl⟩, hE₀W, hWV⟩ :=
    X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open hE₀V V.isOpen
  let Waff : X.obj.left.affineOpens := ⟨W, hWaff⟩
  let iWV : W ⟶ V := homOfLE hWV
  let qV : Γ(Stacks.Divisors.divisorSheaf D, V) :=
    (Stacks.Divisors.divisorSheaf D).presheaf.map (homOfLE le_top).op
      (Stacks.Divisors.divisorSheafGlobalSection D)
  let qW : Γ(Stacks.Divisors.divisorSheaf D, W) :=
    (Stacks.Divisors.divisorSheaf D).presheaf.map (homOfLE le_top).op
      (Stacks.Divisors.divisorSheafGlobalSection D)
  let cV : Γ(X.obj.left, V) :=
    Scheme.Modules.trivializationCoordinate (Stacks.Divisors.divisorSheaf D) t (𝟙 V) qV
  let cW : Γ(X.obj.left, W) :=
    Scheme.Modules.trivializationCoordinate (Stacks.Divisors.divisorSheaf D) t iWV qW
  have hcW_eq : cW = X.obj.left.presheaf.map iWV.op cV := by
    have hres : (Stacks.Divisors.divisorSheaf D).presheaf.map iWV.op qV = qW := by
      dsimp only [qV, qW]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hmap := Scheme.Modules.trivializationCoordinate_map
      (Stacks.Divisors.divisorSheaf D) t (𝟙 V) iWV qV
    simpa only [Category.comp_id, hres] using hmap
  have hDW : D.ideal Waff = Ideal.span ({cW} : Set Γ(X.obj.left, W)) := by
    rw [← hzero, Stacks.AlgebraicGeometry.zeroScheme_ideal]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro a ⟨φ, rfl⟩
      have hq : qW = cW • (Stacks.Divisors.divisorSheaf D).presheaf.map iWV.op
          (Scheme.Modules.trivializationGenerator (Stacks.Divisors.divisorSheaf D) t) :=
        Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          (Stacks.Divisors.divisorSheaf D) t iWV qW
      change φ qW ∈ Ideal.span ({cW} : Set Γ(X.obj.left, W))
      rw [hq, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rintro a rfl
      exact Ideal.subset_span
        ⟨(Scheme.Modules.trivializationCoordinate (Stacks.Divisors.divisorSheaf D) t iWV).toLinearMap,
          rfl⟩
  have hnotZ : (E₀ : X.obj.left) ∉ X.obj.left.zeroLocus (D.ideal Waff : Set Γ(X.obj.left, W)) := by
    rwa [← Scheme.IdealSheafData.mem_supportSet_iff_of_mem hE₀W]
  rw [hDW, Scheme.mem_zeroLocus_iff] at hnotZ
  push Not at hnotZ
  obtain ⟨f, hfspan, hE₀f⟩ := hnotZ
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hfspan
  obtain ⟨r, rfl⟩ := hfspan
  have hunit_f : IsUnit (X.obj.left.presheaf.germ W E₀ hE₀W (cW * r)) :=
    (Scheme.mem_basicOpen X.obj.left (cW * r) E₀ hE₀W).mp hE₀f
  rw [map_mul] at hunit_f
  have hunit_cW : IsUnit (X.obj.left.presheaf.germ W E₀ hE₀W cW) :=
    isUnit_of_mul_isUnit_left hunit_f
  have hunit_cV : IsUnit (X.obj.left.presheaf.germ V E₀ hE₀V cV) := by
    rwa [hcW_eq, TopCat.Presheaf.germ_res_apply] at hunit_cW
  have hcoeff := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff (k := k)
    (X := X.obj) (Stacks.Divisors.divisorSheaf D)
    (Stacks.Divisors.divisorSheafGlobalSection D) hs V t V t E₀ hE₀V hE₀V).1
  rw [hcoeff]
  have hgerm : X.obj.left.germToFunctionField V cV =
      algebraMap (X.obj.left.presheaf.stalk E₀) X.obj.left.functionField
        (X.obj.left.presheaf.germ V E₀ hE₀V cV) :=
    (X.obj.left.algebraMap_germ_eq_germToFunctionField hE₀V cV).symm
  rw [hgerm, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk E₀.property]
  have hring : _root_.Ring.ord (X.obj.left.presheaf.stalk E₀)
      (X.obj.left.presheaf.germ V E₀ hE₀V cV) = 0 :=
    (TauCeti.Ring.ord_eq_zero_iff _).mpr hunit_cV
  rw [hring]
  rfl

/-- Integral version of **Axiom (A4)**: if `X` is smooth projective integral, `D` is an effective
Cartier divisor on `X`, `i : Y ⟶ X` is a closed immersion from a smooth projective scheme `Y`
whose range contains `D.supportSet`, and `i^* a = 0`, then `a ∪ c₁(𝒪_X(D)) = 0`. -/
theorem betti_divisorAxiom_integral
    (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory) (i : Y ⟶ X)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsClosedImmersion i.hom.left]
    (D : X.obj.left.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
        X.obj.left.ringCatSheaf.property (Stacks.Divisors.divisorSheaf D))
    (hsupp : D.supportSet = Set.range i.hom.left.base)
    (a : bettiCohomology X) (ha : bettiPull i a = 0) (p : ℕ) :
    (bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p 2 (p + 2) rfl
        (a p) (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL) = 0 := by
  classical
  have : Stacks.Divisors.IsEffectiveCartierDivisor D := hD
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsProjective Y.obj.hom := bettiIsProjective Y
  have : Smooth X.obj.hom := X.property.1
  have : Smooth Y.obj.hom := Y.property.1
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : LocallyOfFiniteType (Y.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.obj.hom)
  have : IsLocallyNoetherian X.obj.left := inferInstance
  have : IsLocallyNoetherian Y.obj.left := inferInstance
  have : IsSeparated X.obj.hom := inferInstance
  have hSepX : X.obj.left.IsSeparated :=
    ⟨by rw [show terminal.from X.obj.left = X.obj.hom ≫ terminal.from _ from
      terminal.hom_ext _ _]; infer_instance⟩
  have : T2Space (ComplexPoint X.obj) := IsProjective.complexPoint_t2Space
  have : CompactSpace (ComplexPoint X.obj) := IsProjective.complexPoint_compactSpace
  have : SecondCountableTopology (ComplexPoint X.obj) :=
    generalAnalyticLineBundle_finite_type_second_countable X.obj
  by_cases hempty : D.supportSet = ∅
  · have htop : D = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff]
      apply TopologicalSpace.Closeds.ext
      ext x
      change x ∈ D.support ↔ x ∈ (∅ : Set X.obj.left)
      rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support, hempty]
    have hc0 : bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL = 0 := by
      subst htop
      have hU : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
          X.obj.left.ringCatSheaf.property (SheafOfModules.unit X.obj.left.ringCatSheaf) :=
        Stacks.SheafOfModules.isInvertible_unit _ _
      rw [bettiC1OfSheaf_iso X _ _ hL hU (Stacks.Divisors.invertibleSheafTopIsoUnit (X := X.obj.left))]
      exact bettiC1OfSheaf_unit_eq_zero X hU
    rw [hc0, map_zero]
  · have hne : D.supportSet.Nonempty := Set.ne_empty_iff_nonempty.mp hempty
    obtain ⟨d, hd⟩ :=
      AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace X.obj.hom
    have : SmoothOfRelativeDimension d X.obj.hom := hd
    have hdimX : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.obj.hom
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨x, hx⟩ := hne
      have hxgen : x = genericPoint X.obj.left := by
        have hht : Order.height x = 0 := by
          have hle : (Order.height x : WithBot ℕ∞) ≤ Order.krullDim X.obj.left :=
            Order.height_le_krullDim x
          rw [← Scheme.topologicalKrullDim_eq_orderKrullDim, hdimX] at hle
          have : Order.height x ≤ 0 := WithBot.coe_le_coe.mp hle
          exact le_antisymm this bot_le
        have hmem : x ∈ pointsOfDimension X.obj.left (0 : ℤ) :=
          mem_pointsOfDimension.mpr ⟨0, hht, rfl⟩
        exact (mem_pointsOfDimension_iff_eq_genericPoint ℂ hdimX).mp hmem
      rw [hxgen] at hx
      exact Stacks.AlgebraicGeometry.notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor
        D hD (by rw [genericPoints_eq_singleton]; rfl) hx
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
    by_cases hp : p + 2 ≤ 2 * (k + 1)
    · set q := 2 * (k + 1) - (p + 2)
      have hpq : (p + 2) + q = 2 * (k + 1) := by omega
      let hCX := HodgeAtoms.complexChartTauOrientation (k + 1) (ComplexPoint X.obj)
      let : ChartedSpace (Fin (2 * (k + 1)) → ℝ) (ComplexPoint X.obj) := Classical.choose hCX
      let oX := Classical.choose (Classical.choose_spec hCX)
      have hbij := HodgeAtoms.tauCap_capFundamentalClass_bijective (K := ℚ)
        (M := ComplexPoint X.obj) (p + 2) q hpq oX
      apply hbij.1
      dsimp only
      rw [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [← HodgeAtoms.rationalFundamentalClass_eq_coeff (k + 1) X.obj]
      change ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (p + 2) q (2 * (k + 1)) hpq
          ((bettiSpace X).singularCup ℚ (λ_ _).inv (λ_ _).hom p 2 (p + 2) rfl
            (a p) (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL))).hom
          (HodgeAtoms.rationalFundamentalClass (k + 1) X.obj) = 0
      rw [singularCap_singularCup_two (bettiSpace X) hpq (a p)
        (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)
        (HodgeAtoms.rationalFundamentalClass (k + 1) X.obj)]
      let Ltau := toTauCetiInvertible (Stacks.Divisors.divisorSheaf D) hL
      have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left
          (Stacks.Divisors.divisorSheaf D) :=
        toTauCetiInvertible_obj (Stacks.Divisors.divisorSheaf D) hL ▸ Ltau.property
      have hgen : genericPoint X.obj.left ∈ pointsOfDimension X.obj.left ((k + 1 : ℕ) : ℤ) :=
        HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth X.obj (k + 1)
      have hFund : projectiveCycleClass X.obj ((k + 1 : ℕ) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩) =
          HodgeAtoms.rationalFundamentalClass (k + 1) X.obj := by
        rw [← HodgeAtoms.integralCycleClass_apply]
        exact HodgeAtoms.integralCycleClass_genericPoint X.obj (k + 1) hgen
      have hc1_eq : bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL =
          (HodgeAtoms.integralCoefficientMap (bettiSpace X) 2).hom
            ((HodgeAtoms.cochainModelComparison ℤ (bettiSpace X) 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass X.obj (k + 1) Ltau)) := by
        rw [bettiC1OfSheaf_eq X _ hL hSepX]
        exact HodgeAtoms.rationalFirstChern_eq_of_constantDimension X.obj (k + 1) hSepX Ltau
      have hcap_ch : ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
            2 (2 * k) (2 * (k + 1)) (by omega)
            (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)).hom
            (HodgeAtoms.rationalFundamentalClass (k + 1) X.obj) =
          projectiveCycleClass X.obj (Int.ofNat k)
            ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap ℂ (Stacks.Divisors.divisorSheaf D)
              ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
                HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩) := by
        change ((bettiSpace X).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom 2 (2 * k) (2 * (k + 1)) (by omega)
            (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)).hom
            (HodgeAtoms.rationalFundamentalClass (k + 1) X.obj) = _
        rw [hc1_eq, ← hFund, ← HodgeAtoms.chern_cap_cycle_class X.obj (k + 1) Ltau k
          ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)]
        congr 2
        have hCast : cast (congrArg (fun t => ℚ ⊗[ℤ] ChowGroup X.obj.left t)
            (show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega))
            ((TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
              ((HodgeAtoms.ChernOperators.chernOperator ℂ X.obj.left
                ((InvertibleSheaf.toFixedRankOne X.obj.left).obj Ltau) 1
                ((k + 1 : ℕ) : ℤ)).toIntLinearMap))
              ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
                HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)) =
            (1 : ℚ) ⊗ₜ[ℤ]
              (Eq.mp (congrArg (ChowGroup X.obj.left)
                (show ((k : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (k : ℤ) by omega))
                (HodgeAtoms.ChernOperators.chernOperator ℂ X.obj.left
                  ((InvertibleSheaf.toFixedRankOne X.obj.left).obj Ltau) 1 ((k : ℤ) + 1)
                  (Eq.mp (congrArg (ChowGroup X.obj.left)
                    (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega))
                    (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
                      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)))) := by
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap]
          have hgen' : ∀ (a' b' : ℤ) (h : a' = b') (x : ChowGroup X.obj.left a'),
              cast (congrArg (fun t => ℚ ⊗[ℤ] ChowGroup X.obj.left t) h) ((1 : ℚ) ⊗ₜ[ℤ] x) =
                (1 : ℚ) ⊗ₜ[ℤ] Eq.mp (congrArg (ChowGroup X.obj.left) h) x := by
            rintro a' _ rfl x; rfl
          have hBridge : ∀ (a' b' : ℤ) (hab : a' = b')
              (ha' : a' - ((1 : ℕ) : ℤ) = (k : ℤ))
              (hb' : b' - ((1 : ℕ) : ℤ) = (k : ℤ))
              (w : ChowGroup X.obj.left a'),
              Eq.mp (congrArg (ChowGroup X.obj.left) ha')
                (HodgeAtoms.ChernOperators.chernOperator ℂ X.obj.left
                  ((InvertibleSheaf.toFixedRankOne X.obj.left).obj Ltau) 1 a' w) =
              Eq.mp (congrArg (ChowGroup X.obj.left) hb')
                (HodgeAtoms.ChernOperators.chernOperator ℂ X.obj.left
                  ((InvertibleSheaf.toFixedRankOne X.obj.left).obj Ltau) 1 b'
                  (Eq.mp (congrArg (ChowGroup X.obj.left) hab) w)) := by
            rintro a' _ rfl _ _ w; rfl
          exact (hgen' _ _ (by omega) _).trans
            (congrArg (fun u => (1 : ℚ) ⊗ₜ[ℤ] u) (hBridge _ _ (by omega) (by omega) (by omega) _))
        rw [hCast, HodgeAtoms.incidence_correlator_count_chern_operator_one ℂ X.obj.left Ltau (k : ℤ)]
        congr 1
        have hobj : Ltau.obj = Stacks.Divisors.divisorSheaf D :=
          toTauCetiInvertible_obj (Stacks.Divisors.divisorSheaf D) hL
        have hcap_gen : ∀ (M N : X.obj.left.Modules)
            [hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left M]
            [hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left N]
            (hMN : M = N) (a' b' : ℤ) (hab : a' = b' + 1) (α : cyclesOfDimension X.obj.left a'),
            HodgeAtoms.Chow.ChowGroup.chernCap ℂ M (n := b')
              (Eq.mp (congrArg (ChowGroup X.obj.left) hab) (cycleClass α)) =
            HodgeAtoms.Chow.cyclesChernCap ℂ N
              (Eq.mp (congrArg (fun t => (cyclesOfDimension X.obj.left t : Type 0)) hab) α) := by
          rintro M _ hM hN rfl _ b' rfl α
          exact HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass (k := ℂ) (X := X.obj.left) M α
        have heq_cyc : Eq.mp (congrArg (fun t => (cyclesOfDimension X.obj.left t : Type 0))
            (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega))
            ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ =
            ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ := by
          apply Subtype.ext
          have : ∀ (a' b' : ℤ) (h : a' = b') (c : cyclesOfDimension X.obj.left a'),
              ((Eq.mp (congrArg (fun t => (cyclesOfDimension X.obj.left t : Type 0)) h) c :
                  cyclesOfDimension X.obj.left b') :
                AlgebraicCycle X.obj.left ℤ) = (c : AlgebraicCycle X.obj.left ℤ) := by
            rintro a' _ rfl c; rfl
          exact this _ _ (by omega) _
        exact (hcap_gen Ltau.obj (Stacks.Divisors.divisorSheaf D) hobj _ (k : ℤ) (by omega) _).trans
          (congrArg (HodgeAtoms.Chow.cyclesChernCap ℂ (Stacks.Divisors.divisorSheaf D)) heq_cyc)
      have hcap_eq : ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
            2 (p + q) (2 * (k + 1)) (by omega)
            (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)).hom
            (HodgeAtoms.rationalFundamentalClass (k + 1) X.obj) =
          Eq.mp (congrArg (fun n : ℕ => (AlgebraicTopology.Singular.Homology ℚ (bettiSpace X) n : Type 0))
            (show 2 * k = p + q by omega))
            (projectiveCycleClass X.obj (Int.ofNat k)
              ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap ℂ (Stacks.Divisors.divisorSheaf D)
                ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
                  HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)) := by
        have haux : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂) (h1 : 2 + n₁ = 2 * (k + 1))
            (h2 : 2 + n₂ = 2 * (k + 1)) (v : bettiNatPiece X 2)
            (w : (AlgebraicTopology.Singular.Homology ℚ (bettiSpace X) (2 * (k + 1)) : Type 0)),
            ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
              (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 2 n₂ (2 * (k + 1)) h2 v).hom w =
            Eq.mp (congrArg (fun n : ℕ => (AlgebraicTopology.Singular.Homology ℚ (bettiSpace X) n : Type 0)) h12)
              (((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
                (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom 2 n₁ (2 * (k + 1)) h1 v).hom w) := by
          rintro n₁ _ rfl _ _ _ _; rfl
        rw [haux (2 * k) (p + q) (by omega) (by omega) (by omega), hcap_ch]
      -- Express `cyclesChernCap` as a sum over codimension-1 points in `D.supportSet`
      obtain ⟨hs, hcoeff0⟩ := divisorSheaf_section_ne_zero_and_coeff_zero_outside X k D hD hL
      set WD := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
        (Stacks.Divisors.divisorSheaf D) (Stacks.Divisors.divisorSheafGlobalSection D) hs
      let S : Finset (CodimensionOnePoint X.obj.left) := WD.support
      let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
      let E : Fin (Fintype.card S) → CodimensionOnePoint X.obj.left := fun j => (eS j).val
      have hEinj : Function.Injective E := Subtype.val_injective.comp eS.injective
      have hEcov : ∀ E₀ : CodimensionOnePoint X.obj.left, WeilDivisor.coeff WD E₀ ≠ 0 →
          ∃ j, E j = E₀ := by
        intro E₀ hnz
        have hmem : E₀ ∈ S := (Finsupp.mem_support_iff (f := WD)).mpr hnz
        exact ⟨eS.symm ⟨E₀, hmem⟩, by simp [E]⟩
      have hEdim : ∀ j, (E j : X.obj.left) ∈ pointsOfDimension X.obj.left (k : ℤ) := by
        intro j
        have hco : Order.coheight (E j : X.obj.left) = 1 := (E j).property
        have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
          ℂ (E j : X.obj.left)
        rw [hco, hdimX] at hsum
        have h1 : (1 : ℕ∞) + Order.height (E j : X.obj.left) = ((k + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast hsum
        have hht : Order.height (E j : X.obj.left) = (k : ℕ∞) := by
          cases hhy : Order.height (E j : X.obj.left) with
          | top => rw [hhy, add_top] at h1; exact (ENat.top_ne_natCast _ h1).elim
          | coe r =>
            rw [hhy] at h1
            have hr : 1 + r = k + 1 := by exact_mod_cast h1
            have : r = k := by omega
            simp [this]
        exact mem_pointsOfDimension.mpr ⟨k, hht, rfl⟩
      let Ldiv : InvertibleSheaf X.obj.left :=
        ⟨Stacks.Divisors.divisorSheaf D,
          ‹TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.obj.left
            (Stacks.Divisors.divisorSheaf D)›⟩
      have hsum_ch := HodgeAtoms.cyclesChernCap_eq_sum_sectionDivisor k X.obj Ldiv
        (Stacks.Divisors.divisorSheafGlobalSection D) hs hgen (Fintype.card S) E hEinj hEcov hEdim
      -- Show that capping `a p` with the cycle class of each `E j` vanishes
      have hpoint_zero : ∀ j : Fin (Fintype.card S),
          ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (2 * k) (by omega) (a p)).hom
            (projectiveCycleClass X.obj (Int.ofNat k)
              ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.obj.left) 1,
                HodgeAtoms.Chow.single_mem_cyclesOfDimension (hEdim j)⟩)) = 0 := by
        intro j
        have hnz : WeilDivisor.coeff WD (E j) ≠ 0 :=
          (Finsupp.mem_support_iff (f := WD)).mp (eS j).property
        have hmemD : (E j : X.obj.left) ∈ D.supportSet := by
          by_contra hnot
          exact hnz (hcoeff0 (E j) hnot)
        obtain ⟨y₀, hy₀⟩ := hsupp ▸ hmemD
        let cY : _root_.ConnectedComponents Y.obj.left := ConnectedComponents.mk y₀
        let W : Y.obj.left.Opens :=
          Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens Y.obj.left cY
        have hWclopen : IsClopen (W : Set Y.obj.left) :=
          ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens Y.obj.left cY, W.isOpen⟩
        let YW := (clopenSubobject Y W hWclopen).obj
        let jW : YW ⟶ Y := (clopenSubobject Y W hWclopen).hom
        let f : YW ⟶ X := jW ≫ i
        have : PreconnectedSpace YW.obj.left :=
          Stacks.Chow.preconnectedSpace_connectedComponentOpens cY
        have : Nonempty YW.obj.left := ⟨⟨y₀, rfl⟩⟩
        have : ConnectedSpace YW.obj.left := ConnectedSpace.mk ‹Nonempty YW.obj.left›
        have : Smooth YW.obj.hom := YW.property.1
        have : AlgebraicGeometry.IsIntegral YW.obj.left :=
          Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace YW.obj.hom
        have : AlgebraicGeometry.IsProjective YW.obj.hom := bettiIsProjective YW
        have : IsClosedImmersion jW.hom.left :=
          Stacks.WeilCohomology.isClosedImmersion_ι_of_isClopen hWclopen
        have : IsClosedImmersion f.hom.left := IsClosedImmersion.comp jW.hom.left i.hom.left
        have hf_gen : f.hom.left.base (genericPoint YW.obj.left) = (E j : X.obj.left) := by
          have hspec : f.hom.left.base (genericPoint YW.obj.left) ⤳ (E j : X.obj.left) := by
            have h1 : genericPoint YW.obj.left ⤳ (⟨y₀, rfl⟩ : YW.obj.left) :=
              genericPoint_specializes _
            have h2 := h1.map f.hom.left.continuous
            have hfy : f.hom.left.base ⟨y₀, rfl⟩ = (E j : X.obj.left) := hy₀
            rwa [hfy] at h2
          have hne_gen : f.hom.left.base (genericPoint YW.obj.left) ≠ genericPoint X.obj.left := by
            intro heq
            have hmemR : f.hom.left.base (genericPoint YW.obj.left) ∈ Set.range i.hom.left.base :=
              ⟨jW.hom.left.base (genericPoint YW.obj.left), rfl⟩
            rw [← hsupp, heq] at hmemR
            exact Stacks.AlgebraicGeometry.notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor
              D hD (by rw [genericPoints_eq_singleton]; rfl) hmemR
          -- With `hspec` and `hne_gen` and `Order.coheight (E j) = 1`:
          have hle : (E j : X.obj.left) ≤ f.hom.left.base (genericPoint YW.obj.left) :=
            Scheme.le_iff_specializes.mpr hspec
          by_contra hneq
          have hlt : (E j : X.obj.left) < f.hom.left.base (genericPoint YW.obj.left) :=
            lt_iff_le_not_ge.mpr ⟨hle, fun hge =>
              hneq (hspec.antisymm (Scheme.le_iff_specializes.mp hge)).eq⟩
          have hlt2 : f.hom.left.base (genericPoint YW.obj.left) < genericPoint X.obj.left :=
            lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),
              fun hge => hne_gen ((genericPoint_specializes _).antisymm
                (Scheme.le_iff_specializes.mp hge)).eq.symm⟩
          have h2le : (2 : ℕ∞) ≤ Order.coheight (E j : X.obj.left) := by
            have hco_gen : Order.coheight (genericPoint X.obj.left) = 0 := by
              have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
                ℂ (genericPoint X.obj.left)
              obtain ⟨r, hr, hrk⟩ := mem_pointsOfDimension.mp hgen
              have hr' : r = k + 1 := by exact_mod_cast hrk
              rw [hr, hr', hdimX] at hsum
              have h1 : Order.coheight (genericPoint X.obj.left) + ((k + 1 : ℕ) : ℕ∞) =
                  ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hsum
              cases hc : Order.coheight (genericPoint X.obj.left) with
              | top => rw [hc, top_add] at h1; exact (ENat.top_ne_natCast _ h1).elim
              | coe m =>
                rw [hc] at h1
                have hm : m + (k + 1) = k + 1 := by exact_mod_cast h1
                have : m = 0 := by omega
                simp [this]
            have hlt_co1 : Order.coheight (genericPoint X.obj.left) <
                Order.coheight (f.hom.left.base (genericPoint YW.obj.left)) :=
              Order.coheight_strictAnti hlt2 (by rw [hco_gen]; exact WithTop.coe_lt_top 0)
            have h1 : (1 : ℕ∞) ≤ Order.coheight (f.hom.left.base (genericPoint YW.obj.left)) :=
              Order.one_le_iff_pos.mpr (lt_of_le_of_lt bot_le hlt_co1)
            have hlt_co2 : Order.coheight (f.hom.left.base (genericPoint YW.obj.left)) <
                Order.coheight (E j : X.obj.left) :=
              Order.coheight_strictAnti hlt
                (lt_of_le_of_lt (Order.coheight_anti hle)
                  (by rw [(E j).property]; exact WithTop.coe_lt_top 1))
            exact Order.add_one_le_of_lt (lt_of_le_of_lt h1 hlt_co2)
          rw [(E j).property] at h2le
          exact absurd h2le (by decide)
        -- Now compute `topologicalKrullDim YW = k`
        have hdimYW : topologicalKrullDim YW.obj.left = (k : WithBot ℕ∞) := by
          have hce := f.hom.left.isClosedEmbedding
          have hord : Order.krullDim YW.obj.left = Order.height (E j : X.obj.left) := by
            have h1 : Order.krullDim YW.obj.left = Order.height (genericPoint YW.obj.left) := by
              rw [Order.height_eq_krullDim_Iic]
              let eIic : Set.Iic (genericPoint YW.obj.left) ≃o YW.obj.left :=
                { toFun := Subtype.val
                  invFun := fun z => ⟨z, Set.mem_Iic.mpr
                    (Scheme.le_iff_specializes.mpr (genericPoint_specializes z))⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_rel_iff' := Iff.rfl }
              exact (Order.krullDim_eq_of_orderIso eIic).symm
            rw [h1, Order.height_eq_krullDim_Iic, Order.height_eq_krullDim_Iic]
            let eF : Set.Iic (genericPoint YW.obj.left) ≃o Set.Iic (E j : X.obj.left) :=
              { toFun := fun z => ⟨f.hom.left.base z.val, Set.mem_Iic.mpr (by
                  rw [← hf_gen]
                  exact Scheme.le_iff_specializes.mpr
                    ((Scheme.le_iff_specializes.mp z.property).map f.hom.left.continuous))⟩
                invFun := fun w =>
                  have hw_mem : w.val ∈ Set.range f.hom.left.base := by
                    have hcl : w.val ∈ closure {f.hom.left.base (genericPoint YW.obj.left)} := by
                      rw [hf_gen]
                      exact specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp w.property)
                    exact hce.isClosed_range.closure_subset_iff.mpr
                      (Set.singleton_subset_iff.mpr ⟨genericPoint YW.obj.left, rfl⟩) hcl
                  ⟨hw_mem.choose, Set.mem_Iic.mpr
                    (Scheme.le_iff_specializes.mpr (genericPoint_specializes _))⟩
                left_inv := fun z => Subtype.ext (hce.injective
                  (by
                    have hw_mem : f.hom.left.base z.val ∈ Set.range f.hom.left.base := ⟨z.val, rfl⟩
                    exact hw_mem.choose_spec))
                right_inv := fun w => Subtype.ext (by
                  have hw_mem : w.val ∈ Set.range f.hom.left.base := by
                    have hcl : w.val ∈ closure {f.hom.left.base (genericPoint YW.obj.left)} := by
                      rw [hf_gen]
                      exact specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp w.property)
                    exact hce.isClosed_range.closure_subset_iff.mpr
                      (Set.singleton_subset_iff.mpr ⟨genericPoint YW.obj.left, rfl⟩) hcl
                  exact hw_mem.choose_spec)
                map_rel_iff' := fun {a1 a2} => by
                  change f.hom.left.base a1.val ≤ f.hom.left.base a2.val ↔ a1.val ≤ a2.val
                  rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
                  exact hce.toIsInducing.specializes_iff }
            exact Order.krullDim_eq_of_orderIso eF
          rw [Scheme.topologicalKrullDim_eq_orderKrullDim, hord]
          obtain ⟨r, hr, hrk⟩ := mem_pointsOfDimension.mp (hEdim j)
          have : r = k := by exact_mod_cast hrk
          rw [hr, this]; rfl
        have : SmoothOfRelativeDimension k YW.obj.hom :=
          TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq YW.obj.hom hdimYW
        have : LocallyOfFiniteType (YW.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
          inferInstanceAs (LocallyOfFiniteType YW.obj.hom)
        have hres1 : f.hom.left.residueDegree (genericPoint YW.obj.left) = 1 :=
          (Scheme.Hom.residueDegree_eq_of_comp_eq (g := f.hom.left) (j := 𝟙 X.obj.left)
            (i := f.hom.left) (f := 𝟙 X.obj.left) rfl (genericPoint YW.obj.left)).trans (by
              rw [Scheme.Hom.residueDegree_eq_one_iff]
              exact ConcreteCategory.bijective_of_isIso _)
        have hcls := HodgeAtoms.integralCycleClass_point (Z := YW.obj) (Y := X.obj) f.hom k
          (hEdim j) hf_gen hres1
        change ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (2 * k) (by omega) (a p)).hom
            (projectiveCycleClass X.obj (k : ℤ)
              ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.obj.left) 1,
                HodgeAtoms.Chow.single_mem_cyclesOfDimension (hEdim j)⟩)) = 0
        rw [← HodgeAtoms.integralCycleClass_apply, hcls]
        have hmap_eq : AlgebraicGeometry.complexAnalytification.map f.hom = bettiMap f := rfl
        rw [hmap_eq]
        change ((bettiSpace X).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom p q (2 * k) (by omega) (a p)).hom
            (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (bettiMap f)
              (HodgeAtoms.rationalFundamentalClass k YW.obj)) = 0
        rw [← HodgeAtoms.homologyMap_singularCap_pullback_all ℚ (bettiMap f)
          (q := p) (m := q) (n := 2 * k) (by omega)
          (a p) (HodgeAtoms.rationalFundamentalClass k YW.obj)]
        have hpull0 : (TopCat.singularCohomologyMap (bettiMap f) p).hom (a p) = 0 := by
          rw [← bettiPull_apply]
          have hf_pull : bettiPull f a = 0 := by
            ext r
            rw [bettiPull_apply, DirectSum.zero_apply]
            have h1 : bettiMap f = bettiMap jW ≫ bettiMap i := bettiMap_comp jW i
            rw [h1, TopCat.singularCohomologyMap_comp]
            change (TopCat.singularCohomologyMap (bettiMap jW) r).hom
              ((TopCat.singularCohomologyMap (bettiMap i) r).hom (a r)) = 0
            rw [← bettiPull_apply, ha, DirectSum.zero_apply, map_zero]
          rw [hf_pull]; rfl
        rw [hpull0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      -- Assemble the sum
      have hcap_zero : ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
            p q (2 * k) (by omega) (a p)).hom
            (projectiveCycleClass X.obj (Int.ofNat k)
              ((1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap ℂ (Stacks.Divisors.divisorSheaf D)
                ⟨Function.locallyFinsuppWithin.single (genericPoint X.obj.left) 1,
                  HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩)) = 0 := by
        rw [hsum_ch, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have htmul : ((1 : ℚ) ⊗ₜ[ℤ]
            (WeilDivisor.coeff WD (E j) •
              cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.obj.left) 1,
                HodgeAtoms.Chow.single_mem_cyclesOfDimension (hEdim j)⟩)) =
            WeilDivisor.coeff WD (E j) •
              ((1 : ℚ) ⊗ₜ[ℤ]
                cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.obj.left) 1,
                  HodgeAtoms.Chow.single_mem_cyclesOfDimension (hEdim j)⟩) :=
          TensorProduct.tmul_smul (WeilDivisor.coeff WD (E j)) (1 : ℚ) _
        rw [htmul, map_zsmul, map_zsmul, hpoint_zero j, smul_zero]
      have hcast_cap : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂) (h1 : p + q = n₁) (h2 : p + q = n₂)
          (w : (AlgebraicTopology.Singular.Homology ℚ (bettiSpace X) n₁ : Type 0)),
          ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n₂ h2 (a p)).hom
            (Eq.mp (congrArg (fun n : ℕ => (AlgebraicTopology.Singular.Homology ℚ (bettiSpace X) n : Type 0)) h12) w) =
          ((bettiSpace X).singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n₁ h1 (a p)).hom w := by
        rintro n₁ _ rfl _ _ _; rfl
      rw [hcap_eq, hcast_cap (2 * k) (p + q) (by omega) (by omega) rfl, hcap_zero]
    · have : Subsingleton (bettiNatPiece X (p + 2)) :=
        subsingleton_bettiNatPiece_of_gt X (k + 1) (by omega)
      exact Subsingleton.elim _ _

/-- **Axiom (A4)** for rational Betti cohomology: if `i : Y ⟶ X` is the inclusion of an effective
Cartier divisor `D` with `X` and `Y` smooth projective over `ℂ`, and `i^* a = 0`, then
`a ∪ c₁(𝒪_X(D)) = 0`. -/
theorem betti_divisorAxiom : bettiFirstChernClassData.DivisorAxiom := by
  classical
  intro X Y i D hD e he (a : bettiCohomology X) ha
  have : Stacks.Divisors.IsEffectiveCartierDivisor D := hD
  have : Stacks.Divisors.IsEffectiveCartierDivisor (X := X.obj.left) D := hD
  have : Smooth X.obj.hom := X.property.1
  have : Smooth Y.obj.hom := Y.property.1
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : LocallyOfFiniteType (Y.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.obj.hom)
  have : IsClosedImmersion i.hom.left := by
    change IsClosedImmersion ((toScheme ℂ).map i)
    rw [← he]
    exact IsClosedImmersion.comp e.hom D.subschemeι
  change bettiPull i a = 0 at ha
  change tateCupLeft (L := ℚ) (bettiFirstChernClassData.cup X) 1 a
      (bettiC1 X (picardClassOf _ (Stacks.Divisors.divisorSheaf D)
        (Stacks.Divisors.isInvertible_divisorSheaf D))) = 0
  have hL : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property (Stacks.Divisors.divisorSheaf D) :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property _).2
      (Stacks.Divisors.isInvertible_divisorSheaf D)
  apply (bettiUntwist (bettiCohomology X) 1).injective
  rw [LinearEquiv.map_zero]
  change bettiUntwist (bettiCohomology X) 1
      (tateTwistMap (L := ℚ) ((LinearMap.mul ℚ (bettiCohomology X)) a) 1
        (bettiC1 X (picardClassOf _ (Stacks.Divisors.divisorSheaf D)
          (Stacks.Divisors.isInvertible_divisorSheaf D)))) = 0
  rw [bettiUntwist_tateTwistMap, bettiUntwist_bettiC1]
  change a * DirectSum.of (bettiNatPiece X) 2
      (bettiC1Piece X (Stacks.SheafOfModules.picardClass _ _ (Stacks.Divisors.divisorSheaf D) hL)) = 0
  rw [bettiC1Piece_picardClass]
  -- Check component by component on connected components of `X`
  have hcomp : ∀ c : _root_.ConnectedComponents X.obj.left,
      let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left c
      let hU : IsClopen (U : Set X.obj.left) :=
        ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, U.isOpen⟩
      bettiPull (clopenSubobject X U hU).hom
        (a * DirectSum.of (bettiNatPiece X) 2
          (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) = 0 := by
    intro c
    let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left c
    let hU : IsClopen (U : Set X.obj.left) :=
      ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, U.isOpen⟩
    let XU := (clopenSubobject X U hU).obj
    let ιU : XU ⟶ X := (clopenSubobject X U hU).hom
    have : PreconnectedSpace XU.obj.left :=
      Stacks.Chow.preconnectedSpace_connectedComponentOpens c
    have : Nonempty XU.obj.left := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      exact ⟨⟨x, rfl⟩⟩
    have : ConnectedSpace XU.obj.left := ConnectedSpace.mk ‹Nonempty XU.obj.left›
    have : Smooth XU.obj.hom := XU.property.1
    have : AlgebraicGeometry.IsIntegral XU.obj.left :=
      Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace XU.obj.hom
    let DU : XU.obj.left.IdealSheafData := D.comap ιU.hom.left
    have : Flat ιU.hom.left := inferInstanceAs (Flat U.ι)
    have hpb : Stacks.Divisors.IsPullbackDefined ιU.hom.left D :=
      Stacks.Divisors.isPullbackDefined_of_flat ιU.hom.left D hD
    have hDU : Stacks.Divisors.IsEffectiveCartierDivisor DU := hpb
    have : Stacks.Divisors.IsEffectiveCartierDivisor DU := hDU
    have hLU : Stacks.SheafOfModules.IsInvertible XU.obj.left.presheaf
        XU.obj.left.ringCatSheaf.property (Stacks.Divisors.divisorSheaf DU) :=
      (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
        XU.obj.left.presheaf XU.obj.left.ringCatSheaf.property _).2
        (Stacks.Divisors.isInvertible_divisorSheaf DU)
    let VY : Y.obj.left.Opens := i.hom.left ⁻¹ᵁ U
    have hVYclopen : IsClopen (VY : Set Y.obj.left) :=
      ⟨hU.1.preimage i.hom.left.continuous, VY.isOpen⟩
    let YU := (clopenSubobject Y VY hVYclopen).obj
    let ιY : YU ⟶ Y := (clopenSubobject Y VY hVYclopen).hom
    let iU_sch : YU.obj.left ⟶ XU.obj.left := i.hom.left.resLE U VY le_rfl
    have hiU_comm : iU_sch ≫ ιU.hom.left = ιY.hom.left ≫ i.hom.left :=
      Scheme.Hom.resLE_comp_ι i.hom.left (le_rfl : VY ≤ i.hom.left ⁻¹ᵁ U)
    let iU : YU ⟶ XU := ObjectProperty.homMk (Over.homMk iU_sch (by
      exact (Category.assoc iU_sch ιU.hom.left X.obj.hom).symm.trans
        ((congrArg (· ≫ X.obj.hom) hiU_comm).trans
          ((Category.assoc ιY.hom.left i.hom.left X.obj.hom).trans
            (congrArg (ιY.hom.left ≫ ·) (Over.w i.hom))))))
    have hiU_sq : iU ≫ ιU = ιY ≫ i :=
      InducedCategory.hom_ext (Over.OverMorphism.ext hiU_comm)
    have : IsClosedImmersion iU.hom.left :=
      Stacks.Conormal.isClosedImmersion_resLE_self i.hom.left U
    have hsuppU : DU.supportSet = Set.range iU.hom.left.base := by
      ext x
      rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
      dsimp only [DU]
      rw [Scheme.IdealSheafData.support_comap]
      change U.ι.base x ∈ D.support ↔ x ∈ Set.range iU_sch.base
      rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
      have hDsupp : D.supportSet = Set.range i.hom.left.base := by
        change D.supportSet = Set.range ((toScheme ℂ).map i).base
        rw [← he]
        ext z
        constructor
        · intro hz
          rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
            ← SetLike.mem_coe, ← D.range_subschemeι] at hz
          obtain ⟨w, hw⟩ := hz
          exact ⟨e.inv.base w, by
            change D.subschemeι.base (e.hom.base (e.inv.base w)) = z
            have : (e.inv ≫ e.hom).base w = w :=
              congrArg (fun g : D.subscheme ⟶ D.subscheme => g.base w) e.inv_hom_id
            change D.subschemeι.base ((e.inv ≫ e.hom).base w) = z
            rw [this, hw]⟩
        · rintro ⟨y, rfl⟩
          rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support,
            ← SetLike.mem_coe, ← D.range_subschemeι]
          exact ⟨e.hom.base y, rfl⟩
      rw [hDsupp]
      constructor
      · rintro ⟨y, hy⟩
        have hyVY : y ∈ VY := by
          change i.hom.left.base y ∈ U
          rw [hy]; exact x.property
        refine ⟨⟨y, hyVY⟩, ?_⟩
        apply Subtype.ext
        have h1 := congrArg (fun g : YU.obj.left ⟶ X.obj.left => g.base ⟨y, hyVY⟩) hiU_comm
        exact h1.trans hy
      · rintro ⟨y, rfl⟩
        exact ⟨VY.ι.base y,
          (congrArg (fun g : YU.obj.left ⟶ X.obj.left => g.base y) hiU_comm).symm⟩
    have haU : bettiPull iU (bettiPull ιU a) = 0 := by
      ext p
      rw [bettiPull_apply, bettiPull_apply, DirectSum.zero_apply]
      have h1 : bettiMap (iU ≫ ιU) = bettiMap (ιY ≫ i) := congrArg bettiMap hiU_sq
      rw [bettiMap_comp, bettiMap_comp] at h1
      have h2 := congrArg (fun g : bettiSpace YU ⟶ bettiSpace X =>
        (TopCat.singularCohomologyMap g p).hom (a p)) h1
      have h3 : (TopCat.singularCohomologyMap (bettiMap iU) p).hom
          ((TopCat.singularCohomologyMap (bettiMap ιU) p).hom (a p)) =
          (TopCat.singularCohomologyMap (bettiMap ιY) p).hom
            ((TopCat.singularCohomologyMap (bettiMap i) p).hom (a p)) := by
        simpa [TopCat.singularCohomologyMap_comp] using h2
      rw [h3, ← bettiPull_apply, ha, DirectSum.zero_apply, map_zero]
    have hc1U : bettiPull ιU (DirectSum.of (bettiNatPiece X) 2
        (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) =
        DirectSum.of (bettiNatPiece XU) 2
          (bettiC1OfSheaf XU (Stacks.Divisors.divisorSheaf DU) hLU) := by
      have hpb_c1 := betti_pullbackAxiom ιU (Stacks.Divisors.divisorSheaf D)
        (Stacks.Divisors.isInvertible_divisorSheaf D)
      have hpb_untw := congrArg (bettiUntwist (bettiCohomology XU) 1) hpb_c1
      rw [bettiUntwist_tateTwistMap, bettiUntwist_bettiC1, bettiUntwist_bettiC1] at hpb_untw
      have hPL : Stacks.SheafOfModules.IsInvertible XU.obj.left.presheaf
          XU.obj.left.ringCatSheaf.property
          ((Scheme.Modules.pullback ιU.hom.left).obj (Stacks.Divisors.divisorSheaf D)) :=
        (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
          XU.obj.left.presheaf XU.obj.left.ringCatSheaf.property _).2
          (isInvertible_pullback_obj _ _ (Stacks.Divisors.isInvertible_divisorSheaf D))
      change bettiPull ιU (DirectSum.of (bettiNatPiece X) 2
          (bettiC1Piece X (Stacks.SheafOfModules.picardClass _ _
            (Stacks.Divisors.divisorSheaf D) hL))) =
        DirectSum.of (bettiNatPiece XU) 2
          (bettiC1Piece XU (Stacks.SheafOfModules.picardClass _ _
            ((Scheme.Modules.pullback ιU.hom.left).obj (Stacks.Divisors.divisorSheaf D)) hPL))
        at hpb_untw
      rw [bettiC1Piece_picardClass, bettiC1Piece_picardClass] at hpb_untw
      refine hpb_untw.trans (congrArg (DirectSum.of (bettiNatPiece XU) 2) ?_)
      exact bettiC1OfSheaf_iso XU _ _ hPL hLU
        (Stacks.Divisors.invertibleSheafPullbackIso (f := ιU.hom.left) D)
    have hc1U_piece : (TopCat.singularCohomologyMap (bettiMap ιU) 2).hom
        (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL) =
        bettiC1OfSheaf XU (Stacks.Divisors.divisorSheaf DU) hLU := by
      have h2 := congrArg (fun z : bettiCohomology XU => z 2) hc1U
      rw [bettiPull_apply, DirectSum.of_eq_same, DirectSum.of_eq_same] at h2
      exact h2
    dsimp only
    rw [← DirectSum.sum_support_of a, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hmul_of : DirectSum.of (bettiNatPiece X) p (a p) *
        DirectSum.of (bettiNatPiece X) 2 (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL) =
        DirectSum.of (bettiNatPiece X) (p + 2)
          ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p 2 (p + 2) rfl
            (a p) (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) :=
      TopCat.of_mul_of_singularCohomology (bettiSpace X) (a p) _
    rw [hmul_of, bettiPull_of]
    have hnat : (TopCat.singularCohomologyMap (bettiMap ιU) (p + 2)).hom
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p 2 (p + 2) rfl
          (a p) (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) =
        (bettiSpace XU).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p 2 (p + 2) rfl
          ((TopCat.singularCohomologyMap (bettiMap ιU) p).hom (a p))
          ((TopCat.singularCohomologyMap (bettiMap ιU) 2).hom
            (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) :=
      (TopCat.singularCup_naturality (bettiMap ιU) ℚ (λ_ _).inv (λ_ _).hom p 2 (p + 2) rfl (a p) _).symm
    rw [hnat, ← bettiPull_apply, hc1U_piece]
    have h0 := betti_divisorAxiom_integral XU YU iU DU hDU hLU hsuppU (bettiPull ιU a) haU p
    rw [h0, map_zero]
  -- Glue across the finitely many connected components of `X`
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : AlgebraicGeometry.IsNoetherian X.obj.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : Finite (_root_.ConnectedComponents X.obj.left) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace
  let U := Stacks.AlgebraicGeometry.Scheme.connectedComponentOpens X.obj.left
  have hU : ∀ c, IsClopen (U c : Set X.obj.left) := fun c =>
    ⟨Stacks.AlgebraicGeometry.Scheme.isClosed_connectedComponentOpens X.obj.left c, (U c).isOpen⟩
  obtain ⟨n, ⟨eC⟩⟩ := Finite.exists_equiv_fin (_root_.ConnectedComponents X.obj.left)
  have hbij := bettiFirstChernClassData.bijective_pull_clopen betti_coproductAxiom X (Fin n)
    (fun j => U (eC.symm j)) (fun j => hU (eC.symm j))
    (fun j j' hjj' =>
      Stacks.AlgebraicGeometry.Scheme.disjoint_connectedComponentOpens X.obj.left
        (eC.symm.injective.ne hjj'))
    (by
      rw [← Stacks.AlgebraicGeometry.Scheme.iSup_connectedComponentOpens X.obj.left]
      exact eC.symm.surjective.iSup_comp fun c => U c)
  apply hbij.1
  funext j
  change bettiPull (clopenSubobject X (U (eC.symm j)) (hU (eC.symm j))).hom
      (a * DirectSum.of (bettiNatPiece X) 2
        (bettiC1OfSheaf X (Stacks.Divisors.divisorSheaf D) hL)) =
    bettiPull (clopenSubobject X (U (eC.symm j)) (hU (eC.symm j))).hom 0
  rw [map_zero]
  exact hcomp (eC.symm j)

end HodgeAtoms.BettiWeil
