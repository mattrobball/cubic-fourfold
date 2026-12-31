module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.shift
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.finsum
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.linear
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The three Fourier images of a master family are compatible with sums which are finite in every
curve degree and bulk monomial. -/
@[blueprint "master_fourier_images_finsum"]
theorem masterFourierImages_finsum
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (M T' : Type) [Nonempty T'] :
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∀ (f : T' → D → M → LocalizedBorelLoopCohomology F ℂ)
      (bx : T' → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : T' → Λ → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : T' → Fin (r - 1) → (Λ × ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      (∀ t, MasterFourierImages X I r hr codimension g M (f t) (bx t) (bt t) (cz t)) →
      (∀ d m, {t : T' | f t d m ≠ 0}.Finite) →
      MasterFourierImages X I r hr codimension g M (fun d m => ∑ᶠ t, f t d m)
        (fun l m z => ∑ᶠ t, bx t l m z) (fun l m z => ∑ᶠ t, bt t l m z)
        (fun j l m z => ∑ᶠ t, cz t j l m z) := by
  letI : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord : D → Λ := fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  refine fun f bx bt cz him hfin => ?_
  rw [masterFourierImages_def]
  classical
  obtain ⟨t0⟩ : Nonempty T' := inferInstance
  have hex : ∀ t, ∃ (exc : Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ))),
      exc.val = LaurentPolynomial.C
        (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) ∧
      FixedDivisorFourierImage FX coord (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
        (fun d m => (masterBorelRestrictionHom X.over I g (f t d m)).1) (bx t) ∧
      FixedDivisorFourierImage Ft coord (0, ![0, 0, 1]) false exc
        (masterNormalFactorXt X.over I g)
        (fun d m => (masterBorelRestrictionHom X.over I g (f t d m)).2.2) (bt t) ∧
      ∃ series : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
        (∀ d m, CenterInverseLambdaExpansion FZ
          (masterBorelRestrictionHom X.over I g (f t d m)).2.1 (series d m)) ∧
        ∀ j (l : Λ × ℤ) m z,
          let term (d : D) := if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
            else 0
          (Function.support term).Finite ∧ cz t j l m z = ∑ᶠ d, term d := by
    intro t
    have ht := him t
    rw [masterFourierImages_def] at ht
    exact ht
  choose exc hexc hX hT series hs hcz using hex
  have hexc_eq : ∀ t, exc t = exc t0 := fun t =>
    Subtype.ext ((hexc t).trans (hexc t0).symm)
  have hT' : ∀ t, FixedDivisorFourierImage Ft coord (0, ![0, 0, 1]) false (exc t0)
      (masterNormalFactorXt X.over I g)
      (fun d m => (masterBorelRestrictionHom X.over I g (f t d m)).2.2) (bt t) := fun t => by
    rw [← hexc_eq t]
    exact hT t
  have hseries_zero : ∀ (t : T') (d : D) (m : M), f t d m = 0 → series t d m = 0 := by
    intro t d m hf
    have h := hs t d m
    rw [hf, map_zero] at h
    exact centerInverseLambdaExpansion_unique FZ _ _ _ h (centerInverseLambdaExpansion_zero FZ)
  have hsuppf : ∀ (d : D) (m : M),
      Function.support (fun t => f t d m) ⊆ ↑(hfin d m).toFinset := by
    intro d m t ht
    rw [Finset.mem_coe]
    exact (Set.Finite.mem_toFinset _).mpr ht
  have hsupps : ∀ (d : D) (m : M),
      Function.support (fun t => series t d m) ⊆ ↑(hfin d m).toFinset := by
    intro d m t ht
    rw [Finset.mem_coe]
    simp only [Function.mem_support] at ht
    exact (Set.Finite.mem_toFinset _).mpr (fun hf => ht (hseries_zero t d m hf))
  have hfinX : ∀ (d : D) (m : M),
      {t : T' | (masterBorelRestrictionHom X.over I g (f t d m)).1 ≠ 0}.Finite :=
    fun d m => (hfin d m).subset fun t ht hf => ht (by simp [hf])
  have hfinT : ∀ (d : D) (m : M),
      {t : T' | (masterBorelRestrictionHom X.over I g (f t d m)).2.2 ≠ 0}.Finite :=
    fun d m => (hfin d m).subset fun t ht hf => ht (by simp [hf])
  have hinj_lat : Function.Injective
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 := by
    have h1 := (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1
    have hfun : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials
        ℂ X.over I r hr codimension _ g).2.1 =
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism.blowupCurveCoordinateHomomorphism
          ℂ X.over I r hr codimension _ g).1 :=
      AddMonoidHom.ext fun δ => by
        rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
          ℂ X.over I r hr codimension _ g δ,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowupCurveCoordinateHomomorphism_apply
            ℂ X.over I r hr codimension _ g δ]
    rw [h1, hfun]
    exact HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective
      ℂ X.over I r hr codimension _ g
  have hinj : Function.Injective coord := by
    intro a b hab
    have h2 : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
        (masterBlowupCurveEquiv X.over I a.val) =
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
          (masterBlowupCurveEquiv X.over I b.val) := hab
    have h3 := hinj_lat h2
    have h4 : a.val = b.val := by
      have h5 := congrArg (⇑(masterBlowupCurveEquiv X.over I).symm) h3
      simpa using h5
    exact Subtype.ext h4
  have hthird : ∀ d : D, (coord d).2 2 = 0 := by
    intro d
    have h1 := (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1
    have hδ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
      ℂ X.over I r hr codimension _ g (masterBlowupCurveEquiv X.over I d.val)
    show ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1
      (masterBlowupCurveEquiv X.over I d.val)).2 2 = 0
    rw [h1]
    exact congrArg (fun u : Λ => u.2 2) hδ
  have hfib_gen : ∀ (step : Λ), step.2 2 = 1 → ∀ l : Λ,
      {u : D × ℤ | coord u.1 + u.2 • step = l}.Finite := by
    intro step hstep l
    have hdet : ∀ u : D × ℤ, coord u.1 + u.2 • step = l →
        u.2 = l.2 2 ∧ coord u.1 = l - (l.2 2) • step := by
      intro u hu
      have hk : u.2 = l.2 2 := by
        have h2 := congrArg (fun v : Λ => v.2 2) hu
        have h2' : (coord u.1).2 2 + u.2 • (step.2 2) = l.2 2 := h2
        rw [hthird, hstep] at h2'
        simpa using h2'
      refine ⟨hk, ?_⟩
      rw [← hk]
      exact eq_sub_iff_add_eq.mpr hu
    by_cases hexd : ∃ d, coord d = l - (l.2 2) • step
    · obtain ⟨d0, hd0⟩ := hexd
      refine (Set.finite_singleton (d0, l.2 2)).subset fun u hu => ?_
      obtain ⟨hk, hd_eq⟩ := hdet u hu
      exact Prod.ext (hinj (hd_eq.trans hd0.symm)) hk
    · refine Set.finite_empty.subset fun u hu => ?_
      exact hexd ⟨u.1, (hdet u hu).2⟩
  have hfibX := hfib_gen (0, ![-1, 0, 1]) (by simp)
  have hfibT := hfib_gen (0, ![0, 0, 1]) (by simp)
  have kX := fixedDivisorFourierImage_finsum FX coord _ true hfibX (fun t => hX t) hfinX
  have kT := fixedDivisorFourierImage_finsum Ft coord _ false hfibT (fun t => hT' t) hfinT
  have hinputX : (fun d m => (masterBorelRestrictionHom X.over I g
        ((fun d m => ∑ᶠ t, f t d m) d m)).1) =
      (fun d m => ∑ᶠ t, (masterBorelRestrictionHom X.over I g (f t d m)).1) := by
    funext d m
    dsimp only
    have hsupp_r : Function.support
        (fun t => (masterBorelRestrictionHom X.over I g (f t d m)).1) ⊆
        ↑(hfin d m).toFinset := by
      intro t ht
      rw [Finset.mem_coe]
      exact (Set.Finite.mem_toFinset _).mpr (fun hf => ht (by simp [hf]))
    rw [finsum_eq_sum_of_support_subset _ (hsuppf d m), map_sum, Prod.fst_sum,
      finsum_eq_sum_of_support_subset _ hsupp_r]
  have hinputT : (fun d m => (masterBorelRestrictionHom X.over I g
        ((fun d m => ∑ᶠ t, f t d m) d m)).2.2) =
      (fun d m => ∑ᶠ t, (masterBorelRestrictionHom X.over I g (f t d m)).2.2) := by
    funext d m
    dsimp only
    have hsupp_r : Function.support
        (fun t => (masterBorelRestrictionHom X.over I g (f t d m)).2.2) ⊆
        ↑(hfin d m).toFinset := by
      intro t ht
      rw [Finset.mem_coe]
      exact (Set.Finite.mem_toFinset _).mpr (fun hf => ht (by simp [hf]))
    rw [finsum_eq_sum_of_support_subset _ (hsuppf d m), map_sum, Prod.snd_sum, Prod.snd_sum,
      finsum_eq_sum_of_support_subset _ hsupp_r]
  have hexp_sum : ∀ (s : Finset T') (x : T' → LocalizedBorelLoopCohomology FZ ℂ)
      (e : T' → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))),
      (∀ t ∈ s, CenterInverseLambdaExpansion FZ (x t) (e t)) →
      CenterInverseLambdaExpansion FZ (∑ t ∈ s, x t) (∑ t ∈ s, e t) := by
    intro s x e
    induction s using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact centerInverseLambdaExpansion_zero FZ
    | insert a s ha ih =>
      intro hh
      simp only [Finset.sum_insert ha]
      have h := centerInverseLambdaExpansion_add_smul FZ _ _ _ _ (1 : ℂ)
        (hh a (Finset.mem_insert_self a s)) (ih fun t ht => hh t (Finset.mem_insert_of_mem ht))
      simpa only [one_smul] using h
  have hseriesSum_exp : ∀ d m, CenterInverseLambdaExpansion FZ
      (masterBorelRestrictionHom X.over I g ((fun d m => ∑ᶠ t, f t d m) d m)).2.1
      (∑ᶠ t, series t d m) := by
    intro d m
    dsimp only
    have hclass : (masterBorelRestrictionHom X.over I g (∑ᶠ t, f t d m)).2.1 =
        ∑ t ∈ (hfin d m).toFinset,
          (masterBorelRestrictionHom X.over I g (f t d m)).2.1 := by
      rw [finsum_eq_sum_of_support_subset _ (hsuppf d m), map_sum, Prod.snd_sum, Prod.fst_sum]
    rw [hclass, finsum_eq_sum_of_support_subset _ (hsupps d m)]
    exact hexp_sum _ _ _ fun t _ => hs t d m
  have hGzero : ∀ j, masterCenterChernGaussian X I r hr codimension j 0 = 0 := by
    intro j
    rw [masterCenterChernGaussian_def]
    show cohomologicalCenterChernGaussian
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
        (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
          (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral _ r _ i⟩) 0 = 0
    rw [show (0 : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))) =
        (0 : ℂ) • 0 from by simp,
      (cohomologicalCenterChernGaussian_linear _ r hr j _).2]
    simp
  have hGadd_coeff : ∀ (j : Fin (r - 1))
      (e1 e2 : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))) (k z : ℤ),
      ((masterCenterChernGaussian X I r hr codimension j (e1 + e2)).coeff k).coeff z =
        ((masterCenterChernGaussian X I r hr codimension j e1).coeff k).coeff z +
          ((masterCenterChernGaussian X I r hr codimension j e2).coeff k).coeff z := by
    intro j e1 e2 k z
    have h1 := congrArg (fun q => (q.coeff k).coeff z)
      (masterCenterChernGaussian_def X I r hr codimension j (e1 + e2))
    have h2 := congrArg (fun q => (q.coeff k).coeff z)
      (masterCenterChernGaussian_def X I r hr codimension j e1)
    have h3 := congrArg (fun q => (q.coeff k).coeff z)
      (masterCenterChernGaussian_def X I r hr codimension j e2)
    rw [h1, h2, h3]
    show ((cohomologicalCenterChernGaussian
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
        (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
          (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral _ r _ i⟩) (e1 + e2)).coeff k).coeff z =
      ((cohomologicalCenterChernGaussian
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
        (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
          (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral _ r _ i⟩) e1).coeff k).coeff z +
      ((cohomologicalCenterChernGaussian
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) r hr j
        (fun i => ⟨LaurentPolynomial.C (algebraicBundleChernClass
          (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral _ r _ i⟩) e2).coeff k).coeff z
    exact ((congrArg (fun q => (q.coeff k).coeff z)
      ((cohomologicalCenterChernGaussian_linear _ r hr j _).1 e1 e2)).trans
      (by rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]))
  have hG_finset : ∀ (s : Finset T')
      (e : T' → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)))
      (j : Fin (r - 1)) (k z : ℤ),
      ((masterCenterChernGaussian X I r hr codimension j (∑ t ∈ s, e t)).coeff k).coeff z =
        ∑ t ∈ s, ((masterCenterChernGaussian X I r hr codimension j (e t)).coeff k).coeff z := by
    intro s e j k z
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : ((masterCenterChernGaussian X I r hr codimension j
          (0 : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)))).coeff k).coeff z =
          0 :=
        (congrArg (fun e => (e.coeff k).coeff z) (hGzero j)).trans
          (by rw [HahnSeries.coeff_zero]; simp)
      exact hz
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (congrArg (fun e' => ((masterCenterChernGaussian X I r hr codimension j
          e').coeff k).coeff z) (Finset.sum_insert ha)).trans
        ((hGadd_coeff j _ _ k z).trans (congrArg₂ (· + ·) rfl ih))
  have hGauss_coeff : ∀ (d : D) (m : M) (j : Fin (r - 1)) (k z : ℤ),
      ((masterCenterChernGaussian X I r hr codimension j (∑ᶠ t, series t d m)).coeff k).coeff z =
        ∑ᶠ t, ((masterCenterChernGaussian X I r hr codimension j (series t d m)).coeff k).coeff z := by
    intro d m j k z
    have hsupp_coeff : Function.support
        (fun t => ((masterCenterChernGaussian X I r hr codimension j
          (series t d m)).coeff k).coeff z) ⊆ ↑(hfin d m).toFinset := by
      intro t ht
      rw [Finset.mem_coe]
      simp only [Function.mem_support] at ht
      refine (Set.Finite.mem_toFinset _).mpr fun hf => ht ?_
      exact (congrArg (fun e => ((masterCenterChernGaussian X I r hr codimension j
          e).coeff k).coeff z) (hseries_zero t d m hf)).trans
        ((congrArg (fun e => (e.coeff k).coeff z) (hGzero j)).trans (by simp))
    exact (congrArg (fun e => ((masterCenterChernGaussian X I r hr codimension j
        e).coeff k).coeff z) (finsum_eq_sum_of_support_subset _ (hsupps d m))).trans
      ((hG_finset _ _ j k z).trans (finsum_eq_sum_of_support_subset _ hsupp_coeff).symm)
  refine ⟨exc t0, hexc t0, ?_, ?_, fun d m => ∑ᶠ t, series t d m, ?_, ?_⟩
  · rw [hinputX]
    exact kX
  · rw [hinputT]
    exact kT
  · intro d m
    dsimp only
    exact hseriesSum_exp d m
  · intro j l m z
    by_cases hexd : ∃ d, coord d = l.1
    · obtain ⟨d0, hd0⟩ := hexd
      have hduniq : ∀ d, coord d = l.1 → d = d0 := fun d hd => hinj (hd.trans hd0.symm)
      constructor
      · show (Function.support (fun d => if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j
              (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0)).Finite
        refine (Set.finite_singleton d0).subset fun d hd => ?_
        by_contra hdne
        simp only [Function.mem_support] at hd
        exact hd (ite_eq_right (fun h => hdne (hduniq d h)))
      · show (∑ᶠ t, cz t j l m z) =
          ∑ᶠ d, (if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j
              (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0)
        calc (∑ᶠ t, cz t j l m z)
            = ∑ᶠ t, ((masterCenterChernGaussian X I r hr codimension j
                (series t d0 m)).coeff l.2).coeff z := by
              refine finsum_congr fun t => ?_
              obtain ⟨-, he⟩ := hcz t j l m z
              rw [he]
              refine (finsum_eq_single _ d0 fun d hd => ?_).trans (ite_eq_left hd0)
              exact ite_eq_right (fun h => hd (hduniq d h))
          _ = ((masterCenterChernGaussian X I r hr codimension j
                (∑ᶠ t, series t d0 m)).coeff l.2).coeff z :=
              (hGauss_coeff d0 m j l.2 z).symm
          _ = (if coord d0 = l.1 then
                ((masterCenterChernGaussian X I r hr codimension j
                  (∑ᶠ t, series t d0 m)).coeff l.2).coeff z else 0) :=
              (ite_eq_left hd0).symm
          _ = ∑ᶠ d, (if coord d = l.1 then
                ((masterCenterChernGaussian X I r hr codimension j
                  (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0) :=
              (finsum_eq_single (fun d => if coord d = l.1 then
                ((masterCenterChernGaussian X I r hr codimension j
                  (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0) d0 fun d hd =>
                ite_eq_right (fun h => hd (hduniq d h))).symm
    · constructor
      · show (Function.support (fun d => if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j
              (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0)).Finite
        refine Set.finite_empty.subset fun d hd => ?_
        simp only [Function.mem_support] at hd
        exact hd (ite_eq_right (fun h => hexd ⟨d, h⟩))
      · show (∑ᶠ t, cz t j l m z) =
          ∑ᶠ d, (if coord d = l.1 then
            ((masterCenterChernGaussian X I r hr codimension j
              (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0)
        calc (∑ᶠ t, cz t j l m z)
            = ∑ᶠ t, (0 : OrdinaryCohomologyRing
                (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ) := by
              refine finsum_congr fun t => ?_
              obtain ⟨-, he⟩ := hcz t j l m z
              rw [he]
              exact (finsum_congr fun d =>
                ite_eq_right (fun h => hexd ⟨d, h⟩)).trans (by simp)
          _ = 0 := by simp
          _ = ∑ᶠ d, (if coord d = l.1 then
                ((masterCenterChernGaussian X I r hr codimension j
                  (∑ᶠ t, series t d m)).coeff l.2).coeff z else 0) := by
              simp only [finsum_congr (g := fun _ => (0 : OrdinaryCohomologyRing
                (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
                (fun d => ite_eq_right (fun h => hexd ⟨d, h⟩)), finsum_zero]

end HodgeAtoms
