module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_points_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_ordinary_stage_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.transverse_betti_gysin_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.api
import TauCeti.AlgebraicTopology.Cohomology.Manifold

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Restriction of the exponent-zero exceptional integrand to the ordinary fibre: the
zeroth cup power is the unit class, so the cup product of the integrand with the pullback
of `β` along `πhat` restricts along `f` to the constant lift of the pullback of `β` along
`π0`, by pullback composition along the finite Borel models. -/
@[blueprint "kirwan_exceptional_zero_integrand_restriction"]
theorem kirwanExceptionalZeroIntegrandRestriction
    {Y Y0 Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y0] [MulAction ℂˣ Y0] [ContinuousSMul ℂˣ Y0]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y0, Y)) (hf : ∀ (t : ℂˣ) (y : Y0), f (t • y) = t • f y)
    (htriv0 : ∀ (t : ℂˣ) (y : Y0), t • y = y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (πhat : C(Y, Z)) (hπhat : ∀ (t : ℂˣ) (y : Y), πhat (t • y) = t • πhat y)
    (π0 : C(Y0, Z)) (hcompat : ∀ y : Y0, πhat (f y) = π0 y)
    (q : ℕ)
    (Pk : (borelApproximation Y q).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) 2)
    (P0 : (TopCat.of Y0).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (β : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    pull (borelApproximationMap f hf q) q
        ((borelApproximation Y q).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * 0) q q (by omega)
          ((singularCohomologyCupPower (borelApproximation Y q) Pk).val 0)
          (pull (borelApproximationMap πhat hπhat q ≫ finiteModelProjection Z htrivZ q) q β)) =
      pull (finiteModelProjection Y0 htriv0 q) q
        ((TopCat.of Y0).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * 0) q q (by omega)
          ((singularCohomologyCupPower (TopCat.of Y0) P0).val 0)
          (pull (TopCat.ofHom π0) q β)) := by
  have hproj_mk : ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (htriv : ∀ (t : ℂˣ) (y : F), t • y = y) (n : ℕ)
      (e : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (y : F),
      finiteModelProjection F htriv n (TauCeti.BalancedProduct.mk ℂˣ e y) = y := by
    intro F _ _ _ htriv n e y
    change TauCeti.MulAction.orbitRelQuotientLift Prod.snd _
      (TauCeti.BalancedProduct.mk ℂˣ e y) = y
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
  have hπcomp : borelApproximationMap f hf q ≫ borelApproximationMap πhat hπhat q ≫
        finiteModelProjection Z htrivZ q =
      finiteModelProjection Y0 htriv0 q ≫ TopCat.ofHom π0 := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Z htrivZ q
        (borelApproximationMap πhat hπhat q
          (borelApproximationMap f hf q (TauCeti.BalancedProduct.mk ℂˣ e y))) =
      TopCat.ofHom π0 (finiteModelProjection Y0 htriv0 q
        (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [borelApproximationMap_mk, borelApproximationMap_mk, hproj_mk, hproj_mk]
    exact hcompat y
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hunit : ∀ (X : TopCat)
      (b : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      X.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * 0) q q (by omega)
        ((X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
          (X.constSingularCocycle ℂ (𝟙 _))) b = b := by
    intro X b
    exact TopCat.singularCup_constSingularCocycle_left X ℂ (e := 𝟙 _) (η := 𝟙 _)
      (by simp) (by simp) (by omega) b
  rw [(singularCohomologyCupPower (borelApproximation Y q) Pk).2.1,
    (singularCohomologyCupPower (TopCat.of Y0) P0).2.1,
    hunit, hunit,
    hcomp_apply, hπcomp, ← hcomp_apply]

/-- Restriction of the stability lift of the plain degree-`q` centre pullback to the
ordinary fibre at stage `s = q + 2`: the pullback along the finite Borel map induced by
`f` at stage `s` of `liftβ`, the inverse of the zero-padding pullback from stage `s` to
stage `q` applied to the stage-`q` pullback of `β` along `πhat`, equals the pullback
along the finite model projection of `Y0` at stage `s` of the pullback of `β` along `π0`.
Stability injectivity on `Y0` reduces this to stage `q`, where it is the exponent-zero
integrand restriction with `Pk = 0` and `P0 = 0`, the zeroth cup powers being the unit. -/
@[blueprint "kirwan_exceptional_zero_stability_restriction"]
theorem kirwanExceptionalZeroStabilityRestriction
    {Y Y0 Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y0] [MulAction ℂˣ Y0] [ContinuousSMul ℂˣ Y0]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y0, Y)) (hf : ∀ (t : ℂˣ) (y : Y0), f (t • y) = t • f y)
    (htriv0 : ∀ (t : ℂˣ) (y : Y0), t • y = y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (πhat : C(Y, Z)) (hπhat : ∀ (t : ℂˣ) (y : Y), πhat (t • y) = t • πhat y)
    (π0 : C(Y0, Z)) (hcompat : ∀ y : Y0, πhat (f y) = π0 y)
    (q : ℕ)
    (β : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    let s := q + 2
    let hs : q ≤ s := by omega
    let liftβ : (borelApproximation Y s).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) q :=
      (LinearEquiv.ofBijective (pull (finiteModelInclusion Y q s hs) q)
        (finiteBorelCohomologyStability Y q s q hs (by omega))).symm
        (pull (borelApproximationMap πhat hπhat q ≫ finiteModelProjection Z htrivZ q) q β)
    pull (borelApproximationMap f hf s) q liftβ =
      pull (finiteModelProjection Y0 htriv0 s) q (pull (TopCat.ofHom π0) q β) := by
  intro s hs liftβ
  have hlift : pull (finiteModelInclusion Y q s hs) q liftβ =
      pull (borelApproximationMap πhat hπhat q ≫ finiteModelProjection Z htrivZ q) q β :=
    LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (pull (finiteModelInclusion Y q s hs) q)
        (finiteBorelCohomologyStability Y q s q hs (by omega))) _
  have hincl : finiteModelInclusion Y0 q s hs ≫ borelApproximationMap f hf s =
      borelApproximationMap f hf q ≫ finiteModelInclusion Y q s hs := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change borelApproximationMap f hf s
        (finiteModelInclusion Y0 q s hs (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y q s hs
        (borelApproximationMap f hf q (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]
  have hproj_incl : finiteModelInclusion Y0 q s hs ≫ finiteModelProjection Y0 htriv0 s =
      finiteModelProjection Y0 htriv0 q := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Y0 htriv0 s
        (finiteModelInclusion Y0 q s hs (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjection Y0 htriv0 q (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk, finiteModelProjection_mk, finiteModelProjection_mk]
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hunit : ∀ (Xq : TopCat)
      (b : Xq.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      Xq.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * 0) q q (by omega)
        ((Xq.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
          (Xq.constSingularCocycle ℂ (𝟙 _))) b = b := by
    intro Xq b
    exact TopCat.singularCup_constSingularCocycle_left Xq ℂ (e := 𝟙 _) (η := 𝟙 _)
      (by simp) (by simp) (by omega) b
  have hstageq : pull (borelApproximationMap f hf q) q
        (pull (borelApproximationMap πhat hπhat q ≫ finiteModelProjection Z htrivZ q) q β) =
      pull (finiteModelProjection Y0 htriv0 q) q (pull (TopCat.ofHom π0) q β) := by
    have hz := kirwanExceptionalZeroIntegrandRestriction f hf htriv0 htrivZ πhat hπhat π0
      hcompat q 0 0 β
    rw [(singularCohomologyCupPower (borelApproximation Y q) 0).2.1,
      (singularCohomologyCupPower (TopCat.of Y0) 0).2.1, hunit, hunit] at hz
    exact hz
  apply (finiteBorelCohomologyStability Y0 q s q hs (by omega)).injective
  show pull (finiteModelInclusion Y0 q s hs) q
        (pull (borelApproximationMap f hf s) q liftβ) =
      pull (finiteModelInclusion Y0 q s hs) q
        (pull (finiteModelProjection Y0 htriv0 s) q (pull (TopCat.ofHom π0) q β))
  rw [hcomp_apply, hincl, ← hcomp_apply, hlift,
    hcomp_apply (finiteModelInclusion Y0 q s hs) (finiteModelProjection Y0 htriv0 s) q
      (pull (TopCat.ofHom π0) q β), hproj_incl]
  exact hstageq

/-- Zeroth cup power with an abstract exponent-zero degree: cupping with the zeroth
power of a degree-two class, where the first degree is propositionally zero and the
result degree is propositionally the second degree, is the cast of the class. -/
@[blueprint "kirwan_exceptional_zero_cup_power_zero_cast"]
theorem kirwanExceptionalZero_cupPowerZero_eq_cast {Y : Type} [TopologicalSpace Y]
    (c : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    {m q a : ℕ} (hm : m = 0) (ha : a = q)
    (b : (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    (TopCat.of Y).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * m) q a (by omega)
        ((singularCohomologyCupPower (TopCat.of Y) c).val m) b =
      cast (congrArg (fun n => ↥((TopCat.of Y).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) ha.symm) b := by
  subst hm
  subst ha
  rw [(singularCohomologyCupPower (TopCat.of Y) c).2.1]
  exact TopCat.singularCup_constSingularCocycle_left (TopCat.of Y) ℂ (e := 𝟙 _) (η := 𝟙 _)
    (by simp) (by simp) (by omega) b

open scoped MonObj in
/-- The Kirwan image of an exponent-zero exceptional slice class, evaluated through
the normalized Betti formula, the special transverse pullback and the stability
restriction, equals the Kunneth specialization of the ordinary stage Gysin image of
the pulled-back centre class; the ordinary stage pair and its projection-square
hypotheses are packaged in the conclusion for the projection step. -/
@[blueprint "kirwan_exceptional_zero_kirwan_eq_espec_gstage"]
theorem kirwanExceptionalZero_kirwan_eq_especGstage
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (q : ℕ) (l : Fin (r - 1)) (hl : l.val = 0) (i : ιZ q) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    ∃ (t2D : T2Space (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)))
      (cptD : CompactSpace (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)))
      (t2B : T2Space (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2)))
      (cptB : CompactSpace (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2)))
      (cDstage : ChartedSpace (Fin (h.ordinaryDivisorDimension + (2 * l.val + q + 2)) → ℂ)
        (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)))
      (cBstage : ChartedSpace (Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ)
        (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2)))
      (hManDstage : IsManifold 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + (2 * l.val + q + 2)) → ℂ) ω
        (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)))
      (hManBstage : IsManifold 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ) ω
        (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2)))
      (hbEmb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + (2 * l.val + q + 2)) → ℂ) 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ) ω
        (⇑(borelApproximationMap (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) (fun _ _ => rfl) (2 * l.val + q + 2))))
      (hjEmbP : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
        (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])))
      (haProj : ContMDiff 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + (2 * l.val + q + 2)) → ℂ) 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2))))
      (hfProj : ContMDiff 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ) 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2))))
      (hcommP : Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) ∘
          ⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) =
        ⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) ∘
          ⇑(borelApproximationMap (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) (fun _ _ => rfl) (2 * l.val + q + 2)))
      (hexactP : Set.range (⇑(borelApproximationMap (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
            (fun _ _ => rfl) (2 * l.val + q + 2))) =
        ⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) ⁻¹'
          Set.range (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])))
      (hNormalP : ∀ p : borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2), ∃ hcarry :
          hbEmb.isImmersion.tangentRange p (by decide) ≤
            (hjEmbP.isImmersion.tangentRange
              (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) p)
              (by decide)).comap
              (mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ)
                𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
                (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) (2 * l.val + q + 2)) p)).toLinearMap,
        Function.Bijective
          ((hbEmb.isImmersion.tangentRange p (by decide)).mapQ
            (hjEmbP.isImmersion.tangentRange
              (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) p)
              (by decide))
            ((mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) → ℂ)
                𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
                (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) (2 * l.val + q + 2)) p)).toLinearMap)
            hcarry)),
    letI := t2D
    letI := cptD
    letI := t2B
    letI := cptB
    letI := cDstage
    letI := cBstage
    letI := hManDstage
    letI := hManBstage
    letI := (complexChartTauOrientation (h.ordinaryDivisorDimension + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).choose
    letI := (complexChartTauOrientation (h.ordinaryAmbientDimension + (2 * l.val + q + 2))
      (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).choose
    (kirwanMapXTilde h (2 * l.val + q + 2)).hom
        ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l i) =
      ((DirectSum.toModule ℂ {j : ℕ // j ≤ (2 * l.val + q + 2) ∧ 2 * j ≤ (2 * l.val + q + 2)}
        H[ComplexPoint Bl[X,I], (2 * l.val + q + 2)]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          ((2 * l.val + q + 2) - 2 * j.1) (2 * j.1) (2 * l.val + q + 2)
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I]))
            ((complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)) : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose (2 * l.val + q + 2) (2 * l.val + q + 2)).symm.toLinearMap) (bettiOrientedGysinPushforward ℂ (2 * (h.ordinaryDivisorDimension + (2 * l.val + q + 2))) (2 * (h.ordinaryAmbientDimension + (2 * l.val + q + 2)))
      (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)) (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))
      (complexChartTauOrientation (h.ordinaryDivisorDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).choose_spec.choose (complexChartTauOrientation (h.ordinaryAmbientDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).choose_spec.choose
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) (2 * l.val + q + 2)), by exact (ConcreteCategory.hom (borelApproximationMap (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) (fun _ _ => rfl) (2 * l.val + q + 2))).continuous⟩)
      (2 * l.val + q) (2 * l.val + q + 2) (by omega) (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) (2 * l.val + q) (pull (TopCat.ofHom (Point.continuousMap (Over.homMk ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) (by
      change ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) ≫
          (I.subschemeι ≫ X.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
      simp only [Category.assoc, ← Limits.pullback.condition_assoc]
      rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]; rfl) : D[X,I] ⟶ Z[X,I]))) (2 * l.val + q)
      (cast (congrArg (fun n => ↥((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (show q = 2 * l.val + q by omega)) (bZ q i)))
)) := by
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X,I]
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  letI := h.ordinaryDivisorSmooth
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryDivisorHausdorff
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryDivisorSecondCountable
  letI := h.ordinaryAmbientSecondCountable
  have hk : 2 * l.val + q = q := by omega
  obtain ⟨bTop, hbTop, hfSpec, πhatSch, hπhatSch, hjb, hcompat, hπhatId⟩ :=
    kirwanExceptionalPointsSquare X I g h
  have hnorm := actualSliceFamily_snd_eq_equivariantPushforward_zero_normalized
    X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q l hl i
  obtain ⟨nd, hdS, hwS, t2Hat, cptHat, t2W, cptW, cHatS, cWStage, hManHat, hManW,
    πhatN, hπhatEvN, hπhatIdN, hClosedHat, hImmHat, hAffN, hEqEquiv, hEqBetti⟩ := hnorm
  letI := hdS
  letI := hwS
  letI := t2Hat
  letI := cptHat
  letI := t2W
  letI := cptW
  letI := cHatS
  letI := cWStage
  letI := hManHat
  letI := hManW
  obtain ⟨t2D, cptD, t2B, cptB, cDstage, cBstage, hbEmb, hjEmbS, hjEmbP, hManDstage,
    hManBstage, hAffOrd, haSpec, hfSpecM, hcommS, hexactS, hNormalS, haProj, hfProj,
    hcommP, hexactP, hNormalP⟩ :=
    kirwanExceptionalOrdinaryStagePair X hX I r hr hcodim g h hDim (2 * l.val + q + 2) nd
      t2Hat cptHat t2W cptW cHatS cWStage hdS hwS hManHat hManW hClosedHat hImmHat
      hAffN bTop hbTop hfSpec hjb
  letI := t2D
  letI := cptD
  letI := t2B
  letI := cptB
  letI := cDstage
  letI := cBstage
  letI := hManDstage
  letI := hManBstage
  haveI : Mono (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := Over.mono_of_mono_left _
  have hπeq : πhatN = πhatSch :=
    (cancel_mono (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)).mp
      (hπhatIdN.trans hπhatId.symm)
  subst hπeq
  have hπOrd : (Over.homMk ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) (by
      change ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) ≫
          (I.subschemeι ≫ X.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
      simp only [Category.assoc, ← Limits.pullback.condition_assoc]
      rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]; rfl) : D[X,I] ⟶ Z[X,I])
      = masterExceptionalProj X I := by
    apply Over.OverMorphism.ext
    change ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) =
      (masterExceptionalProj X I).left
    rw [masterExceptionalProj_left]
  let βz : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q) :=
    cast (congrArg (fun n => ↥((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (show q = 2 * l.val + q by omega)) (bZ q i)
  have hstab := kirwanExceptionalZeroStabilityRestriction bTop hbTop (fun _ _ => rfl)
    (fun _ _ => rfl) (Point.continuousMap πhatN) hπhatEvN
    (Point.continuousMap (masterExceptionalProj X I)) hcompat (2 * l.val + q) βz
  have hcaststage : ∀ {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
      (g : C(Y, Z)) (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y)
      (htriv : ∀ (t : ℂˣ) (z : Z), t • z = z) {a b : ℕ} (h : a = b)
      (y : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b),
      ((h.symm ▸ (pull (borelApproximationMap g hg b ≫ finiteModelProjection Z htriv b) b y)) :
        ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y a)) =
        pull (borelApproximationMap g hg a ≫ finiteModelProjection Z htriv a) a
          (cast (congrArg (fun n => ↥((TopCat.of Z).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h.symm) y) := by
    intro Y Z _ _ _ _ _ _ g hg htriv a b h y
    subst h
    rfl
  set α : (TopCat.of (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q) :=
    ((LinearEquiv.ofBijective
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (2 * l.val + q)).map
        (finiteModelInclusion (ComplexPoint D̂[X,I]) (2 * l.val + q)
          (2 * l.val + q + 2) (by omega)).op).hom
      (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
        (2 * l.val + q + 2) (2 * l.val + q) (by omega) (by omega))).symm
    ((show q = 2 * l.val + q by omega) ▸
      (((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap (Point.continuousMap πhatN) hπhatEvN q ≫
            finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q).hom
          (bZ q i)) : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) q)))) with hαdef
  have hα : α =
      ((LinearEquiv.ofBijective
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (2 * l.val + q)).map
          (finiteModelInclusion (ComplexPoint D̂[X,I]) (2 * l.val + q)
            (2 * l.val + q + 2) (by omega)).op).hom
        (finiteBorelCohomologyStability (ComplexPoint D̂[X,I]) (2 * l.val + q)
          (2 * l.val + q + 2) (2 * l.val + q) (by omega) (by omega))).symm
      (pull (borelApproximationMap (Point.continuousMap πhatN) hπhatEvN
            (2 * l.val + q) ≫
          finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl)
            (2 * l.val + q)) (2 * l.val + q) βz)) := by
    rw [hαdef]
    congr 1
    exact hcaststage (Point.continuousMap πhatN) hπhatEvN (fun _ _ => rfl) hk (bZ q i)
  have hαpull : pull (borelApproximationMap bTop hbTop (2 * l.val + q + 2))
        (2 * l.val + q) α =
      pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl)
          (2 * l.val + q + 2)) (2 * l.val + q)
        (pull (TopCat.ofHom (Point.continuousMap (masterExceptionalProj X I))) (2 * l.val + q) βz) := by
    rw [hα]
    exact hstab
  letI := (complexChartTauOrientation (h.ordinaryDivisorDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).choose
  letI := (complexChartTauOrientation (nd + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).choose
  letI := (complexChartTauOrientation (h.ordinaryAmbientDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).choose
  letI := (complexChartTauOrientation (nd + (2 * l.val + q + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))).choose
  let oPstage := (complexChartTauOrientation (h.ordinaryDivisorDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).choose_spec.choose
  let oHat := (complexChartTauOrientation (nd + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).choose_spec.choose
  let oBstage := (complexChartTauOrientation (h.ordinaryAmbientDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).choose_spec.choose
  let oW := (complexChartTauOrientation (nd + (2 * l.val + q + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))).choose_spec.choose
  set GhatLin : (TopCat.of (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q) →ₗ[ℂ]
      (TopCat.of (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q + 2) :=
    bettiOrientedGysinPushforward ℂ (2 * (nd + (2 * l.val + q + 2))) (2 * (nd + (2 * l.val + q + 2) + 1)) _ _ oHat oW
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant (2 * l.val + q + 2)), hjEmbS.isEmbedding.continuous⟩)
      (2 * l.val + q) (2 * l.val + q + 2) (by omega) with hGhatdef
  set GstageLin : (TopCat.of (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q) →ₗ[ℂ]
      (TopCat.of (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l.val + q + 2) :=
    bettiOrientedGysinPushforward ℂ (2 * (h.ordinaryDivisorDimension + (2 * l.val + q + 2))) (2 * (h.ordinaryAmbientDimension + (2 * l.val + q + 2))) _ _ oPstage oBstage
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) (2 * l.val + q + 2)), hbEmb.isEmbedding.continuous⟩)
      (2 * l.val + q) (2 * l.val + q + 2) (by omega) with hGstagdef
  let especMap :=
    ((DirectSum.toModule ℂ {j : ℕ // j ≤ (2 * l.val + q + 2) ∧ 2 * j ≤ (2 * l.val + q + 2)}
        H[ComplexPoint Bl[X,I], (2 * l.val + q + 2)]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          ((2 * l.val + q + 2) - 2 * j.1) (2 * j.1) (2 * l.val + q + 2)
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I]))
            ((complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)) : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose (2 * l.val + q + 2) (2 * l.val + q + 2)).symm.toLinearMap)
  have hmorphHat : (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant (2 * l.val + q + 2)), hjEmbS.isEmbedding.continuous⟩) =
      borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (2 * l.val + q + 2) := by
    ext x
    rfl
  have hslice : (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l i =
      GhatLin α := by
    rw [hEqBetti, hGhatdef, hmorphHat]
  have hhomS := holomorphicDivisorTransverseCap (h.ordinaryDivisorDimension + (2 * l.val + q + 2)) (nd + (2 * l.val + q + 2))
    (h.ordinaryAmbientDimension + (2 * l.val + q + 2)) (nd + (2 * l.val + q + 2) + 1) (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))
    (⇑(borelApproximationMap bTop hbTop (2 * l.val + q + 2)))
    (⇑(borelApproximationMap
      (Point.continuousMap
        (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
      (fun _ _ => rfl) (2 * l.val + q + 2)))
    (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
      h.analyticInclusion_equivariant (2 * l.val + q + 2)))
    (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)))
    haSpec hfSpecM hbEmb hjEmbS hcommS hexactS hNormalS (2 * l.val + q) (by omega) (by omega) α
  have hbettiS := bettiGysinPullbackTransverse (2 * (h.ordinaryDivisorDimension + (2 * l.val + q + 2)))
    (2 * (nd + (2 * l.val + q + 2))) (2 * (h.ordinaryAmbientDimension + (2 * l.val + q + 2))) (2 * (nd + (2 * l.val + q + 2) + 1))
    (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D̂[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint W[X,I]) (2 * l.val + q + 2))
    oPstage oHat oBstage oW
    (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop (2 * l.val + q + 2)), haSpec.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
        (fun _ _ => rfl) (2 * l.val + q + 2)), hbEmb.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (2 * l.val + q + 2)), hjEmbS.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap g.special)
        hfSpec (2 * l.val + q + 2)), hfSpecM.continuous⟩)
    (2 * l.val + q) (by omega) (by omega) α hhomS
  have hkirw := kirwanMapXTilde_eq_borelRestriction_comp_espec h (2 * l.val + q + 2) hfSpec
  have hkirwApply : ∀ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) (2 * l.val + q + 2)),
      (kirwanMapXTilde h (2 * l.val + q + 2)).hom x =
        especMap ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)).hom x) := by
    intro x
    rw [hkirw]
    rfl
  have hmorphSpec : (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)), hfSpecM.continuous⟩) =
      borelApproximationMap (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2) := by
    ext x
    rfl
  have hmorphLift : (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop (2 * l.val + q + 2)), haSpec.continuous⟩) =
      borelApproximationMap bTop hbTop (2 * l.val + q + 2) := by
    ext x
    rfl
  have hborelRestr : ∀ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) (2 * l.val + q + 2)),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)).hom x =
        pull (borelApproximationMap (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)) (2 * l.val + q + 2) x :=
    fun x => rfl
  refine ⟨t2D, cptD, t2B, cptB, cDstage, cBstage, hManDstage, hManBstage, hbEmb, hjEmbP,
    haProj, hfProj, hcommP, hexactP, hNormalP, ?_⟩
  calc (kirwanMapXTilde h (2 * l.val + q + 2)).hom
        ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l i)
      = especMap ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpec (2 * l.val + q + 2)).hom
          ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l i)) :=
        hkirwApply _
    _ = especMap (GstageLin (pull (borelApproximationMap bTop hbTop (2 * l.val + q + 2)) (2 * l.val + q) α)) := by
          rw [hslice, hborelRestr (GhatLin α), hGhatdef, hGstagdef, ← hmorphSpec, ← hmorphLift]
          exact congrArg especMap hbettiS
    _ = especMap (GstageLin (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) (2 * l.val + q)
          (pull (TopCat.ofHom (Point.continuousMap (masterExceptionalProj X I))) (2 * l.val + q) βz))) :=
          congrArg especMap (congrArg GstageLin hαpull)
    _ = ((DirectSum.toModule ℂ {j : ℕ // j ≤ (2 * l.val + q + 2) ∧ 2 * j ≤ (2 * l.val + q + 2)}
        H[ComplexPoint Bl[X,I], (2 * l.val + q + 2)]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          ((2 * l.val + q + 2) - 2 * j.1) (2 * j.1) (2 * l.val + q + 2)
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I]))
            ((complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)) : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose (2 * l.val + q + 2) (2 * l.val + q + 2)).symm.toLinearMap) (bettiOrientedGysinPushforward ℂ (2 * (h.ordinaryDivisorDimension + (2 * l.val + q + 2))) (2 * (h.ordinaryAmbientDimension + (2 * l.val + q + 2)))
      (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2)) (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))
      (complexChartTauOrientation (h.ordinaryDivisorDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint D[X,I]) (2 * l.val + q + 2))).choose_spec.choose (complexChartTauOrientation (h.ordinaryAmbientDimension + (2 * l.val + q + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (2 * l.val + q + 2))).choose_spec.choose
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) (2 * l.val + q + 2)), by exact (ConcreteCategory.hom (borelApproximationMap (Point.continuousMap (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) (fun _ _ => rfl) (2 * l.val + q + 2))).continuous⟩)
      (2 * l.val + q) (2 * l.val + q + 2) (by omega) (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (2 * l.val + q + 2)) (2 * l.val + q) (pull (TopCat.ofHom (Point.continuousMap (Over.homMk ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) (by
      change ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) ≫
          (I.subschemeι ≫ X.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
      simp only [Category.assoc, ← Limits.pullback.condition_assoc]
      rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]; rfl) : D[X,I] ⟶ Z[X,I]))) (2 * l.val + q)
      (cast (congrArg (fun n => ↥((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (show q = 2 * l.val + q by omega)) (bZ q i)))
)) := by
          rw [hπOrd]

open scoped MonObj in
/-- The exceptional slice classes of exponent zero map to the ordinary divisor Gysin images. -/
@[blueprint "kirwan_basis_images_exceptional_zero"]
theorem kirwanBasisImagesExceptionalZero
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I])))
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1) :
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    let φ : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
    let j : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πScheme := (I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι
    let π : D[X,I] ⟶ Z[X,I] := Over.homMk πScheme (by
      change πScheme ≫ (I.subschemeι ≫ X.hom) =
        I.exceptionalDivisor.subschemeι ≫ (I.blowUpπ ≫ X.hom)
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πScheme, Scheme.IdealSheafData.exceptionalDivisor])
    let D := ComplexPoint D[X,I]
    let B := ComplexPoint Bl[X,I]
    let d := h.ordinaryDivisorDimension
    let n := h.ordinaryAmbientDimension
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    letI : IsProjective X.hom := hX.2
    letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity I).2
    letI : IsClosedImmersion j.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace B := IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    letI : CompactSpace D := (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
    let orientedD := complexChartTauOrientation d D
    let orientedB := complexChartTauOrientation n B
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let push (k : ℕ) := bettiOrientedGysinPushforward ℂ (2 * d) (2 * n) D B
      oD oB (TopCat.ofHom (Point.continuousMap j)) k (k + 2) (by omega)
    ∀ q (l : Fin (r - 1)) i, l.val = 0 →
      let k := 2 * l.val + q
      let pPower := (singularCohomologyCupPower (TopCat.of D) h.p).val l.val
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
        push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl pPower
          (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := by
  intro c φ j πScheme π D B d n orientedD orientedB oD oB push q l i hl k pPower
  have hk : 2 * l.val + q = q := by omega
  have hk_eq : k = q := hk
  have hn_eq : n = d + 1 := hDim
  letI := h.ordinaryDivisorSmooth
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryDivisorHausdorff
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryDivisorSecondCountable
  letI := h.ordinaryAmbientSecondCountable
  letI : IsProjective X.hom := hX.2
  letI : IsProjective (Bl[X,I]).hom :=
    (blowup_projectivity I).2
  letI : IsClosedImmersion j.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  letI : CompactSpace B := IsProjective.complexPoint_compactSpace (X := Bl[X,I])
  letI : CompactSpace D :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  obtain ⟨t2D, cptD, t2B, cptB, cDstage, cBstage, hManDstage, hManBstage, hbEmb, hjEmbP,
    haProj, hfProj, hcommP, hexactP, hNormalP, hstep⟩ :=
    kirwanExceptionalZero_kirwan_eq_especGstage X hX I r hr hcodim g h hDim bX bZ
      hUnitX hUnitZ q l hl i
  letI := t2D
  letI := cptD
  letI := t2B
  letI := cptB
  letI := cDstage
  letI := cBstage
  letI := hManDstage
  letI := hManBstage
  letI := orientedD.choose
  letI := orientedB.choose
  letI := (complexChartTauOrientation (d + (k + 2))
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))).choose
  letI := (complexChartTauOrientation (n + (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))).choose
  set oPstage := (complexChartTauOrientation (d + (k + 2))
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))).choose_spec.choose with hoPstage
  set oBstage := (complexChartTauOrientation (n + (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))).choose_spec.choose with hoBstage
  set GstageLin :=
    bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2))) (2 * (n + (k + 2))) _ _ oPstage oBstage
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) (k + 2)), hbEmb.isEmbedding.continuous⟩)
      k (k + 2) (by omega) with hGstagdef
  set GordLin := push k with hGorddef
  let βz : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    cast (congrArg (fun n => ↥((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) hk.symm) (bZ q i)
  set αord : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k :=
    pull (TopCat.ofHom (Point.continuousMap π)) k βz with hαorddef
  set Dclass : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual) with hDclassdef
  set especK :=
    ((DirectSum.toModule ℂ {j : ℕ // j ≤ k + 2 ∧ 2 * j ≤ k + 2}
        H[ComplexPoint Bl[X,I], k + 2]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (k + 2 - 2 * j.1) (2 * j.1) (k + 2)
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I]))
            Dclass).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose (k + 2) (k + 2)).symm.toLinearMap) with hespecdef
  have hcup0 : ∀ b : (TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) q,
      (TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
          ((singularCohomologyCupPower (TopCat.of D) h.p).val l.val) b =
        cast (congrArg (fun n => ↥((TopCat.of D).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) hk.symm) b :=
    fun b => kirwanExceptionalZero_cupPowerZero_eq_cast h.p (by omega) hk_eq b
  have hcastpull : ∀ {a b : ℕ} (h : a = b) {A B : TopCat} (f : A ⟶ B)
      (y : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b),
      pull f a (cast (congrArg (fun n => ↥(B.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h.symm) y) =
        cast (congrArg (fun n => ↥(A.singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h.symm) (pull f b y) := by
    intro a b h A B f y
    subst h
    rfl
  have hcup : (TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
        pPower (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i)) = αord := by
    rw [hαorddef]
    show (TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
        ((singularCohomologyCupPower (TopCat.of D) h.p).val l.val)
        (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i)) = _
    rw [hcup0]
    exact (hcastpull hk (TopCat.ofHom (Point.continuousMap π)) (bZ q i)).symm
  by_cases hqle : q ≤ 2 * d
  · have hmDk : k ≤ 2 * d := by omega
    have hhomP := holomorphicDivisorTransverseCap (d + (k + 2)) d (n + (k + 2)) n
      (by omega) (by omega)
      (borelApproximation (ComplexPoint D[X,I]) (k + 2)) (ComplexPoint D[X,I])
      (borelApproximation (ComplexPoint Bl[X,I]) (k + 2)) (ComplexPoint Bl[X,I])
      (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2)))
      (⇑(borelApproximationMap
        (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
        (fun _ _ => rfl) (k + 2)))
      (Point.continuousMap
        (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
      (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (k + 2)))
      haProj hfProj hbEmb hjEmbP hcommP hexactP hNormalP k (by omega) hmDk αord
    have hbettiP := bettiGysinPullbackTransverse (2 * (d + (k + 2))) (2 * d)
      (2 * (n + (k + 2))) (2 * n) (by omega) (by omega)
      (borelApproximation (ComplexPoint D[X,I]) (k + 2)) (ComplexPoint D[X,I])
      (borelApproximation (ComplexPoint Bl[X,I]) (k + 2)) (ComplexPoint Bl[X,I])
      oPstage oD oBstage oB
      (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint D[X,I])
        (fun _ _ => rfl) (k + 2)), haProj.continuous⟩)
      (TopCat.ofHom ⟨⇑(borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) (k + 2)), hbEmb.isEmbedding.continuous⟩)
      (TopCat.ofHom ⟨Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]),
        hjEmbP.isEmbedding.continuous⟩)
      (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint Bl[X,I])
        (fun _ _ => rfl) (k + 2)), hfProj.continuous⟩)
      k (by omega) hmDk αord hhomP
    calc (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i)
        = especK (GstageLin (pull (finiteModelProjection (ComplexPoint D[X,I])
            (fun _ _ => rfl) (k + 2)) k αord)) := hstep
      _ = especK (pull (finiteModelProjection (ComplexPoint Bl[X,I])
            (fun _ _ => rfl) (k + 2)) (k + 2) (GordLin αord)) :=
          congrArg especK hbettiP.symm
      _ = GordLin αord :=
          kirwanMapXTilde_spec_projection h (k + 2) Dclass (GordLin αord)
      _ = push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
            pPower (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) :=
          congrArg GordLin hcup.symm
  · have hαord0 : αord = 0 := by
      have hz := TauCeti.isZero_singularCohomology_of_compactSpace
        (R := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (M := ComplexPoint D[X,I])
        (E := Fin (2 * d) → ℝ) (n := 2 * d) (m := k) (by simp) (by omega)
      have hsub := ModuleCat.subsingleton_of_isZero hz
      exact Subsingleton.elim αord 0
    calc (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i)
        = especK (GstageLin (pull (finiteModelProjection (ComplexPoint D[X,I])
            (fun _ _ => rfl) (k + 2)) k αord)) := hstep
      _ = 0 := by
          rw [hαord0]
          simp
      _ = push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
            pPower (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := by
          rw [hcup, hαord0]
          simp

end HodgeAtoms
