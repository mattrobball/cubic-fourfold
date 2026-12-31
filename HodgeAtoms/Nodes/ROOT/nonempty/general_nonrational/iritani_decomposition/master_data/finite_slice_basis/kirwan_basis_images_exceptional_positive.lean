module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_points_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_ordinary_stage_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.transverse_betti_gysin_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.trivial_action_projection_pullback_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.complex_integral_class

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Wbl[" X "," I "]" =>
  Bl[X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S), masterBlowupCentre X I]
local notation "Dhat[" X "," I "]" =>
  Over.mk (((masterBlowupCentre X I).exceptionalDivisor).subschemeι ≫
    (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Restriction of the stage-`k` exceptional integrand to the ordinary fibre: assuming the
stage-2 identification of the Borel class `a` with the constant lift of the ordinary class
`p0` along the equivariant map `f`, the lift of `a` to stage `k = 2 * l + q` restricts along
`f` to the constant lift of `p0`, and the cup product of its `l`-th power with the pullback
of `β` along `πhat` restricts to the constant lift of the ordinary cup product. -/
@[blueprint "kirwan_exceptional_integrand_restriction"]
theorem kirwanExceptionalIntegrandRestriction
    {Y Y0 Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y0] [MulAction ℂˣ Y0] [ContinuousSMul ℂˣ Y0]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y0, Y)) (hf : ∀ (t : ℂˣ) (y : Y0), f (t • y) = t • f y)
    (htriv0 : ∀ (t : ℂˣ) (y : Y0), t • y = y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (πhat : C(Y, Z)) (hπhat : ∀ (t : ℂˣ) (y : Y), πhat (t • y) = t • πhat y)
    (π0 : C(Y0, Z)) (hcompat : ∀ y : Y0, πhat (f y) = π0 y)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (p0 : (TopCat.of Y0).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hstage2 : (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom a =
      pull (finiteModelProjection Y0 htriv0 2) 2 p0)
    (q l : ℕ) (hl : l ≠ 0)
    (β : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    let k := 2 * l + q
    let hk : 2 ≤ k := by omega
    let liftP : (borelApproximation Y 2).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2 →
        (borelApproximation Y k).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2 :=
      (LinearEquiv.ofBijective (pull (finiteModelInclusion Y 2 k hk) 2)
        (finiteBorelCohomologyStability Y 2 k 2 hk (by decide))).symm
    pull (borelApproximationMap f hf k) k
        ((borelApproximation Y k).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          ((singularCohomologyCupPower (borelApproximation Y k) (liftP a)).val l)
          (pull (borelApproximationMap πhat hπhat k ≫ finiteModelProjection Z htrivZ k) q β)) =
      pull (finiteModelProjection Y0 htriv0 k) k
        ((TopCat.of Y0).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          ((singularCohomologyCupPower (TopCat.of Y0) p0).val l)
          (pull (TopCat.ofHom π0) q β)) := by
  intro k hk liftP
  have hlift : ∀ x : borelCohomology (ModuleCat.of ℂ ℂ) Y 2,
      pull (finiteModelInclusion Y 2 k hk) 2 (liftP x) = x := by
    intro x
    exact LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (pull (finiteModelInclusion Y 2 k hk) 2)
        (finiteBorelCohomologyStability Y 2 k 2 hk (by decide))) x
  have hincl : finiteModelInclusion Y0 2 k hk ≫ borelApproximationMap f hf k =
      borelApproximationMap f hf 2 ≫ finiteModelInclusion Y 2 k hk := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change borelApproximationMap f hf k
        (finiteModelInclusion Y0 2 k hk (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelInclusion Y 2 k hk
        (borelApproximationMap f hf 2 (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]
  have hproj_incl : finiteModelInclusion Y0 2 k hk ≫ finiteModelProjection Y0 htriv0 k =
      finiteModelProjection Y0 htriv0 2 := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Y0 htriv0 k
        (finiteModelInclusion Y0 2 k hk (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjection Y0 htriv0 2 (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [finiteModelInclusion_mk, finiteModelProjection_mk, finiteModelProjection_mk]
  have hπcomp : borelApproximationMap f hf k ≫ borelApproximationMap πhat hπhat k ≫
        finiteModelProjection Z htrivZ k =
      finiteModelProjection Y0 htriv0 k ≫ TopCat.ofHom π0 := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Z htrivZ k
        (borelApproximationMap πhat hπhat k
          (borelApproximationMap f hf k (TauCeti.BalancedProduct.mk ℂˣ e y))) =
      TopCat.ofHom π0 (finiteModelProjection Y0 htriv0 k
        (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [borelApproximationMap_mk, borelApproximationMap_mk, finiteModelProjection_mk,
      finiteModelProjection_mk]
    exact hcompat y
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hkey : pull (borelApproximationMap f hf k) 2 (liftP a) =
      pull (finiteModelProjection Y0 htriv0 k) 2 p0 := by
    apply (finiteBorelCohomologyStability Y0 2 k 2 hk (by decide)).injective
    show pull (finiteModelInclusion Y0 2 k hk) 2
        (pull (borelApproximationMap f hf k) 2 (liftP a)) =
      pull (finiteModelInclusion Y0 2 k hk) 2
        (pull (finiteModelProjection Y0 htriv0 k) 2 p0)
    rw [hcomp_apply, hincl, ← hcomp_apply, hlift, hcomp_apply, hproj_incl]
    exact hstage2
  have hpow : ∀ {A B : TopCat} (g : A ⟶ B)
      (P : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (m : ℕ),
      pull g (2 * m) ((singularCohomologyCupPower B P).val m) =
        (singularCohomologyCupPower A (pull g 2 P)).val m := by
    intro A B g P m
    induction m with
    | zero =>
      rw [(singularCohomologyCupPower B P).2.1,
        (singularCohomologyCupPower A (pull g 2 P)).2.1]
      exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle g ℂ (𝟙 _)
    | succ m ih =>
      rw [singularCohomologyCupPower_succ, singularCohomologyCupPower_succ]
      exact (TopCat.singularCup_naturality g ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
        (2 * (m + 1)) (by ring) _ _).symm.trans
        (congrArg (fun z => (A.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
          (2 * (m + 1)) (by ring)) z (pull g 2 P)) ih)
  calc pull (borelApproximationMap f hf k) k
        ((borelApproximation Y k).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          ((singularCohomologyCupPower (borelApproximation Y k) (liftP a)).val l)
          (pull (borelApproximationMap πhat hπhat k ≫ finiteModelProjection Z htrivZ k) q β))
      = (borelApproximation Y0 k).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          (pull (borelApproximationMap f hf k) (2 * l)
            ((singularCohomologyCupPower (borelApproximation Y k) (liftP a)).val l))
          (pull (borelApproximationMap f hf k) q
            (pull (borelApproximationMap πhat hπhat k ≫ finiteModelProjection Z htrivZ k)
              q β)) :=
        (TopCat.singularCup_naturality (borelApproximationMap f hf k) ℂ (λ_ _).inv
          (λ_ _).hom (2 * l) q k rfl _ _).symm
    _ = (borelApproximation Y0 k).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          ((singularCohomologyCupPower (borelApproximation Y0 k)
            (pull (finiteModelProjection Y0 htriv0 k) 2 p0)).val l)
          (pull (finiteModelProjection Y0 htriv0 k) q (pull (TopCat.ofHom π0) q β)) := by
        rw [hpow, hkey, hcomp_apply, hπcomp, ← hcomp_apply]
    _ = pull (finiteModelProjection Y0 htriv0 k) k
        ((TopCat.of Y0).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl
          ((singularCohomologyCupPower (TopCat.of Y0) p0).val l)
          (pull (TopCat.ofHom π0) q β)) := by
        rw [← hpow]
        exact TopCat.singularCup_naturality _ ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl _ _

/-- Stage-two restriction of `h.pHat` along an equivariant lift `b` of the special inclusion
is the finite-model projection pullback of `h.p`. Here the projection is
`finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2` from the index-2 finite
Borel model `borelApproximation (ComplexPoint D[X,I]) 2` (where `E_2` is the nonzero vectors
in `ℂ^3`, the balanced product `E_2 ×_(ℂˣ) Y_D`, and the projection sends `[v, y]` to `y`)
to the complex points of the ordinary exceptional divisor with its trivial action; the
separate second `2` is the cohomology degree. Sign conventions: let `A` be the complexified
exponential-sequence class `complexIntegralClass` of `algebraicLineBundleFirstChernClass`
of the dual ordinary exceptional Cartier line on the ordinary blowup, so `h.p_restriction`
gives `h.p = -j^* A` for the ordinary exceptional inclusion `j`; let `[D]` be
`masterExceptionalDivisorClass X I g`, so
`HodgeAtoms.masterExceptionalDivisorClass_eq_complexIntegralClass` gives `[D] = A` and hence
`j^* [D] = -h.p`. The equality below is `b^* pHat = -q^* j^* [D] = q^* h.p`. -/
@[blueprint "kirwan_exceptional_p_hat_restriction_stage_two"]
theorem kirwanExceptionalPHatRestrictionStageTwo
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Dhat[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Dhat[X,I]
    letI : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Wbl[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Wbl[X,I]
    letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    ∀ (b : C(ComplexPoint D[X,I], ComplexPoint Dhat[X,I]))
      (hb : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), b (t • y) = t • b y)
      (hincl : ∀ y : ComplexPoint D[X,I],
        Point.continuousMap (masterBlowupExceptionalι X I) (b y) =
          Point.continuousMap g.special
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y)),
      (borelRestriction (ModuleCat.of ℂ ℂ) b hb 2).hom h.pHat =
        pull (finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2) 2 h.p := by
  dsimp only []
  intro b hb hincl
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Dhat[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Dhat[X,I]
  letI : ModObj (Grp.X T) Wbl[X,I] :=
    letI := g.action
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Wbl[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Wbl[X,I]
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryAmbientSecondCountable
  have heqJ : ∀ (t : ℂˣ) (y : ComplexPoint Dhat[X,I]),
      Point.continuousMap
          (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
            Dhat[X,I] ⟶ Wbl[X,I]) (t • y) =
        t • Point.continuousMap
          (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
            Dhat[X,I] ⟶ Wbl[X,I]) y := by
    intro t y
    have hh := h.analyticInclusion_equivariant t y
    have hj : (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
          Dhat[X,I] ⟶ Wbl[X,I]) =
        masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom :=
      (masterBlowupExceptionalι_comp_iso X I).symm
    change (t • y) ≫
        (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
          Dhat[X,I] ⟶ Wbl[X,I]) =
      lift (ClosedPointAction.pointsEquiv.symm t)
          (y ≫ (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
            Dhat[X,I] ⟶ Wbl[X,I])) ≫
        ((𝟙 (T).X ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
          (masterBlowupIso X I).hom)
    rw [hj, ← Category.assoc]
    have h' : (t • y) ≫ masterBlowupExceptionalι X I =
        lift (ClosedPointAction.pointsEquiv.symm t)
            (y ≫ masterBlowupExceptionalι X I) ≫
          g.action.smul := hh
    rw [h', Category.assoc,
      ← Category.assoc (lift _ (y ≫ masterBlowupExceptionalι X I ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hspecEq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • x) =
        t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
      (iF := g.special) (by simp)
  have heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupIso X I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        (masterBlowupIso X I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X I).hom) ≫
        ((𝟙 (Grp.X T) ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫
          (masterBlowupIso X I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have heqSpecIso : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        t • Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x := by
    intro t x
    have e1 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) (t • x) =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special (t • x)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom) x =
        Point.continuousMap (masterBlowupIso X I).hom
          (Point.continuousMap g.special x) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hspecEq, heqIso]
  have heqJOrd : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]),
      Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) (t • y) =
        t • Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y :=
    fun _ _ => rfl
  have hcompApply : ∀ {Y1 Y2 Y3 : Type} [TopologicalSpace Y1] [MulAction ℂˣ Y1]
        [ContinuousSMul ℂˣ Y1] [TopologicalSpace Y2] [MulAction ℂˣ Y2]
        [ContinuousSMul ℂˣ Y2] [TopologicalSpace Y3] [MulAction ℂˣ Y3]
        [ContinuousSMul ℂˣ Y3] (f : C(Y2, Y3)) (hf : ∀ (t : ℂˣ) (y : Y2), f (t • y) = t • f y)
        (gmap : C(Y1, Y2)) (hg : ∀ (t : ℂˣ) (y : Y1), gmap (t • y) = t • gmap y)
        (x : borelCohomology (ModuleCat.of ℂ ℂ) Y3 2),
      (borelRestriction (ModuleCat.of ℂ ℂ) gmap hg 2).hom
          ((borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom x) =
        (borelRestriction (ModuleCat.of ℂ ℂ) (f.comp gmap)
          (fun t y => by simp [hg, hf]) 2).hom x := by
    intro Y1 Y2 Y3 _ _ _ _ _ _ _ _ _ f hf gmap hg x
    rw [borelRestriction_comp]
    rfl
  have hpHat : h.pHat =
      - (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I])) heqJ 2).hom
        (equivariantFirstChernClass (ComplexPoint Wbl[X,I])
          (topologicalLineBundleOnPoints Wbl[X,I]
            (g.deformationCartier.toInvertibleSheaf.dual).obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
          h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
          h.analyticDivisor.lift_continuous) :=
    h.pHat_restriction
  have hmaster : masterExceptionalDivisorClass X I g =
      complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
        (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
          g.ordinaryCartier.toInvertibleSheaf.dual) := by
    have hh := masterExceptionalDivisorClass_eq_complexIntegralClass X I g h
    exact hh
  have hdivEq : pull
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
          (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
            g.ordinaryCartier.toInvertibleSheaf.dual)) =
      -h.p := by
    have hp : h.p =
        - pull (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) 2
          (complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
            (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
              g.ordinaryCartier.toInvertibleSheaf.dual)) :=
      h.p_restriction
    rw [hp, neg_neg]
  obtain ⟨-, hspec0, -⟩ :=
    divisorRestrictionClassD_special_center X I r hr g h 0
  have hcomp2 : DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
        (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k => ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X I g))) =
      pull (finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2) 2
        (masterExceptionalDivisorClass X I g) := by
    rw [ordinaryToBorelCohomology_apply_of, ← DirectSum.apply_eq_component]
    exact DirectSum.of_eq_same 2 _
  have hspec : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)) heqSpecIso 2).hom
        (equivariantFirstChernClass (ComplexPoint Wbl[X,I])
          (topologicalLineBundleOnPoints Wbl[X,I]
            (g.deformationCartier.toInvertibleSheaf.dual).obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
          h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
          h.analyticDivisor.lift_continuous) =
      pull (finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2) 2
        (masterExceptionalDivisorClass X I g) :=
    hspec0.trans hcomp2
  have hprojNat : ∀ (a : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          heqJOrd 2).hom
          (pull (finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2) 2 a) =
        pull (finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2) 2
          (pull (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) 2 a) := by
    intro a
    have hnatEq : borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) heqJOrd 2 ≫
        finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2 =
      finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2 ≫
        TopCat.ofHom (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])) := by
      apply ConcreteCategory.hom_ext
      intro x
      refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
      change finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2
          (borelApproximationMap _ heqJOrd 2 (TauCeti.BalancedProduct.mk ℂˣ e y)) =
        Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I])
            (finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2
              (TauCeti.BalancedProduct.mk ℂˣ e y))
      rw [borelApproximationMap_mk, finiteModelProjection_mk, finiteModelProjection_mk]
    have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
        (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
        pull u n (pull v n x) = pull (u ≫ v) n x := by
      intro A B C u v n x
      exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
    show pull (borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          heqJOrd 2) 2
        (pull (finiteModelProjection (ComplexPoint Bl[X,I]) (fun t y => rfl) 2) 2 a) =
      pull (finiteModelProjection (ComplexPoint D[X,I]) (fun t y => rfl) 2) 2
        (pull (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) 2 a)
    rw [hcomp_apply, hnatEq, ← hcomp_apply]
  have hrestrCompEq : ∀
      (hA : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]),
        ((Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I])).comp b) (t • y) =
          t • ((Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I])).comp b) y)
      (hB : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]),
        ((Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)).comp
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) (t • y) =
          t • ((Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)).comp
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) y),
      (borelRestriction (ModuleCat.of ℂ ℂ)
          ((Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I])).comp b) hA 2).hom
          (equivariantFirstChernClass (ComplexPoint Wbl[X,I])
            (topologicalLineBundleOnPoints Wbl[X,I]
              (g.deformationCartier.toInvertibleSheaf.dual).obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
            h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
            h.analyticDivisor.lift_continuous) =
        (borelRestriction (ModuleCat.of ℂ ℂ)
          ((Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)).comp
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) hB 2).hom
          (equivariantFirstChernClass (ComplexPoint Wbl[X,I])
            (topologicalLineBundleOnPoints Wbl[X,I]
              (g.deformationCartier.toInvertibleSheaf.dual).obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
            h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
            h.analyticDivisor.lift_continuous) := by
    intro hA hB
    have hmapEq : borelApproximationMap
          ((Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I])).comp b) hA 2 =
        borelApproximationMap
          ((Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)).comp
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) hB 2 := by
      ext x
      refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
      rw [borelApproximationMap_mk, borelApproximationMap_mk]
      congr 1
      have hj : (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
            Dhat[X,I] ⟶ Wbl[X,I]) =
          masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom :=
        (masterBlowupExceptionalι_comp_iso X I).symm
      have e1 : Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I]) (b y) =
          Point.continuousMap (masterBlowupIso X I).hom
            (Point.continuousMap (masterBlowupExceptionalι X I) (b y)) := by
        rw [hj]
        exact AlgebraicGeometry.Point.map_comp_apply _ _ _
      show Point.continuousMap
            (Over.homMk (masterBlowupCentre X I).exceptionalDivisor.subschemeι rfl :
              Dhat[X,I] ⟶ Wbl[X,I]) (b y) =
          Point.continuousMap (g.special ≫ (masterBlowupIso X I).hom)
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y)
      rw [e1, hincl y]
      exact (AlgebraicGeometry.Point.map_comp_apply _ _ _).symm
    exact congrArg (fun u => pull u 2
      (equivariantFirstChernClass (ComplexPoint Wbl[X,I])
        (topologicalLineBundleOnPoints Wbl[X,I]
          (g.deformationCartier.toInvertibleSheaf.dual).obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
            (g.deformationCartier.toInvertibleSheaf.dual).obj)).Fiber
        h.analyticDivisor.lift h.analyticDivisor.lift_one h.analyticDivisor.lift_mul
        h.analyticDivisor.lift_continuous)) hmapEq
  rw [hpHat, map_neg, hcompApply _ heqJ b hb,
    hrestrCompEq _ (fun t y => by simp [heqJOrd, heqSpecIso]),
    ← hcompApply _ heqSpecIso _ heqJOrd, hspec, hprojNat, hmaster,
    hdivEq, map_neg]
  exact neg_neg _

/-- The positive-exponent exceptional slice classes map to the ordinary divisor Gysin images
with powers of `h.p`, the class given by the stage-two restriction. -/
@[blueprint "kirwan_basis_images_exceptional_positive"]
theorem kirwanBasisImagesExceptionalPositive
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
    ∀ q (l : Fin (r - 1)) i, l.val ≠ 0 →
      let k := 2 * l.val + q
      let pPower := (singularCohomologyCupPower (TopCat.of D) h.p).val l.val
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
        push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl pPower
          (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := by
  intro c φ j πScheme π D B d n orientedD orientedB oD oB push q l i hl k pPower
  letI := h.ordinaryDivisorSmooth
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryDivisorHausdorff
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryDivisorSecondCountable
  letI := h.ordinaryAmbientSecondCountable
  letI : IsProjective X.hom := hX.2
  letI : IsIntegral X.left := hX.1
  letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity I).2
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
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Dhat[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Dhat[X,I]

  obtain ⟨bTop, hbTop, hfSpec, πhatSch, hπhatSch, hjb, hcompat, hπhatId⟩ :=
    kirwanExceptionalPointsSquare X I g h
  have hnorm := actualSliceFamily_snd_eq_equivariantPushforward_pos_normalized
    X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q l hl i
  obtain ⟨nd, hdS, hwS, t2Hat, cptHat, t2W, cptW, cHatS, cWStage, hManHat, hManW,
    πhatN, hπhatEvN, hπhatIdN, hClosedHat, hImmHat, hAffN, hEqBetti⟩ := hnorm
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
  obtain ⟨t2D, cptD, t2B, cptB, cDstage, cBstage, hbEmb, hjEmbS, hjEmbP,
    hManDstage, hManBstage, hAffOrd, haSpec, hfSpecM, hcommS, hexactS, hNormalS,
    haProj, hfProj, hcommP, hexactP, hNormalP⟩ :=
    kirwanExceptionalOrdinaryStagePair X hX I r hr hcodim g h hDim (k + 2) nd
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
  letI : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint D[X,I]) := orientedD.choose
  letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint Bl[X,I]) := orientedB.choose

  haveI : Mono (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) := Over.mono_of_mono_left _
  have hπeq : πhatN = πhatSch :=
    (cancel_mono (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X)).mp
      (hπhatIdN.trans hπhatId.symm)
  subst hπeq
  have hπOrd : π = masterExceptionalProj X I := by
    apply Over.OverMorphism.ext
    change ((I.comapIso I.blowUpπ).hom ≫ Limits.pullback.snd I.blowUpπ I.subschemeι) =
      (masterExceptionalProj X I).left
    rw [masterExceptionalProj_left]
  have hcompatOrd : ∀ y : ComplexPoint D[X,I],
      Point.continuousMap πhatN (bTop y) = Point.continuousMap π y := by
    intro y
    rw [hπOrd]
    exact hcompat y

  have hpHatStageTwo :=
    kirwanExceptionalPHatRestrictionStageTwo X I r hr g h bTop hbTop hjb
  let pLift : (borelApproximation (ComplexPoint Dhat[X,I]) k).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    ((LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion (ComplexPoint Dhat[X,I]) 2 k (by omega)) 2).hom
        (finiteBorelCohomologyStability (ComplexPoint Dhat[X,I]) 2 k 2
        (by omega) (by decide))).symm h.pHat)
  let α0 : (borelApproximation (ComplexPoint Dhat[X,I]) k).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    (borelApproximation (ComplexPoint Dhat[X,I]) k).singularCup ℂ
      (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
      ((singularCohomologyCupPower (borelApproximation (ComplexPoint Dhat[X,I]) k)
        pLift).val l.val)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap (Point.continuousMap πhatN) hπhatEvN k ≫
          finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k)
        q).hom (bZ q i))
  let βOrd : (TopCat.of D).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    (TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l.val) q k rfl
      pPower (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))
  have hStageIntegrand :
      pull (borelApproximationMap bTop hbTop k) k α0 =
        pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) k) k βOrd := by
    simpa [k, pLift, α0, βOrd, pPower, D] using
      (kirwanExceptionalIntegrandRestriction bTop hbTop (fun _ _ => rfl) (fun _ _ => rfl)
        (Point.continuousMap πhatN) hπhatEvN (Point.continuousMap π) hcompatOrd
        h.pHat h.p hpHatStageTwo q l.val (by simpa using hl) (bZ q i))
  let liftEquiv : (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k ≃ₗ[ℂ]
      (borelApproximation (ComplexPoint Dhat[X,I]) k).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion (ComplexPoint Dhat[X,I]) k (k + 2) (by omega)) k).hom
      (finiteBorelCohomologyStability (ComplexPoint Dhat[X,I]) k (k + 2) k
        (by omega) (by omega))
  let e := borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Dhat[X,I]) k (k + 2)
    (by omega)
  let α : (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    e.symm α0
  have hLiftEquiv : e = liftEquiv := by
    apply LinearEquiv.ext
    intro x
    change (borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Dhat[X,I]) k (k + 2)
      (by omega)) x = liftEquiv x
    rw [borelStabilityEquiv_apply]
    dsimp only [liftEquiv]
    rfl
  have hαeq : α = liftEquiv.symm α0 := by
    change e.symm α0 = liftEquiv.symm α0
    exact congrArg (fun E => E.symm α0) hLiftEquiv
  have hαpull :
      pull (borelApproximationMap bTop hbTop (k + 2)) k α =
        pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2)) k βOrd := by
    exact trivialActionProjectionPullbackStability bTop hbTop (fun _ _ => rfl)
      k (k + 2) (by omega) α0 βOrd hStageIntegrand

  letI := (complexChartTauOrientation (d + (k + 2))
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))).choose
  letI := (complexChartTauOrientation (nd + (k + 2))
    (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2))).choose
  letI := (complexChartTauOrientation (n + (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))).choose
  letI := (complexChartTauOrientation (nd + (k + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (k + 2))).choose
  let oPstage := (complexChartTauOrientation (d + (k + 2))
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))).choose_spec.choose
  let oHat := (complexChartTauOrientation (nd + (k + 2))
    (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2))).choose_spec.choose
  let oBstage := (complexChartTauOrientation (n + (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))).choose_spec.choose
  let oW := (complexChartTauOrientation (nd + (k + 2) + 1)
    (borelApproximation (ComplexPoint W[X,I]) (k + 2))).choose_spec.choose
  set GhatLin : (TopCat.of (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k →ₗ[ℂ]
      (TopCat.of (borelApproximation (ComplexPoint W[X,I]) (k + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 2) :=
    bettiOrientedGysinPushforward ℂ (2 * (nd + (k + 2)))
      (2 * (nd + (k + 2) + 1)) _ _ oHat oW
      (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (k + 2)), hjEmbS.isEmbedding.continuous⟩)
      k (k + 2) (by omega) with hGhatdef
  set GstageLin : (TopCat.of (borelApproximation (ComplexPoint D[X,I]) (k + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k →ₗ[ℂ]
      (TopCat.of (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 2) :=
    bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2))) (2 * (n + (k + 2)))
      _ _ oPstage oBstage
      (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap j) (fun _ _ => rfl) (k + 2)), hbEmb.isEmbedding.continuous⟩)
      k (k + 2) (by omega) with hGstagdef
  let Dclass : (TopCat.of B).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    complexIntegralClass (TopCat.of B) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)
  let especMap :=
    ((DirectSum.toModule ℂ {j : ℕ // j ≤ k + 2 ∧ 2 * j ≤ k + 2}
        H[ComplexPoint Bl[X,I], k + 2]
        (fun j => ((TopCat.of B).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          (k + 2 - 2 * j.1) (2 * j.1) (k + 2)
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of B) Dclass).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose (k + 2) (k + 2)).symm.toLinearMap)
  set GordLin := push k with hGorddef
  have hmorphHat : (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (k + 2)), hjEmbS.isEmbedding.continuous⟩) =
      borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant (k + 2) := by
    ext x
    rfl
  have hmorphSpec : (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap g.special) hfSpec (k + 2)), hfSpecM.continuous⟩) =
      borelApproximationMap (Point.continuousMap g.special) hfSpec (k + 2) := by
    ext x
    rfl
  have hmorphLift : (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop (k + 2)),
        haSpec.continuous⟩) = borelApproximationMap bTop hbTop (k + 2) := by
    ext x
    rfl
  have hborelRestr : ∀ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X,I]) (k + 2)),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpec
        (k + 2)).hom x =
        pull (borelApproximationMap (Point.continuousMap g.special) hfSpec (k + 2))
          (k + 2) x := fun x => rfl
  have hslice : c.2.1 q l i = GhatLin α := by
    rw [hEqBetti, hGhatdef, hmorphHat, hαeq]
    rfl
  have hhomS := holomorphicDivisorTransverseCap (d + (k + 2)) (nd + (k + 2))
    (n + (k + 2)) (nd + (k + 2) + 1) (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))
    (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))
    (borelApproximation (ComplexPoint W[X,I]) (k + 2))
    (⇑(borelApproximationMap bTop hbTop (k + 2)))
    (⇑(borelApproximationMap (Point.continuousMap j) (fun _ _ => rfl) (k + 2)))
    (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
      h.analyticInclusion_equivariant (k + 2)))
    (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec (k + 2)))
    haSpec hfSpecM hbEmb hjEmbS hcommS hexactS hNormalS k (by omega) (by omega) α
  have hbettiS := bettiGysinPullbackTransverse (2 * (d + (k + 2)))
    (2 * (nd + (k + 2))) (2 * (n + (k + 2)))
    (2 * (nd + (k + 2) + 1)) (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) (k + 2))
    (borelApproximation (ComplexPoint Dhat[X,I]) (k + 2))
    (borelApproximation (ComplexPoint Bl[X,I]) (k + 2))
    (borelApproximation (ComplexPoint W[X,I]) (k + 2))
    oPstage oHat oBstage oW
    (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop (k + 2)), haSpec.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap j)
      (fun _ _ => rfl) (k + 2)), hbEmb.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap
      (Point.continuousMap (masterBlowupExceptionalι X I))
      h.analyticInclusion_equivariant (k + 2)), hjEmbS.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap g.special)
      hfSpec (k + 2)), hfSpecM.continuous⟩)
    k (by omega) (by omega) α hhomS
  have hkirw := kirwanMapXTilde_eq_borelRestriction_comp_espec h (k + 2) hfSpec
  have hkirwApply : ∀ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint W[X,I]) (k + 2)),
      (kirwanMapXTilde h (k + 2)).hom x =
        especMap ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap g.special) hfSpec (k + 2)).hom x) := by
    intro x
    rw [hkirw]
    rfl
  have hstep : (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
      especMap (GstageLin
        (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2))
          k βOrd)) := by
    calc
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
          especMap ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hfSpec (k + 2)).hom (c.2.1 q l i)) :=
        hkirwApply _
      _ = especMap (GstageLin
          (pull (borelApproximationMap bTop hbTop (k + 2)) k α)) := by
        rw [hslice, hborelRestr (GhatLin α), hGhatdef, hGstagdef,
          ← hmorphSpec, ← hmorphLift]
        exact congrArg especMap hbettiS
      _ = especMap (GstageLin
          (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2))
            k βOrd)) := congrArg especMap (congrArg GstageLin hαpull)

  by_cases hkle : k ≤ 2 * d
  · have hhomP := holomorphicDivisorTransverseCap (d + (k + 2)) d
      (n + (k + 2)) n (by omega) (by omega)
      (borelApproximation (ComplexPoint D[X,I]) (k + 2)) (ComplexPoint D[X,I])
      (borelApproximation (ComplexPoint Bl[X,I]) (k + 2)) (ComplexPoint Bl[X,I])
      (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2)))
      (⇑(borelApproximationMap (Point.continuousMap j) (fun _ _ => rfl) (k + 2)))
      (Point.continuousMap j)
      (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (k + 2)))
      haProj hfProj hbEmb hjEmbP hcommP hexactP hNormalP k (by omega) hkle βOrd
    have hbettiP := bettiGysinPullbackTransverse (2 * (d + (k + 2))) (2 * d)
      (2 * (n + (k + 2))) (2 * n) (by omega) (by omega)
      (borelApproximation (ComplexPoint D[X,I]) (k + 2)) (ComplexPoint D[X,I])
      (borelApproximation (ComplexPoint Bl[X,I]) (k + 2)) (ComplexPoint Bl[X,I])
      oPstage oD oBstage oB
      (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint D[X,I])
        (fun _ _ => rfl) (k + 2)), haProj.continuous⟩)
      (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap j)
        (fun _ _ => rfl) (k + 2)), hbEmb.isEmbedding.continuous⟩)
      (TopCat.ofHom ⟨Point.continuousMap j, hjEmbP.isEmbedding.continuous⟩)
      (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint Bl[X,I])
        (fun _ _ => rfl) (k + 2)), hfProj.continuous⟩)
      k (by omega) hkle βOrd hhomP
    calc
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
          especMap (GstageLin
            (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2))
              k βOrd)) := hstep
      _ = especMap (pull (finiteModelProjection (ComplexPoint Bl[X,I])
            (fun _ _ => rfl) (k + 2)) (k + 2) (GordLin βOrd)) :=
          congrArg especMap hbettiP.symm
      _ = GordLin βOrd :=
          kirwanMapXTilde_spec_projection h (k + 2) Dclass (GordLin βOrd)
      _ = push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom
            (2 * l.val) q k rfl pPower
            (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := rfl
  · have hβOrd0 : βOrd = 0 := by
      have hz := TauCeti.isZero_singularCohomology_of_compactSpace
        (R := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (M := ComplexPoint D[X,I])
        (E := Fin (2 * d) → ℝ) (n := 2 * d) (m := k) (by simp) (by omega)
      have hsub := ModuleCat.subsingleton_of_isZero hz
      exact Subsingleton.elim βOrd 0
    calc
      (kirwanMapXTilde h (k + 2)).hom (c.2.1 q l i) =
          especMap (GstageLin
            (pull (finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) (k + 2))
              k βOrd)) := hstep
      _ = 0 := by rw [hβOrd0]; simp
      _ = push k ((TopCat.of D).singularCup ℂ (λ_ _).inv (λ_ _).hom
            (2 * l.val) q k rfl pPower
            (pull (TopCat.ofHom (Point.continuousMap π)) q (bZ q i))) := by
        change 0 = push k βOrd
        rw [hβOrd0]
        simp

end HodgeAtoms
