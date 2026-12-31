module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_points_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_ordinary_stage_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_exceptional_positive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_exceptional_zero
import TauCeti.AlgebraicTopology.Cohomology.Manifold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.transverse_betti_gysin_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.trivial_action_projection_pullback_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "Dhat[" X "," I "]" =>
  Over.mk (((masterBlowupCentre X I).exceptionalDivisor).subschemeι ≫
    (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom

/-- One exceptional term in the special restriction surjectivity: the
exceptional pushforward class on the blowup, in degree `k + 2(ℓ+1) = dgr`,
is the restriction to the special component of its exceptional-divisor
pushforward to the master blowup. -/
theorem masterBorelBlowupCoordinatesExceptionalTerm
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1)
    (dgr : ℕ) (ℓ : Fin (r - 1)) (k : ℕ) (hk : k + 2 * (ℓ.val + 1) = dgr)
    (βk : ↥(H[ComplexPoint Z[X,I], k])) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Dhat[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Dhat[X,I]
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    let jOrd : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let πOrd : D[X,I] ⟶ Z[X,I] := masterExceptionalProj X I
    letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity (X := X) I).2
    letI : IsClosedImmersion jOrd.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace (ComplexPoint Bl[X,I]) :=
      IsProjective.complexPoint_compactSpace (X := Bl[X,I])
    letI : CompactSpace (ComplexPoint D[X,I]) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOrd).compactSpace
    let orientedD := complexChartTauOrientation h.ordinaryDivisorDimension
      (ComplexPoint D[X,I])
    let orientedB := complexChartTauOrientation h.ordinaryAmbientDimension
      (ComplexPoint Bl[X,I])
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let pushTerm : ↥(H[ComplexPoint Z[X,I], k]) →ₗ[ℂ]
        ↥(H[ComplexPoint Bl[X,I], (k + 2 * (ℓ.val + 1))]) :=
      (bettiOrientedGysinPushforward ℂ (2 * h.ordinaryDivisorDimension)
        (2 * h.ordinaryAmbientDimension) (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I])
        oD oB (TopCat.ofHom (Point.continuousMap jOrd)) (2 * ℓ.val + k)
        (k + 2 * (ℓ.val + 1)) (by omega)).comp
        (((TopCat.of (ComplexPoint D[X,I])).singularCup ℂ (λ_ _).inv (λ_ _).hom
            (2 * ℓ.val) k (2 * ℓ.val + k) rfl
            ((singularCohomologyCupPower (TopCat.of (ComplexPoint D[X,I])) h.p).val
              ℓ.val)).comp
          (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap πOrd)) k).hom)
    ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
      (masterBorelRestriction (R := ℂ) X I g f).2.2 =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.lof ℂ ℕ _ dgr
            (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk) (pushTerm βk))) := by
  dsimp only
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Dhat[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Dhat[X,I]
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  haveI : ConnectedSpace X.left := inferInstance
  haveI : ConnectedSpace I.subscheme := inferInstance
  have hX : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
  have htrivXt : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]), t • x = x := fun _ _ => rfl
  have htrivZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]), t • z = z := fun _ _ => rfl
  have htrivD : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), t • y = y := fun _ _ => rfl
  have hfSpec : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • x) =
        t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hcastdeg' : (2 * ℓ.val + k) + 2 = dgr := by
    rw [show (2 * ℓ.val + k) + 2 = k + 2 * (ℓ.val + 1) by ring]
    exact hk
  have hordlofBl : ∀ (z : ↥(H[ComplexPoint Bl[X,I], dgr])),
      ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
          (DirectSum.lof ℂ ℕ _ dgr z) =
        DirectSum.lof ℂ ℕ _ dgr
          ((TopCat.singularCohomologyMap
            (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr).hom z) := by
    intro z
    simp only [DirectSum.lof_eq_of]
    exact ordinaryToBorelCohomology_apply_of _ htrivXt dgr z
  have hcastpullW : ∀ {a b : ℕ} (h : a = b)
      (y : ↥((borelApproximation (ComplexPoint W[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)),
      cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint Bl[X,I]) dgr).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) h)
          (pull (borelApproximationMap (Point.continuousMap g.special) hfSpec dgr) a y) =
        pull (borelApproximationMap (Point.continuousMap g.special) hfSpec dgr) b
          (cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint W[X,I]) dgr).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) h) y) := by
    intro a b h y
    cases h
    rfl
  have hcastpullBl : ∀ {a b : ℕ} (h : a = b) (y : ↥(H[ComplexPoint Bl[X,I], a])),
      cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint Bl[X,I]) dgr).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) h)
          (pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) a y) =
        pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) b
          (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) h) y) := by
    intro a b h y
    cases h
    rfl
  have hcast : ∀ {d x : ℕ} {D Y : Type} [TopologicalSpace D] [T2Space D]
      [ChartedSpace (Fin d → ℝ) D] [CompactSpace D] [TopologicalSpace Y] [T2Space Y]
      [ChartedSpace (Fin x → ℝ) Y] [CompactSpace Y]
      {oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d}
      {oY : TauCeti.HomologicalOrientation Y (Fin x → ℝ) x}
      {j : TopCat.of D ⟶ TopCat.of Y}
      {m t t' : ℕ} (h : t = t') (pf : m + x = t + d) (pf' : m + x = t' + d)
      (w : ↥((TopCat.of D).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m)),
      cast (congrArg (fun q => ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) q)) h)
          (bettiOrientedGysinPushforward ℂ d x D Y oD oY j m t pf w) =
        bettiOrientedGysinPushforward ℂ d x D Y oD oY j m t' pf' w := by
    intro d x D Y _ _ _ _ _ _ _ _ oD oY j m t t' h pf pf' w
    cases h
    rfl
  let jOrd : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
  let πOrd : D[X,I] ⟶ Z[X,I] := masterExceptionalProj X I
  letI := h.ordinaryDivisorSmooth
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryDivisorHausdorff
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryDivisorSecondCountable
  letI := h.ordinaryAmbientSecondCountable
  letI : IsProjective (Bl[X,I]).hom := (blowup_projectivity (X := X) I).2
  letI : IsClosedImmersion jOrd.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  letI : CompactSpace (ComplexPoint Bl[X,I]) :=
    IsProjective.complexPoint_compactSpace (X := Bl[X,I])
  letI : CompactSpace (ComplexPoint D[X,I]) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOrd).compactSpace
  let orientedD := complexChartTauOrientation h.ordinaryDivisorDimension
    (ComplexPoint D[X,I])
  let orientedB := complexChartTauOrientation h.ordinaryAmbientDimension
    (ComplexPoint Bl[X,I])
  letI := orientedD.choose
  letI := orientedB.choose
  let oD := orientedD.choose_spec.choose
  let oB := orientedB.choose_spec.choose
  obtain ⟨bTop, hbTop, hfSpecPt, πhatSch, hπhatSch, hjb, hcompat, hπhatId⟩ :=
    kirwanExceptionalPointsSquare X I g h
  let βOrd : ↥(H[ComplexPoint D[X,I], (2 * ℓ.val + k)]) :=
    (TopCat.of (ComplexPoint D[X,I])).singularCup ℂ (λ_ _).inv (λ_ _).hom
      (2 * ℓ.val) k (2 * ℓ.val + k) rfl
      ((singularCohomologyCupPower (TopCat.of (ComplexPoint D[X,I])) h.p).val ℓ.val)
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap πOrd)) k).hom βk)
  have hcomp : ∀ {A B C : TopCat} (g : A ⟶ B) (h : B ⟶ C) (q : ℕ)
      (x : ↥(C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)),
      (TopCat.singularCohomologyMap (g ≫ h) q).hom x =
        (TopCat.singularCohomologyMap g q).hom
          ((TopCat.singularCohomologyMap h q).hom x) := by
    intro A B C g h q x
    rw [TopCat.singularCohomologyMap_comp]
    rfl
  obtain ⟨α, hαpull⟩ : ∃ α : ↥((borelApproximation (ComplexPoint Dhat[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * ℓ.val + k)),
      pull (borelApproximationMap bTop hbTop dgr) (2 * ℓ.val + k) α =
        pull (finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr) (2 * ℓ.val + k) βOrd := by
    by_cases hl0 : ℓ.val = 0
    · let α0 : ↥((borelApproximation (ComplexPoint Dhat[X,I]) (2 * ℓ.val + k)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * ℓ.val + k)) :=
        pull (borelApproximationMap (Point.continuousMap πhatSch) hπhatSch (2 * ℓ.val + k) ≫
          finiteModelProjection (ComplexPoint Z[X,I]) htrivZ (2 * ℓ.val + k))
          (2 * ℓ.val + k)
          (cast (congrArg (fun q => ↥(H[ComplexPoint Z[X,I], q]))
            (show k = 2 * ℓ.val + k by simp only [hl0, Nat.mul_zero, Nat.zero_add])) βk)
      have hβOrd : βOrd =
          cast (congrArg (fun q => ↥(H[ComplexPoint D[X,I], q]))
            (show k = 2 * ℓ.val + k by simp only [hl0, Nat.mul_zero, Nat.zero_add]))
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap πOrd)) k).hom
              βk) :=
        kirwanExceptionalZero_cupPowerZero_eq_cast h.p hl0
          (show (2 * ℓ.val + k) = k by simp [hl0]) _
      have hcastπ : ∀ {a b : ℕ} (h : a = b) (y : ↥(H[ComplexPoint Z[X,I], a])),
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap πOrd)) b).hom
            (cast (congrArg (fun q => ↥(H[ComplexPoint Z[X,I], q])) h) y)) =
          cast (congrArg (fun q => ↥(H[ComplexPoint D[X,I], q])) h)
            (((TopCat.singularCohomologyMap (TopCat.ofHom
              (Point.continuousMap πOrd)) a).hom y)) := by
        intro a b h y
        cases h
        rfl
      have hstagecomp : borelApproximationMap bTop hbTop (2 * ℓ.val + k) ≫
            borelApproximationMap (Point.continuousMap πhatSch) hπhatSch (2 * ℓ.val + k) =
          borelApproximationMap (Point.continuousMap πOrd) (fun t y => rfl)
            (2 * ℓ.val + k) := by
        ext z
        refine Quotient.inductionOn z fun ⟨e, y⟩ => ?_
        show borelApproximationMap (Point.continuousMap πhatSch) hπhatSch (2 * ℓ.val + k)
            (borelApproximationMap bTop hbTop (2 * ℓ.val + k)
              (TauCeti.BalancedProduct.mk ℂˣ e y)) =
          borelApproximationMap (Point.continuousMap πOrd) (fun t y => rfl) (2 * ℓ.val + k)
            (TauCeti.BalancedProduct.mk ℂˣ e y)
        rw [borelApproximationMap_mk, borelApproximationMap_mk,
          borelApproximationMap_mk, hcompat]
      have hπsquare : borelApproximationMap (Point.continuousMap πOrd) (fun t y => rfl)
            (2 * ℓ.val + k) ≫
            finiteModelProjection (ComplexPoint Z[X,I]) htrivZ (2 * ℓ.val + k) =
          finiteModelProjection (ComplexPoint D[X,I]) htrivD (2 * ℓ.val + k) ≫
            TopCat.ofHom (Point.continuousMap πOrd) := by
        ext z
        refine Quotient.inductionOn z fun ⟨e, y⟩ => ?_
        change Over.Hom.left (finiteModelProjection (ComplexPoint Z[X,I]) htrivZ (2 * ℓ.val + k)
            (borelApproximationMap (Point.continuousMap πOrd) (fun t y => rfl) (2 * ℓ.val + k)
              (TauCeti.BalancedProduct.mk ℂˣ e y))) =
          Over.Hom.left (Point.continuousMap πOrd
            (finiteModelProjection (ComplexPoint D[X,I]) htrivD (2 * ℓ.val + k)
              (TauCeti.BalancedProduct.mk ℂˣ e y)))
        rw [borelApproximationMap_mk, finiteModelProjection_mk, finiteModelProjection_mk]
      have hstage : pull (borelApproximationMap bTop hbTop (2 * ℓ.val + k))
            (2 * ℓ.val + k) α0 =
          pull (finiteModelProjection (ComplexPoint D[X,I]) htrivD (2 * ℓ.val + k))
            (2 * ℓ.val + k) βOrd := by
        rw [hβOrd]
        show pull (borelApproximationMap bTop hbTop (2 * ℓ.val + k)) (2 * ℓ.val + k)
            (pull (borelApproximationMap (Point.continuousMap πhatSch) hπhatSch
                (2 * ℓ.val + k) ≫
              finiteModelProjection (ComplexPoint Z[X,I]) htrivZ (2 * ℓ.val + k))
              (2 * ℓ.val + k)
              (cast (congrArg (fun q => ↥(H[ComplexPoint Z[X,I], q]))
                (show k = 2 * ℓ.val + k from (Nat.zero_add k).symm.trans (congrArg (fun n => 2 * n + k) hl0).symm)) βk)) = _
        rw [← hcomp, ← Category.assoc, hstagecomp, hπsquare, hcomp, hcastπ]
        simp only [hl0, Nat.mul_zero, Nat.zero_add]
      exact ⟨(borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Dhat[X,I])
          (2 * ℓ.val + k) dgr (by omega)).symm α0,
        trivialActionProjectionPullbackStability bTop hbTop htrivD (2 * ℓ.val + k) dgr
          (by omega) α0 βOrd hstage⟩
    · have hpHatStageTwo := kirwanExceptionalPHatRestrictionStageTwo X I r hr g h
        bTop hbTop hjb
      let pLift : (borelApproximation (ComplexPoint Dhat[X,I]) (2 * ℓ.val + k)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
        ((LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion (ComplexPoint Dhat[X,I]) 2 (2 * ℓ.val + k) (by omega)) 2).hom
          (finiteBorelCohomologyStability (ComplexPoint Dhat[X,I]) 2 (2 * ℓ.val + k) 2
            (by omega) (by decide))).symm h.pHat)
      let α0 : ↥((borelApproximation (ComplexPoint Dhat[X,I]) (2 * ℓ.val + k)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * ℓ.val + k)) :=
        (borelApproximation (ComplexPoint Dhat[X,I]) (2 * ℓ.val + k)).singularCup ℂ
          (λ_ _).inv (λ_ _).hom (2 * ℓ.val) k (2 * ℓ.val + k) rfl
          ((singularCohomologyCupPower
            (borelApproximation (ComplexPoint Dhat[X,I]) (2 * ℓ.val + k)) pLift).val ℓ.val)
          (pull (borelApproximationMap (Point.continuousMap πhatSch) hπhatSch
              (2 * ℓ.val + k) ≫
            finiteModelProjection (ComplexPoint Z[X,I]) htrivZ (2 * ℓ.val + k))
            k βk)
      have hstage : pull (borelApproximationMap bTop hbTop (2 * ℓ.val + k))
            (2 * ℓ.val + k) α0 =
          pull (finiteModelProjection (ComplexPoint D[X,I]) htrivD (2 * ℓ.val + k))
            (2 * ℓ.val + k) βOrd := by
        simpa [pLift, α0, βOrd] using
          kirwanExceptionalIntegrandRestriction bTop hbTop (fun _ _ => rfl)
            (fun _ _ => rfl) (Point.continuousMap πhatSch) hπhatSch
            (Point.continuousMap πOrd) hcompat h.pHat h.p hpHatStageTwo
            k ℓ.val hl0 βk
      exact ⟨(borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint Dhat[X,I])
          (2 * ℓ.val + k) dgr (by omega)).symm α0,
        trivialActionProjectionPullbackStability bTop hbTop htrivD (2 * ℓ.val + k) dgr
          (by omega) α0 βOrd hstage⟩
  let stageData := degenerationBorelStageGeometryData X hX I r hr hcodim g h
  let nd := stageData.1
  let hdS := stageData.2.1
  let hwS := stageData.2.2.1
  let sdata := stageData.2.2.2 dgr
  letI := hdS
  letI := hwS
  letI := sdata.1
  letI := sdata.2.1
  letI := sdata.2.2.1
  letI := sdata.2.2.2.1
  letI := sdata.2.2.2.2.1
  letI := sdata.2.2.2.2.2.1
  obtain ⟨hManHat, hManW, hClosedHat, hImmHat, hAff⟩ := sdata.2.2.2.2.2.2
  letI := hManHat
  letI := hManW
  obtain ⟨t2D, cptD, t2B, cptB, cDstage, cBstage, hbEmb, hjEmbS, hjEmbP,
    hManDstage, hManBstage, hAffOrd, haSpec, hfSpecM, hcommS, hexactS, hNormalS,
    haProj, hfProj, hcommP, hexactP, hNormalP⟩ :=
    kirwanExceptionalOrdinaryStagePair X hX I r hr hcodim g h hDim dgr nd
      sdata.1 sdata.2.1 sdata.2.2.1 sdata.2.2.2.1 sdata.2.2.2.2.1
      sdata.2.2.2.2.2.1 hdS hwS hManHat hManW hClosedHat hImmHat hAff
      bTop hbTop hfSpecPt hjb
  letI := t2D
  letI := cptD
  letI := t2B
  letI := cptB
  letI := cDstage
  letI := cBstage
  letI := hManDstage
  letI := hManBstage
  letI : ChartedSpace (Fin (2 * h.ordinaryDivisorDimension) → ℝ)
      (ComplexPoint D[X,I]) := orientedD.choose
  letI : ChartedSpace (Fin (2 * h.ordinaryAmbientDimension) → ℝ)
      (ComplexPoint Bl[X,I]) := orientedB.choose
  letI := (complexChartTauOrientation (h.ordinaryDivisorDimension + dgr)
    (borelApproximation (ComplexPoint D[X,I]) dgr)).choose
  letI := (complexChartTauOrientation (nd + dgr)
    (borelApproximation (ComplexPoint Dhat[X,I]) dgr)).choose
  letI := (complexChartTauOrientation (h.ordinaryAmbientDimension + dgr)
    (borelApproximation (ComplexPoint Bl[X,I]) dgr)).choose
  letI := (complexChartTauOrientation (nd + dgr + 1)
    (borelApproximation (ComplexPoint W[X,I]) dgr)).choose
  let oPstage := (complexChartTauOrientation (h.ordinaryDivisorDimension + dgr)
    (borelApproximation (ComplexPoint D[X,I]) dgr)).choose_spec.choose
  let oHat := (complexChartTauOrientation (nd + dgr)
    (borelApproximation (ComplexPoint Dhat[X,I]) dgr)).choose_spec.choose
  let oBstage := (complexChartTauOrientation (h.ordinaryAmbientDimension + dgr)
    (borelApproximation (ComplexPoint Bl[X,I]) dgr)).choose_spec.choose
  let oW := (complexChartTauOrientation (nd + dgr + 1)
    (borelApproximation (ComplexPoint W[X,I]) dgr)).choose_spec.choose
  set GhatLin : ↥((borelApproximation (ComplexPoint Dhat[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * ℓ.val + k)) →ₗ[ℂ]
      ↥((borelApproximation (ComplexPoint W[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((2 * ℓ.val + k) + 2)) :=
    bettiOrientedGysinPushforward ℂ (2 * (nd + dgr)) (2 * (nd + dgr + 1)) _ _ oHat oW
      (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant dgr), hjEmbS.isEmbedding.continuous⟩)
      (2 * ℓ.val + k) ((2 * ℓ.val + k) + 2) (by omega) with hGhatdef
  set GstageLin : ↥((borelApproximation (ComplexPoint D[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * ℓ.val + k)) →ₗ[ℂ]
      ↥((borelApproximation (ComplexPoint Bl[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ((2 * ℓ.val + k) + 2)) :=
    bettiOrientedGysinPushforward ℂ (2 * (h.ordinaryDivisorDimension + dgr))
      (2 * (h.ordinaryAmbientDimension + dgr)) _ _ oPstage oBstage
      (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap jOrd)
        (fun _ _ => rfl) dgr), hbEmb.isEmbedding.continuous⟩)
      (2 * ℓ.val + k) ((2 * ℓ.val + k) + 2) (by omega) with hGstagdef
  let GordLin : ↥(H[ComplexPoint D[X,I], (2 * ℓ.val + k)]) →ₗ[ℂ]
      ↥(H[ComplexPoint Bl[X,I], ((2 * ℓ.val + k) + 2)]) :=
    bettiOrientedGysinPushforward ℂ (2 * h.ordinaryDivisorDimension)
      (2 * h.ordinaryAmbientDimension) (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I])
      oD oB (TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
      (2 * ℓ.val + k) ((2 * ℓ.val + k) + 2) (by omega)
  have hmorphHat : (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant dgr), hjEmbS.isEmbedding.continuous⟩) =
      borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant dgr := by
    ext x
    rfl
  have hmorphSpec : (TopCat.ofHom ⟨⇑(borelApproximationMap
        (Point.continuousMap g.special) hfSpecPt dgr), hfSpecM.continuous⟩) =
      borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr := by
    ext x
    rfl
  have hmorphLift : (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop dgr),
        haSpec.continuous⟩) =
      borelApproximationMap bTop hbTop dgr := by
    ext x
    rfl
  have hhomS := holomorphicDivisorTransverseCap (h.ordinaryDivisorDimension + dgr)
    (nd + dgr) (h.ordinaryAmbientDimension + dgr) (nd + dgr + 1) (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) dgr)
    (borelApproximation (ComplexPoint Dhat[X,I]) dgr)
    (borelApproximation (ComplexPoint Bl[X,I]) dgr)
    (borelApproximation (ComplexPoint W[X,I]) dgr)
    (⇑(borelApproximationMap bTop hbTop dgr))
    (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) dgr))
    (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
      h.analyticInclusion_equivariant dgr))
    (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr))
    haSpec hfSpecM hbEmb hjEmbS hcommS hexactS hNormalS (2 * ℓ.val + k)
    (by omega) (by omega) α
  have hbettiS := bettiGysinPullbackTransverse (2 * (h.ordinaryDivisorDimension + dgr))
    (2 * (nd + dgr)) (2 * (h.ordinaryAmbientDimension + dgr)) (2 * (nd + dgr + 1))
    (by omega) (by omega)
    (borelApproximation (ComplexPoint D[X,I]) dgr)
    (borelApproximation (ComplexPoint Dhat[X,I]) dgr)
    (borelApproximation (ComplexPoint Bl[X,I]) dgr)
    (borelApproximation (ComplexPoint W[X,I]) dgr)
    oPstage oHat oBstage oW
    (TopCat.ofHom ⟨⇑(borelApproximationMap bTop hbTop dgr), haSpec.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap jOrd)
      (fun _ _ => rfl) dgr), hbEmb.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap
      (Point.continuousMap (masterBlowupExceptionalι X I))
      h.analyticInclusion_equivariant dgr), hjEmbS.isEmbedding.continuous⟩)
    (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap g.special)
      hfSpecPt dgr), hfSpecM.continuous⟩)
    (2 * ℓ.val + k) (by omega) (by omega) α hhomS
  have hS : pull (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr)
        ((2 * ℓ.val + k) + 2) (GhatLin α) =
      GstageLin (pull (borelApproximationMap bTop hbTop dgr) (2 * ℓ.val + k) α) := by
    rw [hmorphSpec, hmorphLift] at hbettiS
    rw [hGhatdef, hGstagdef]
    exact hbettiS
  have hP : GstageLin (pull (finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr)
        (2 * ℓ.val + k) βOrd) =
      pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) ((2 * ℓ.val + k) + 2)
        (GordLin βOrd) := by
    by_cases hm : 2 * ℓ.val + k ≤ 2 * h.ordinaryDivisorDimension
    · have hhomP := holomorphicDivisorTransverseCap
        (h.ordinaryDivisorDimension + dgr) h.ordinaryDivisorDimension
        (h.ordinaryAmbientDimension + dgr) h.ordinaryAmbientDimension
        (by omega) (by omega)
        (borelApproximation (ComplexPoint D[X,I]) dgr)
        (ComplexPoint D[X,I])
        (borelApproximation (ComplexPoint Bl[X,I]) dgr)
        (ComplexPoint Bl[X,I])
        (⇑(finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr))
        (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) dgr))
        (Point.continuousMap jOrd)
        (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr))
        haProj hfProj hbEmb hjEmbP hcommP hexactP hNormalP (2 * ℓ.val + k)
        (by omega) hm βOrd
      have hbettiP := bettiGysinPullbackTransverse
        (2 * (h.ordinaryDivisorDimension + dgr)) (2 * h.ordinaryDivisorDimension)
        (2 * (h.ordinaryAmbientDimension + dgr)) (2 * h.ordinaryAmbientDimension)
        (by omega) (by omega)
        (borelApproximation (ComplexPoint D[X,I]) dgr) (ComplexPoint D[X,I])
        (borelApproximation (ComplexPoint Bl[X,I]) dgr) (ComplexPoint Bl[X,I])
        oPstage oD oBstage oB
        (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr),
          haProj.continuous⟩)
        (TopCat.ofHom ⟨⇑(borelApproximationMap (Point.continuousMap jOrd)
          (fun _ _ => rfl) dgr), hbEmb.isEmbedding.continuous⟩)
        (TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
        (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr),
          hfProj.continuous⟩)
        (2 * ℓ.val + k) (by omega) hm βOrd hhomP
      have hmapPr : (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr),
          haProj.continuous⟩ : TopCat.of (borelApproximation (ComplexPoint D[X,I]) dgr) ⟶
            TopCat.of (ComplexPoint D[X,I])) =
          finiteModelProjection (ComplexPoint D[X,I]) htrivD dgr := by
        ext x
        rfl
      have hmapPB : (TopCat.ofHom ⟨⇑(finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr),
          hfProj.continuous⟩ : TopCat.of (borelApproximation (ComplexPoint Bl[X,I]) dgr) ⟶
            TopCat.of (ComplexPoint Bl[X,I])) =
          finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr := by
        ext x
        rfl
      rw [hmapPr, hmapPB] at hbettiP
      exact hbettiP.symm
    · have hz := TauCeti.isZero_singularCohomology_of_compactSpace
        (R := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (M := ComplexPoint D[X,I])
        (E := Fin (2 * h.ordinaryDivisorDimension) → ℝ)
        (n := 2 * h.ordinaryDivisorDimension) (m := 2 * ℓ.val + k) (by simp) (by omega)
      haveI := ModuleCat.subsingleton_of_isZero hz
      have hzero : βOrd = 0 := Subsingleton.elim _ _
      rw [hzero]
      simp only [map_zero]
  have hsquare : pull (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr)
        ((2 * ℓ.val + k) + 2) (GhatLin α) =
      pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) ((2 * ℓ.val + k) + 2)
        (GordLin βOrd) := by
    rw [hS, hαpull, hP]
  let G : (q : ℕ) → 2 * ℓ.val + k + 2 * h.ordinaryAmbientDimension = q + 2 * h.ordinaryDivisorDimension →
      ↥(H[ComplexPoint D[X,I], 2 * ℓ.val + k]) →ₗ[ℂ]
      ↥(H[ComplexPoint Bl[X,I], q]) := fun q pf =>
    bettiOrientedGysinPushforward ℂ (2 * h.ordinaryDivisorDimension)
      (2 * h.ordinaryAmbientDimension) (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I])
      oD oB (TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
      (2 * ℓ.val + k) q pf
  have hdegEq : cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hcastdeg')
        (GordLin βOrd) = cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
          (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd) := by
    have hA : cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hcastdeg')
          (GordLin βOrd) =
        bettiOrientedGysinPushforward ℂ (2 * h.ordinaryDivisorDimension)
          (2 * h.ordinaryAmbientDimension) (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I])
          oD oB (TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
          (2 * ℓ.val + k) dgr (by omega) βOrd :=
      hcast (d := 2 * h.ordinaryDivisorDimension) (x := 2 * h.ordinaryAmbientDimension)
        (D := ComplexPoint D[X,I]) (Y := ComplexPoint Bl[X,I]) (oD := oD) (oY := oB)
        (j := TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
        (m := 2 * ℓ.val + k) (t := (2 * ℓ.val + k) + 2) (t' := dgr)
        hcastdeg' (by omega) (by omega) βOrd
    have hB : cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
          (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd) =
        bettiOrientedGysinPushforward ℂ (2 * h.ordinaryDivisorDimension)
          (2 * h.ordinaryAmbientDimension) (ComplexPoint D[X,I]) (ComplexPoint Bl[X,I])
          oD oB (TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
          (2 * ℓ.val + k) dgr (by omega) βOrd :=
      hcast (d := 2 * h.ordinaryDivisorDimension) (x := 2 * h.ordinaryAmbientDimension)
        (D := ComplexPoint D[X,I]) (Y := ComplexPoint Bl[X,I]) (oD := oD) (oY := oB)
        (j := TopCat.ofHom ⟨Point.continuousMap jOrd, hjEmbP.isEmbedding.continuous⟩)
        (m := 2 * ℓ.val + k) (t := k + 2 * (ℓ.val + 1)) (t' := dgr)
        hk (by omega) (by omega) βOrd
    rw [hA, hB]
  let w : ↥((borelApproximation (ComplexPoint W[X,I]) dgr).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) dgr) :=
    cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint W[X,I]) dgr).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) hcastdeg') (GhatLin α)
  have hcastpullW' := hcastpullW hcastdeg' (GhatLin α)
  have hcastpullBl' := hcastpullBl hcastdeg' (GordLin βOrd)
  have hw : pull (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr) dgr w =
      pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr
        (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
          (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd)) := by
    calc pull (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr) dgr w
        = cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint Bl[X,I]) dgr).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) hcastdeg')
            (pull (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr)
              ((2 * ℓ.val + k) + 2) (GhatLin α)) := hcastpullW'.symm
      _ = cast (congrArg (fun q => ↥((borelApproximation (ComplexPoint Bl[X,I]) dgr).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)) hcastdeg')
            (pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr)
              ((2 * ℓ.val + k) + 2) (GordLin βOrd)) := by
          rw [hsquare]
      _ = pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr
            (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hcastdeg') (GordLin βOrd)) :=
          hcastpullBl'
      _ = pull (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr
            (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
              (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd)) := by
          rw [hdegEq]
  let v : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ :=
    DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) q)) dgr w
  refine ⟨v, ?_⟩
  have step1 : (masterBorelRestriction (R := ℂ) X I g v).2.2 =
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hfSpecPt v :=
    congrArg Prod.snd (congrArg Prod.snd (masterBorelRestriction_apply X I g v))
  have step2 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hfSpecPt v =
      DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpecPt dgr).hom w) := by
    rw [borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.special) hfSpecPt dgr w]
  have step3 : DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hfSpecPt dgr).hom w) =
      DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr) dgr).hom w) := by
    rw [borelRestriction_eq_singularCohomologyMap]
    rfl
  have step4 : DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximationMap (Point.continuousMap g.special) hfSpecPt dgr) dgr).hom w) =
      DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr).hom
          (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
            (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd))) := by
    rw [hw]
  have step5 : DirectSum.lof ℂ ℕ (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) q)) dgr
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (finiteModelProjection (ComplexPoint Bl[X,I]) htrivXt dgr) dgr).hom
          (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
            (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd))) =
      ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
        (DirectSum.lof ℂ ℕ (fun q => ↥(H[ComplexPoint Bl[X,I], q])) dgr
          (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q])) hk)
            (G (k + 2 * (ℓ.val + 1)) (by omega) βOrd))) :=
    (hordlofBl _).symm
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))


end HodgeAtoms
