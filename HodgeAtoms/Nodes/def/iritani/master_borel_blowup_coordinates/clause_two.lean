module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.restriction_component
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.exceptional_term
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_splitting_degreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_classes_given_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_points_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_ordinary_stage_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_basis_images_exceptional_positive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.transverse_betti_gysin_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.trivial_action_projection_pullback_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.«def».projective_variety.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity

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
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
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

/-- Clause 2 of the Borel blowup coordinates: restriction at the special
component `X̃` is surjective. -/
@[blueprint "master_borel_blowup_coordinates_onto_exceptional"]
theorem masterBorelBlowupCoordinatesOntoExceptional
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let ρ := masterBorelRestriction (R := ℂ) X I g
    Function.Surjective (fun f => (ρ f).2.2) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Dhat[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Dhat[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Dhat[X,I]
  have htrivX : ∀ (t : ℂˣ) (x : ComplexPoint X), t • x = x := fun _ _ => rfl
  have htrivXt : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]), t • x = x := fun _ _ => rfl
  have htrivZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]), t • z = z := fun _ _ => rfl
  have htrivD : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), t • y = y := fun _ _ => rfl
  dsimp only
  have hH : ∀ (j dgr : ℕ) (a : ↥(H[ComplexPoint Bl[X,I], dgr])),
      ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g f).2.2 =
          borelLambda (ComplexPoint Bl[X,I]) ℂ ^ j *
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr a) := by
    intro j dgr a
    haveI : ConnectedSpace X.left := inferInstance
    haveI : ConnectedSpace I.subscheme := inferInstance
    have hX : «def.projective_variety» X.left X.hom := ⟨inferInstance, inferInstance⟩
    obtain ⟨h⟩ := hyperplaneClassesGivenGeometry X hX I r hr hcodim g
    have hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1 :=
      (kirwanBasisImagesDimension X I r hr hcodim g h).2
    let V : SmoothProjectiveComplexVariety :=
      { scheme := X.left, isIntegral := inferInstance, structureMap := X.hom,
        smooth := inferInstance, projective := inferInstance }
    haveI : Smooth (I.subschemeι ≫ V.over.hom) :=
      inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
    obtain ⟨α, β, hαβ⟩ :=
      ordinary_splitting_degreewise_generation V I r hr hcodim g h hDim dgr a
    have hψ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
        Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
          t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w := by
      let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
      let a := projectiveLineScalingProductAction X lineAction
      intro t w
      change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
        Point.map (masterBlowupBlowdown X I ≫ fst X Pline) w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
          masterBlowupBlowdown X I ≫ fst X Pline =
        w ≫ masterBlowupBlowdown X I ≫ fst X Pline
      have he : g.action.smul ≫ masterBlowupBlowdown X I =
          ((Grp.X T) ◁ masterBlowupBlowdown X I) ≫ a.smul :=
        g.blowdown_equivariant.smul_hom
      have ha : a.smul ≫ fst X Pline = snd (Grp.X T) (X ⊗ Pline) ≫ fst X Pline := by
        change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
        rw [projectiveLineScalingProductMorphism_def]
        exact lift_fst _ _
      calc
        _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
            (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
          simp only [Category.assoc]
        _ = _ := by
          rw [he]
          simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
    have hφeq : g.special ≫ (masterBlowupBlowdown X I ≫ fst X Pline) =
        Over.homMk I.blowUpπ rfl := by
      rw [← Category.assoc, g.special_over, Category.assoc, lift_fst, Category.comp_id]
    have hφmap : (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
          (Point.continuousMap g.special) =
        Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
      apply ContinuousMap.ext
      intro x
      change Point.map (masterBlowupBlowdown X I ≫ fst X Pline)
          (Point.map g.special x) =
        Point.map (Over.homMk I.blowUpπ rfl) x
      rw [← Point.map_comp_apply, hφeq]
    have hfSpec : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • x) =
          t • Point.continuousMap g.special x :=
      masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
        (iF := g.special) (by simp)
    have hfφ : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        ((Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
            (Point.continuousMap g.special)) (t • x) =
          t • (((Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
            (Point.continuousMap g.special)) x) := by
      intro t x
      change Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
          (Point.continuousMap g.special (t • x)) =
        t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
          (Point.continuousMap g.special x)
      rw [hfSpec, hψ]
    have hordlof : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        (f : C(A, B)) (k : ℕ)
        (x : ↥((TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) k)),
        ordinaryCohomologyPullback ℂ f (DirectSum.lof ℂ ℕ _ k x) =
          DirectSum.lof ℂ ℕ _ k
            ((TopCat.singularCohomologyMap (TopCat.ofHom f) k).hom x) := by
      intro A B _ _ f k x
      apply DFinsupp.ext
      intro r
      by_cases hr : r = k
      · subst hr
        simpa [DirectSum.lof_eq_of] using
          Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom f)
            (DirectSum.lof ℂ ℕ _ r x) r
      · simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hr] using
          Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom f)
            (DirectSum.lof ℂ ℕ _ k x) r
    have hφterm : ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g f).2.2 =
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt (DirectSum.lof ℂ ℕ _ dgr
            ((TopCat.singularCohomologyMap (TopCat.ofHom
              (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α)) := by
      refine ⟨borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hψ
        (ordinaryToBorelCohomology (ComplexPoint X) htrivX (DirectSum.lof ℂ ℕ _ dgr α)), ?_⟩
      have hcongr : ∀ {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
          [ContinuousSMul ℂˣ Y] [TopologicalSpace Z] [MulAction ℂˣ Z]
          [ContinuousSMul ℂˣ Z] {f g : C(Y, Z)}
          (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
          (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y) (h : f = g)
          (x : BorelCohomologyRing Z ℂ),
          borelCohomologyRingPullback (R := ℂ) f hf x =
            borelCohomologyRingPullback (R := ℂ) g hg x := by
        intro Y Z _ _ _ _ _ _ f g hf hg h x
        subst h
        rfl
      calc (masterBorelRestriction (R := ℂ) X I g
              (borelCohomologyRingPullback (R := ℂ)
                (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hψ
                (ordinaryToBorelCohomology (ComplexPoint X) htrivX
                  (DirectSum.lof ℂ ℕ _ dgr α)))).2.2
          = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hfSpec
              (borelCohomologyRingPullback (R := ℂ)
                (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hψ
                (ordinaryToBorelCohomology (ComplexPoint X) htrivX
                  (DirectSum.lof ℂ ℕ _ dgr α))) :=
            congrArg Prod.snd (congrArg Prod.snd (masterBorelRestriction_apply X I g _))
        _ = borelCohomologyRingPullback (R := ℂ)
              ((Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
                (Point.continuousMap g.special)) hfφ
              (ordinaryToBorelCohomology (ComplexPoint X) htrivX
                (DirectSum.lof ℂ ℕ _ dgr α)) :=
            (borelCohomologyRingPullback_comp _ hψ _ hfSpec hfφ _).symm
        _ = borelCohomologyRingPullback (R := ℂ)
              (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))
              (fun t x => rfl)
              (ordinaryToBorelCohomology (ComplexPoint X) htrivX
                (DirectSum.lof ℂ ℕ _ dgr α)) :=
            hcongr hfφ _ hφmap _
        _ = ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (ordinaryCohomologyPullback ℂ
                (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))
                (DirectSum.lof ℂ ℕ _ dgr α)) :=
            borelCohomologyRingPullback_ordinaryToBorel htrivXt htrivX _ (fun t x => rfl) _
        _ = ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr
                ((TopCat.singularCohomologyMap (TopCat.ofHom
                  (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α)) :=
            congrArg _ (hordlof _ dgr α)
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
    let centerDegMapLoc (ℓ : Fin (r - 1)) (k : ℕ) :
        ↥(H[ComplexPoint Z[X,I], k]) →ₗ[ℂ]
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
    have hEL : ∀ (ℓ : Fin (r - 1)) (hℓ : 2 * ℓ.val + 2 ≤ dgr),
        ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
          (masterBorelRestriction (R := ℂ) X I g f).2.2 =
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr
                (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                  (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                    rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                    exact Nat.sub_add_cancel hℓ))
                  (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ hℓ)))) := by
      intro ℓ hℓ
      exact masterBorelBlowupCoordinatesExceptionalTerm X I r hr hcodim g h hDim dgr ℓ
        (dgr - (2 * ℓ.val + 2))
        (by rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
            exact Nat.sub_add_cancel hℓ) (β ℓ hℓ)
    have hsumρloc : ∀ {J : Type} [Fintype J] (s : Finset J)
        (u : J → BorelCohomologyRing (ComplexPoint W[X,I]) ℂ),
        (masterBorelRestriction (R := ℂ) X I g (∑ j ∈ s, u j)).2.2 =
          ∑ j ∈ s, (masterBorelRestriction (R := ℂ) X I g (u j)).2.2 := by
      intro J _ s u
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
          change (masterBorelRestriction (R := ℂ) X I g (u a)).2.2 +
              (masterBorelRestriction (R := ℂ) X I g (∑ j ∈ s, u j)).2.2 = _
          rw [ih]
    have hord : ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
          (DirectSum.lof ℂ ℕ _ dgr a) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt (DirectSum.lof ℂ ℕ _ dgr
          ((TopCat.singularCohomologyMap (TopCat.ofHom
            (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α)) +
        ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
            (DirectSum.lof ℂ ℕ _ dgr
              (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                  rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                  exact Nat.sub_add_cancel h))
                (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
          else 0 := by
      have hdist : ∀ (x y : ↥(H[ComplexPoint Bl[X,I], dgr])),
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr (x + y)) =
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
                (DirectSum.lof ℂ ℕ _ dgr x) +
              ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
                (DirectSum.lof ℂ ℕ _ dgr y) := by
        intro x y
        rw [map_add, map_add]
      have hdist_sum : ∀ {J : Type} [Fintype J] (u : J → ↥(H[ComplexPoint Bl[X,I], dgr])),
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr (∑ ℓ : J, u ℓ)) =
            ∑ ℓ : J, ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr (u ℓ)) := by
        intro J _ u
        rw [map_sum, map_sum]
      calc ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
            (DirectSum.lof ℂ ℕ _ dgr a)
          = ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr
                ((TopCat.singularCohomologyMap (TopCat.ofHom
                    (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α +
                  ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
                    cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                      (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                        rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                        exact Nat.sub_add_cancel h))
                      (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))
                    else 0)) :=
            congrArg (fun u => ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr u)) hαβ
        _ = ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr
                ((TopCat.singularCohomologyMap (TopCat.ofHom
                  (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α)) +
              ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
                ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
                  (DirectSum.lof ℂ ℕ _ dgr
                    (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                      (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                        rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                        exact Nat.sub_add_cancel h))
                      (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
                else 0 := by
            rw [hdist, hdist_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro ℓ _
            by_cases hℓ : 2 * ℓ.val + 2 ≤ dgr
            · rw [dif_pos hℓ, dif_pos hℓ]
            · rw [dif_neg hℓ, dif_neg hℓ]
              simp
        _ = ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt (DirectSum.lof ℂ ℕ _ dgr
              ((TopCat.singularCohomologyMap (TopCat.ofHom
                (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) dgr).hom α)) +
            ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
              ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
                (DirectSum.lof ℂ ℕ _ dgr
                  (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                    (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                      rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                      exact Nat.sub_add_cancel h))
                    (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
              else 0 := rfl
    obtain ⟨fφ, hfφ⟩ := hφterm
    have hEL' : ∀ ℓ : Fin (r - 1), ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g f).2.2 =
          if h : 2 * ℓ.val + 2 ≤ dgr then
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr
                (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                  (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                    rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                    exact Nat.sub_add_cancel h))
                  (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
            else 0 := by
      intro ℓ
      by_cases hℓ : 2 * ℓ.val + 2 ≤ dgr
      · rw [dif_pos hℓ]
        exact hEL ℓ hℓ
      · exact ⟨0, by simp only [dif_neg hℓ, map_zero]; rfl⟩
    choose fℓ hfℓ using hEL'
    have hfℓsum : (masterBorelRestriction (R := ℂ) X I g (∑ ℓ : Fin (r - 1), fℓ ℓ)).2.2 =
        ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
            (DirectSum.lof ℂ ℕ _ dgr
              (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                  rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                  exact Nat.sub_add_cancel h))
                (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
          else 0 := by
      calc (masterBorelRestriction (R := ℂ) X I g (∑ ℓ : Fin (r - 1), fℓ ℓ)).2.2
          = ∑ ℓ : Fin (r - 1), (masterBorelRestriction (R := ℂ) X I g (fℓ ℓ)).2.2 :=
            hsumρloc Finset.univ fℓ
        _ = ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
              ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
                (DirectSum.lof ℂ ℕ _ dgr
                  (cast (congrArg (fun q => ↥(H[ComplexPoint Bl[X,I], q]))
                    (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                      rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                      exact Nat.sub_add_cancel h))
                    (centerDegMapLoc ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))))
              else 0 :=
            Finset.sum_congr rfl fun ℓ _ => hfℓ ℓ
    have hρ0 : (masterBorelRestriction (R := ℂ) X I g (fφ + ∑ ℓ : Fin (r - 1), fℓ ℓ)).2.2 =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
          (DirectSum.lof ℂ ℕ _ dgr a) := by
      rw [map_add]
      change (masterBorelRestriction (R := ℂ) X I g fφ).2.2 +
          (masterBorelRestriction (R := ℂ) X I g (∑ ℓ : Fin (r - 1), fℓ ℓ)).2.2 = _
      rw [hfφ, hfℓsum]
      exact hord.symm
    refine ⟨borelLambda (ComplexPoint W[X,I]) ℂ ^ j * (fφ + ∑ ℓ : Fin (r - 1), fℓ ℓ), ?_⟩
    calc (masterBorelRestriction (R := ℂ) X I g
            (borelLambda (ComplexPoint W[X,I]) ℂ ^ j *
              (fφ + ∑ ℓ : Fin (r - 1), fℓ ℓ))).2.2
        = borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.special) hfSpec
            (borelLambda (ComplexPoint W[X,I]) ℂ ^ j *
              (fφ + ∑ ℓ : Fin (r - 1), fℓ ℓ)) :=
          congrArg Prod.snd (congrArg Prod.snd (masterBorelRestriction_apply X I g _))
      _ = borelLambda (ComplexPoint Bl[X,I]) ℂ ^ j *
            (masterBorelRestriction (R := ℂ) X I g
              (fφ + ∑ ℓ : Fin (r - 1), fℓ ℓ)).2.2 := by
          rw [map_mul, map_pow, borelCohomologyRingPullback_lambda]
          congr 1
          exact (congrArg Prod.snd (congrArg Prod.snd
            (masterBorelRestriction_apply X I g _))).symm
      _ = borelLambda (ComplexPoint Bl[X,I]) ℂ ^ j *
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt
              (DirectSum.lof ℂ ℕ _ dgr a) := by
          rw [hρ0]
  have hterm : ∀ (j : ℕ) (c : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ),
      ∃ f : BorelCohomologyRing (ComplexPoint W[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g f).2.2 =
          borelLambda (ComplexPoint Bl[X,I]) ℂ ^ j *
            ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt c := by
    intro j c
    induction c using DirectSum.induction_on with
    | zero => exact ⟨0, by simp only [map_zero, mul_zero]; rfl⟩
    | of dgr a =>
        rw [← DirectSum.lof_eq_of ℂ]
        exact hH j dgr a
    | add x y hx hy =>
        obtain ⟨f1, hf1⟩ := hx
        obtain ⟨f2, hf2⟩ := hy
        refine ⟨f1 + f2, ?_⟩
        rw [map_add]
        change (masterBorelRestriction (R := ℂ) X I g f1).2.2 +
            (masterBorelRestriction (R := ℂ) X I g f2).2.2 = _
        rw [hf1, hf2, map_add, mul_add]
  intro q
  let e := borelTrivialActionPolynomialEquiv (ComplexPoint Bl[X,I]) htrivXt
  have hespec := borelTrivialActionPolynomialEquiv_spec (ComplexPoint Bl[X,I]) htrivXt
  have hq : q = e (e.symm q) := (e.apply_symm_apply q).symm
  rw [Polynomial.as_sum_support_C_mul_X_pow (e.symm q)] at hq
  rw [hq]
  have hsumρ : ∀ (s : Finset ℕ) (u : ℕ → BorelCohomologyRing (ComplexPoint W[X,I]) ℂ),
      (masterBorelRestriction (R := ℂ) X I g (∑ j ∈ s, u j)).2.2 =
        ∑ j ∈ s, (masterBorelRestriction (R := ℂ) X I g (u j)).2.2 := by
    intro s u
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
        change (masterBorelRestriction (R := ℂ) X I g (u a)).2.2 +
            (masterBorelRestriction (R := ℂ) X I g (∑ j ∈ s, u j)).2.2 = _
        rw [ih]
  refine ⟨∑ j ∈ (e.symm q).support,
    Classical.choose (hterm j ((e.symm q).coeff j)), ?_⟩
  dsimp only
  rw [hsumρ, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hspec := Classical.choose_spec (hterm j ((e.symm q).coeff j))
  rw [hspec]
  rw [map_mul, map_pow, hespec.1, hespec.2]
  have hc : Commute (borelLambda (ComplexPoint Bl[X,I]) ℂ)
      (ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) htrivXt ((e.symm q).coeff j)) :=
    borelLambda_comm (ComplexPoint Bl[X,I]) ℂ _
  exact (hc.pow_left j).eq

end HodgeAtoms
