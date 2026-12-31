module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.self_intersection_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.hfactor
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **Clause 5 of the support restrictions, conditional on the value at one.** Assuming
that the restriction to the centre `Z = Z(I)` of the Gysin pushforward from the strict
transform `Z × ℙ¹` evaluated at the unit class `1` is `e`, its value on every Borel
class `c` is `e * c`, where `e = Σᵢ cᵢ(N_{Z/X}) · (-λ)^{r-i}`. -/
theorem masterBorelSupportGysin_snd_snd_restriction_eq_e_mul_of_one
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
    let cChern := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
    let e := ∑ a : Fin (r + 1),
      ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (cChern a) *
        (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)
    (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
          (1 : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ))).2.1 = e →
    ∀ c : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ,
      (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)).2.1 = e * c := by
  dsimp only
  intro hU c
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  let ZP := Z ⊗ Pline
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI := projectiveLineScalingProductAction Z
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul ZP
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  -- The product charts and the zero section `Z ⟶ Z × ℙ¹`.
  let p := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
  let sliceX : X.left ⟶ pullback X.hom p :=
    pullback.lift (𝟙 X.left) (X.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.hom p) ⊔ sliceX.ker
  let jm : pullback (I.subschemeι ≫ X.hom) p ⟶ pullback X.hom p :=
    pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
      (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp)
  let pr1 : ZP ⟶ Z := Over.homMk maps.2 (fst Z Pline).w
  let slice0 : Z ⟶ ZP :=
    lift (𝟙 Z) (toUnit Z ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hC : Cprov = C[X,I] := H.choose_spec.choose
  have hiw : (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X I).symm)) ≫ W.hom = ZP.hom := H.choose_spec.choose_spec.choose
  let j : ZP ⟶ W := Over.homMk (maps.1 ≫ eqToHom
      ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X I).symm)) hiw
  have hData := H.choose_spec.choose_spec.choose_spec
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hZP := hCharts.2.2.1
  have hW := hCharts.2.2.2
  -- `j` is a closed immersion, hence a complex-analytic smooth embedding.
  have hjleft : IsClosedImmersion j.left := by
    -- `j.left` is the blow-up of the Cartier centre ideal pulled back along the
    -- base-change of `I.subschemeι`, precomposed with the isomorphism to the master blowup.
    have hsq : IsPullback
        jm
        (pullback.fst (I.subschemeι ≫ X.hom) p) (pullback.fst X.hom p) I.subschemeι := by
      have hj_fst : jm ≫
            pullback.fst X.hom p =
          pullback.fst (I.subschemeι ≫ X.hom) p ≫ I.subschemeι :=
        pullback.lift_fst _ _ _
      have hj_snd : jm ≫
            pullback.snd X.hom p =
          pullback.snd (I.subschemeι ≫ X.hom) p :=
        pullback.lift_snd _ _ _
      refine IsPullback.of_iso_pullback (f := pullback.fst X.hom p) (g := I.subschemeι)
        ⟨hj_fst⟩ ?_ ?_ ?_
      · let pf := pullback.fst (pullback.fst X.hom p) I.subschemeι
        let pg := pullback.snd (pullback.fst X.hom p) I.subschemeι
        have hcond : pf ≫ pullback.fst X.hom p = pg ≫ I.subschemeι := pullback.condition
        have hcond2 : pg ≫ (I.subschemeι ≫ X.hom) = (pf ≫ pullback.snd X.hom p) ≫ p := by
          calc pg ≫ (I.subschemeι ≫ X.hom)
              = (pg ≫ I.subschemeι) ≫ X.hom := (Category.assoc _ _ _).symm
            _ = (pf ≫ pullback.fst X.hom p) ≫ X.hom := by rw [← hcond]
            _ = pf ≫ pullback.fst X.hom p ≫ X.hom := Category.assoc _ _ _
            _ = pf ≫ pullback.snd X.hom p ≫ p := by rw [pullback.condition]
            _ = (pf ≫ pullback.snd X.hom p) ≫ p := (Category.assoc _ _ _).symm
        refine
          { hom := pullback.lift _ (pullback.fst (I.subschemeι ≫ X.hom) p)
              (by exact hj_fst)
            inv := pullback.lift pg (pf ≫ pullback.snd X.hom p) hcond2
            hom_inv_id := ?_
            inv_hom_id := ?_ }
        · apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_fst,
              hj_snd, Category.id_comp]
        · apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            apply pullback.hom_ext
            · rw [Category.assoc, hj_fst, ← Category.assoc, pullback.lift_fst, ← hcond,
                Category.id_comp]
            · rw [Category.assoc, hj_snd, pullback.lift_snd, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    haveI : IsClosedImmersion
        jm :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip inferInstance
    have hD : (Cprov.comap
        jm).IsEffectiveCartierIdeal :=
      HodgeAtoms.iritani_z_times_p1_center_cartier X.hom I
        (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
    haveI : IsIso (Cprov.comap
        jm).blowUpπ :=
      Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible _
        ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible _).mp hD)
    haveI hblow : IsClosedImmersion (Scheme.Hom.blowUpMap
        jm
        Cprov) :=
      isClosedImmersion_blowUpMap_of_isClosedImmersion _ _
    have heq : maps.1 = inv (Cprov.comap
        jm).blowUpπ ≫
          Scheme.Hom.blowUpMap
            jm
            Cprov := rfl
    haveI hmapsCI : IsClosedImmersion maps.1 := by
      rw [heq]
      exact (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.IsClosedImmersion
        (inv (Cprov.comap jm).blowUpπ) (Scheme.Hom.blowUpMap jm Cprov)).mpr hblow
    have hjleft' : j.left = maps.1 ≫ CategoryTheory.eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm) := rfl
    haveI : IsIso (CategoryTheory.eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)) :=
      (CategoryTheory.eqToIso ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)).isIso_hom
    haveI h2CI : IsClosedImmersion (CategoryTheory.eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)) := inferInstance
    have hcomp : IsClosedImmersion (maps.1 ≫ CategoryTheory.eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)) :=
      (inferInstance : MorphismProperty.IsMultiplicative @AlgebraicGeometry.IsClosedImmersion).comp_mem
        maps.1 _ hmapsCI h2CI
    exact hcomp
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap j) := by
    haveI := hjleft
    exact closedImmersion_complexPoint_isSmoothEmbedding j (d + r + 1) (d + 1)
  have hslice0 : ∀ (t : ℂˣ) (z : ComplexPoint Z),
      Point.continuousMap slice0 (t • z) = t • Point.continuousMap slice0 z := by
    intro t z
    have htz : t • z = z := rfl
    rw [htz]
    let t₀ := ClosedPointAction.pointsEquiv.symm t
    have hzu : z ≫ toUnit Z = 𝟙 (𝟙_ (Over S)) := toUnit_unique _ _
    have hLHS : z ≫ lift (𝟙 Z) (toUnit Z ≫
        scalingActionEndpoint (B := S) (0 : Fin 2)) =
        lift z (scalingActionEndpoint (B := S) (0 : Fin 2)) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, hzu]
      exact congrArg (fun f => lift z f) (Category.id_comp _)
    have hd : lift t₀ (lift z (scalingActionEndpoint (B := S) (0 : Fin 2))) ≫
        (snd (Grp.X T) ZP ≫ snd Z Pline) =
        scalingActionEndpoint (B := S) (0 : Fin 2) := by
      rw [← Category.assoc, lift_snd, lift_snd]
    have hc1 : lift t₀ (lift z (scalingActionEndpoint (B := S) (0 : Fin 2))) ≫
        (snd (Grp.X T) ZP ≫ fst Z Pline) = z := by
      rw [← Category.assoc, lift_snd, lift_fst]
    have hlem : lift t₀ (𝟙 (𝟙_ (Over S))) ≫
        (Grp.X T ◁ scalingActionEndpoint (B := S) (0 : Fin 2)) =
        lift t₀ (scalingActionEndpoint (B := S) (0 : Fin 2)) := by
      rw [lift_whiskerLeft, Category.id_comp]
    have hfixed : scalingActionEndpoint (B := S) (0 : Fin 2) =
        lift t₀ (scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
          projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
      calc scalingActionEndpoint (B := S) (0 : Fin 2)
          = 𝟙 (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) (0 : Fin 2) :=
            (Category.id_comp _).symm
        _ = (lift t₀ (𝟙 (𝟙_ (Over S))) ≫ snd (Grp.X T) (𝟙_ (Over S))) ≫
              scalingActionEndpoint (B := S) (0 : Fin 2) := by rw [lift_snd]
        _ = lift t₀ (𝟙 (𝟙_ (Over S))) ≫
              (snd (Grp.X T) (𝟙_ (Over S)) ≫
                scalingActionEndpoint (B := S) (0 : Fin 2)) :=
            Category.assoc _ _ _
        _ = lift t₀ (𝟙 (𝟙_ (Over S))) ≫
              ((Grp.X T ◁ scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
                projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)) := by
            rw [← scalingActionEndpoint_fixed (0 : Fin 2)]
        _ = (lift t₀ (𝟙 (𝟙_ (Over S))) ≫
              (Grp.X T ◁ scalingActionEndpoint (B := S) (0 : Fin 2))) ≫
                projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) :=
            (Category.assoc _ _ _).symm
        _ = lift t₀ (scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
              projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
            rw [hlem]
    have hc2 : lift t₀ (lift z (scalingActionEndpoint (B := S) (0 : Fin 2))) ≫
        (lift (fst (Grp.X T) ZP) (snd (Grp.X T) ZP ≫ snd Z Pline) ≫
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) =
        lift t₀ (scalingActionEndpoint (B := S) (0 : Fin 2)) ≫
          projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
      rw [← Category.assoc, comp_lift, lift_fst, hd, projectiveLineChartAction_smul]
    rw [show Point.continuousMap slice0 z =
        lift z (scalingActionEndpoint (B := S) (0 : Fin 2)) from hLHS]
    change lift z (scalingActionEndpoint (B := S) (0 : Fin 2)) =
      t₀ • lift z (scalingActionEndpoint (B := S) (0 : Fin 2))
    rw [Hom.smul_def, projectiveLineScalingProductAction_smul,
      projectiveLineScalingProductMorphism_def, comp_lift, hc1, hc2, ← hfixed]
  have hfg : ∀ (t : ℂˣ) (y : ComplexPoint Z),
      ((Point.continuousMap j).comp (Point.continuousMap slice0)) (t • y) =
        t • ((Point.continuousMap j).comp (Point.continuousMap slice0)) y :=
    fun t y => by
      rw [ContinuousMap.comp_apply, hslice0 t y]
      exact hj t _
  have hcompSlicePr1 : ∀ (t : ℂˣ) (y : ComplexPoint Z),
      ((Point.continuousMap pr1).comp (Point.continuousMap slice0)) (t • y) =
        t • ((Point.continuousMap pr1).comp (Point.continuousMap slice0)) y :=
    fun t y => by
      rw [ContinuousMap.comp_apply, hslice0 t y]
      exact hproj t _
  have hcongr : ∀ {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
      {f g : C(Y, Y')}
      (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
      (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y) (h : f = g)
      (x : BorelCohomologyRing Y' ℂ),
      borelCohomologyRingPullback (R := ℂ) f hf x =
        borelCohomologyRingPullback (R := ℂ) g hg x := by
    intro Y Y' _ _ _ _ _ _ f g hf hg h x
    subst h
    rfl
  -- `j` after the zero slice is the centre component.
  have hslicej : slice0 ≫ j = g.centerComponent := by
    let Y := X ⊗ Pline
    let C := masterBlowupCentre X I
    have tr (J K : Y.left.IdealSheafData) (e : J = K) :
        eqToHom (congrArg Scheme.IdealSheafData.blowUp e) ≫ K.blowUpπ = J.blowUpπ := by
      subst K
      simp
    have hCπ : eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ =
        Cprov.blowUpπ := tr Cprov C hC
    have heq :
        eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
          (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) =
          eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) := by
      rw [eqToHom_trans]
    let jP : ZP ⟶ Y :=
      Over.homMk
        jm
        (by
          change pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
              (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
              (pullback.fst X.hom p ≫ X.hom) =
            pullback.fst (I.subschemeι ≫ X.hom) p ≫ (I.subschemeι ≫ X.hom)
          calc
            _ = (pullback.map (I.subschemeι ≫ X.hom) p X.hom p I.subschemeι
                (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) ≫
                pullback.fst X.hom p) ≫ X.hom := by simp [Category.assoc]
            _ = (pullback.fst (I.subschemeι ≫ X.hom) p ≫ I.subschemeι) ≫ X.hom := by
              simp [Category.assoc, pullback.lift_fst]
            _ = pullback.fst (I.subschemeι ≫ X.hom) p ≫
                  (I.subschemeι ≫ X.hom) := by simp [Category.assoc])
    have hmaps : maps.1 ≫ Cprov.blowUpπ = jP.left := by
      have h := (HodgeAtoms.iritaniZTimesP1StrictTransformClosedImmersion_api
        X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim
        zero hzero).1
      exact h
    have hcomp : maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I) ≫ C.blowUpπ =
        maps.1 ≫ Cprov.blowUpπ := by
      calc
        _ = maps.1 ≫ ((eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
            (masterBlowup_left X I).symm) ≫ eqToHom (masterBlowup_left X I)) ≫ C.blowUpπ) := by
          exact congrArg (fun f => maps.1 ≫ f) (Category.assoc _ _ _).symm
        _ = maps.1 ≫ (eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ) := by
          exact congrArg (fun f => maps.1 ≫ (f ≫ C.blowUpπ)) heq
        _ = maps.1 ≫ Cprov.blowUpπ :=
          congrArg (fun f => maps.1 ≫ f) hCπ
    have hImap : j.left ≫ (masterBlowupBlowdown X I).left = jP.left := by
      dsimp [j]
      rw [masterBlowupBlowdown_left]
      simpa only [Category.assoc] using hcomp.trans hmaps
    have hjPeq : j ≫ masterBlowupBlowdown X I = jP := Over.OverMorphism.ext hImap
    have hjJ : jP = (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline := by
      apply CartesianMonoidalCategory.hom_ext
      · apply Over.OverMorphism.ext
        have hf1 : (jP ≫ fst X Pline).left =
            (fst Z[X,I] Pline).left ≫ I.subschemeι := by
          simp only [jP, Over.comp_left, Over.homMk_left, Over.fst_left]
          exact pullback.lift_fst _ _ _
        have hf2 : (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
              𝟙 Pline) ≫ fst X Pline).left =
            (fst Z[X,I] Pline).left ≫ I.subschemeι := by
          have h := congrArg CommaMorphism.left
            (CartesianMonoidalCategory.tensorHom_fst
              (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
          simpa using h
        simp only [Over.comp_left]
        exact hf1.trans hf2.symm
      · apply Over.OverMorphism.ext
        have hs1 : (jP ≫ snd X Pline).left = (snd Z[X,I] Pline).left := by
          simp only [jP, Over.comp_left, Over.homMk_left, Over.snd_left]
          exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        have hs2 : (((Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ
              𝟙 Pline) ≫ snd X Pline).left =
            (snd Z[X,I] Pline).left := by
          have h := congrArg CommaMorphism.left
            (CartesianMonoidalCategory.tensorHom_snd
              (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) (𝟙 Pline))
          simpa using h
        simp only [Over.comp_left]
        exact hs1.trans hs2.symm
    have hjW : j ≫ masterBlowupBlowdown X I =
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline := hjPeq.trans hjJ
    exact zeroSlice_comp_eq_centerComponent X I g j hjW
  have hcomp2factor : Point.continuousMap g.centerComponent =
      (Point.continuousMap j).comp (Point.continuousMap slice0) := by
    rw [← hslicej]
    apply ContinuousMap.ext
    intro z
    show z ≫ (slice0 ≫ j) = (z ≫ slice0) ≫ j
    exact (Category.assoc z slice0 j).symm
  have hZc : ∀ (t : ℂˣ) (z : ComplexPoint Z),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have hρ := masterBorelRestriction_apply (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)
  have hbaseval : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap slice0) hslice0
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap j) hj
        (finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
          (Point.continuousMap j) hj hZP hW 1)) =
      ∑ a : Fin (r + 1),
        ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl)
          ((masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose a) *
            (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val) := by
    refine (borelCohomologyRingPullback_comp (R := ℂ) (Point.continuousMap j) hj
      (Point.continuousMap slice0) hslice0 hfg _).symm.trans ?_
    refine (hcongr hfg hZc hcomp2factor.symm _).trans ?_
    have hρ1 := masterBorelRestriction_apply (R := ℂ) X I g
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z) ℂ))
    have hpush1 : ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z) ℂ)) =
        finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
          (Point.continuousMap j) hj hZP hW
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj 1) :=
      masterBorelSupportGysin_snd_snd_apply X I r hr hcodim g
        (1 : BorelCohomologyRing (ComplexPoint Z) ℂ)
    have hpr1_one : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj
        (1 : BorelCohomologyRing (ComplexPoint Z) ℂ) = 1 := map_one _
    have hceq : (masterBorelRestriction (R := ℂ) X I g
        ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
          (1 : BorelCohomologyRing (ComplexPoint Z) ℂ))).2.1 =
        borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent) hZc
          (finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
            (Point.continuousMap j) hj hZP hW 1) := by
      refine (congrArg (fun z => z.2.1) hρ1).trans ?_
      rw [hpush1, hpr1_one]
    exact hceq.symm.trans hU
  have hpr1 : slice0 ≫ pr1 = 𝟙 Z := by
    have hprEq : pr1 = fst Z Pline := by
      apply Over.OverMorphism.ext
      rfl
    rw [hprEq]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hmap : (Point.continuousMap pr1).comp (Point.continuousMap slice0) =
      ContinuousMap.id (ComplexPoint Z) := by
    apply ContinuousMap.ext
    intro z
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
    show (z ≫ slice0) ≫ pr1 = z
    rw [Category.assoc, hpr1, Category.comp_id]
  have hstep6 : borelCohomologyRingPullback (R := ℂ) (Point.continuousMap slice0) hslice0
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj c) = c := by
    refine (borelCohomologyRingPullback_comp (R := ℂ) (Point.continuousMap pr1) hproj
      (Point.continuousMap slice0) hslice0 hcompSlicePr1 c).symm.trans ?_
    exact borelCohomologyRingPullback_eq_id_apply _ hcompSlicePr1 (fun _ _ => rfl) hmap c
  have hpush : ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2) c =
      finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
        (Point.continuousMap j) hj hZP hW
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj c) :=
    masterBorelSupportGysin_snd_snd_apply X I r hr hcodim g c
  have hgen := finiteBorelComplexGysin_selfIntersection_smoothEmbedding (d + 1) (d + r + 1)
    (by omega) (by omega) (Point.continuousMap j) hj hfemb hZP hW
    (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj c)
  refine (congrArg (fun z => z.2.1) hρ).trans ?_
  show borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp))
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c) =
        (∑ a : Fin (r + 1),
          ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl)
            ((masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose a) *
              (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)) * c
  rw [hpush]
  refine (hcongr hZc hfg hcomp2factor _).trans ?_
  rw [borelCohomologyRingPullback_comp (R := ℂ) (Point.continuousMap j) hj
    (Point.continuousMap slice0) hslice0 hfg,
    hgen, map_mul, hstep6, hbaseval]

end HodgeAtoms
