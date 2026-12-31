module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_thom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle_public.weightOneLineBundle_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.chern_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_thom
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_orientation
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_orientation.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_thom.api
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- The degree-two complex Thom class of the pulled-back weight-one line bundle on a
finite Borel model, cast from the real rank of `ℂ` to `2`. -/
noncomputable def borelStageThomClass2 (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    (TauCeti.thomPair ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
  Complex.finrank_real_complex ▸ borelWeightOneThomClass Y s

/-- The degree-two complex Euler class of the pulled-back weight-one line bundle on the
`s`-th finite Borel model. -/
noncomputable def borelStageEulerClass (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
  TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
    2 (borelStageThomClass2 Y s)

/-- Unfolding equation for `borelStageThomClass2`. -/
theorem borelStageThomClass2_eq (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    borelStageThomClass2 Y s =
      Complex.finrank_real_complex ▸ borelWeightOneThomClass Y s := by
  rfl

/-- Unfolding equation for `borelStageEulerClass`. -/
theorem borelStageEulerClass_eq (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    borelStageEulerClass Y s =
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
        2) (borelStageThomClass2 Y s) := by
  rfl

/-- Degree casts commute with evaluating the complex Euler class of a real vector bundle. -/
theorem eulerClass_degree_cast_int_apply
    {B : Type} [TopologicalSpace B]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
    {a b : ℕ} (h : a = b)
    (u : (TauCeti.thomPair ℂ E).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a) :
    h ▸ ((TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ E a).hom u) =
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ E b).hom (h ▸ u) := by
  cases h
  rfl

/-- The coefficient-changed Thom class of an oriented bundle has Euler value equal to the
ULift comparison of the coefficient change of its integral Euler value. -/
theorem eulerClass_relativeCoefficientChange_thomClass_ulift
    {B : Type} [TopologicalSpace B]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
    (o : TauCeti.VectorBundleOrientation ℂ E (Fin 2))
    (hd : Module.finrank ℝ ℂ = 2) :
    (hd ▸ (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ E
        (Module.finrank ℝ ℂ)).hom
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
          (TauCeti.thomPair ℂ E)).1.2 (Module.finrank ℝ ℂ)).hom
          (hd ▸ o.thomClass hd))) =
      singularCohomologyULiftEquiv ℂ (TopCat.of B) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 2
          ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
            (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ ℂ _ _ E _ _ _ _ _ _ 2).hom
            (o.thomClass hd))) := by
  have hmain := eulerClass_hom_singularRelativeCoefficientChange_thomClass
    (F := ℂ) (E := E) (r := 1) o hd (K := ℂ) (Int.castRingHom ℂ)
  rw [HomologicalComplex.homologyMapIso_hom] at hmain
  have hz := singularCohomologyULiftEquiv_apply ℂ (TopCat.of B) 2
    ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 2
      ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) B _ ℂ _ _ E _ _ _ _ _ _ 2).hom
        (o.thomClass hd)))
  exact hmain.trans hz.symm

/-- The stage-`s` Euler class equals the ULift comparison applied to the coefficient-changed
integral Euler value of the pulled-back weight-one orientation. -/
theorem borelStageEulerClass_eq_uliftCoefficientChange (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    borelStageEulerClass Y s =
      singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y s)) 2
        ((singularCoefficientChange (Int.castRingHom ℂ)
          (TopCat.of (borelApproximation Y s))).1.2 2
          ((@TauCeti.eulerClass (ModuleCat ℤ) _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ ModuleCat.instLinear
            (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ ℂ _ _
            ((⇑(finiteModelProjectiveProjection Y s)) *ᵖ (weightOneLineBundle s).Fiber)
            _ _ _ _ _ _ 2).hom
            (((weightOneOrientation s).pullback (finiteModelProjectiveProjection Y s)).thomClass
              Complex.finrank_real_complex))) := by
  let P := TauCeti.ComplexProjectiveSpace s
  let F : P → Type := (weightOneLineBundle s).Fiber
  let f := finiteModelProjectiveProjection Y s
  let E : (borelApproximation Y s) → Type := (⇑f) *ᵖ F
  have hd : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let o : TauCeti.VectorBundleOrientation ℂ E (Fin 2) :=
    (weightOneOrientation s).pullback f
  let eInt : (TopCat.of (borelApproximation Y s)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
    (@TauCeti.eulerClass (ModuleCat ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ ℂ _ _
      E _ _ _ _ _ _ 2).hom (o.thomClass hd)
  change borelStageEulerClass Y s =
    singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y s)) 2
      ((singularCoefficientChange (Int.castRingHom ℂ)
        (TopCat.of (borelApproximation Y s))).1.2 2 eInt)
  change (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber) 2)
      (Complex.finrank_real_complex ▸ borelWeightOneThomClass Y s) = _
  rw [borelWeightOneThomClass_eq]
  have hc := eulerClass_degree_cast_int_apply (E := E)
    (a := Module.finrank ℝ ℂ) (b := 2) Complex.finrank_real_complex
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ E)).1.2 (Module.finrank ℝ ℂ)).hom
      ((show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex]) ▸ o.thomClass hd))
  refine hc.symm.trans ?_
  exact eulerClass_relativeCoefficientChange_thomClass_ulift
    (B := borelApproximation Y s) (E := E) o hd

/-- The stage-`s` Euler class is minus the pullback of the weight-one Chern class from
complex projective `s`-space. -/
theorem borelStageEulerClass_eq_neg_pullback (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    borelStageEulerClass Y s =
      -(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y s)) 2).hom
        (weightOneChernClass s) := by
  let P := TauCeti.ComplexProjectiveSpace s
  let F : P → Type := (weightOneLineBundle s).Fiber
  let f := finiteModelProjectiveProjection Y s
  let E : (borelApproximation Y s) → Type := (⇑f) *ᵖ F
  have hd : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let h12 : (1 + 1 : ℕ) = 2 := rfl
  let o0 : TauCeti.VectorBundleOrientation ℂ F (Fin 2) :=
    (TauCeti.VectorBundleOrientation.complex ℂ F).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2))
  let o : TauCeti.VectorBundleOrientation ℂ E (Fin 2) :=
    (weightOneOrientation s).pullback f
  let β : (TauCeti.thomPair ℂ E).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
    o.thomClass hd
  let eInt : (TopCat.of (borelApproximation Y s)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
    (@TauCeti.eulerClass (ModuleCat ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ ℂ _ _
      E _ _ _ _ _ _ 2).hom (o.thomClass hd)
  have heuler :
      borelStageEulerClass Y s =
        singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y s)) 2
          ((singularCoefficientChange (Int.castRingHom ℂ)
            (TopCat.of (borelApproximation Y s))).1.2 2 eInt) :=
    borelStageEulerClass_eq_uliftCoefficientChange Y s
  -- Degree casts commute with the integral Euler class and with cohomology pullbacks.
  have cast_euler : ∀ {a b : ℕ} (h : a = b)
      (u : (TauCeti.thomPair ℂ E).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) a),
      (TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E b).hom (h ▸ u) =
      h ▸ ((TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E a).hom u) := by
    intro a b h u
    cases h
    rfl
  have cast_map : ∀ {a b : ℕ} (h : a = b)
      (u : (TopCat.of P).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) a),
      h ▸ (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom f) a).hom u =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom f) b).hom (h ▸ u) := by
    intro a b h u
    cases h
    rfl
  have hbeta_euler :
      (TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E 2).hom β =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom f) 2
          (h12 ▸ o0.eulerClass hd) := by
    change (TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E 2).hom
        (h12 ▸ ((weightOneOrientation s).pullback f).thomClass hd) = _
    rw [cast_euler h12]
    have hdef : (TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E (1 + 1)).hom
          (((weightOneOrientation s).pullback f).thomClass hd) =
        ((weightOneOrientation s).pullback f).eulerClass hd := by
      rw [TauCeti.VectorBundleOrientation.eulerClass_def]
    rw [hdef]
    have hpull : ((weightOneOrientation s).pullback f) = o0.pullback f := by
      rw [weightOneOrientation_eq_complex s]
    rw [hpull]
    rw [TauCeti.VectorBundleOrientation.eulerClass_pullback o0 hd f]
  have hline :
      o0.eulerClass hd =
        TauCeti.lineFirstChernClass ℂ F (Module.finrank_self ℂ) := by
    rw [TauCeti.lineFirstChernClass_def, TauCeti.complexEulerClass_def]
  have hbeta_line :
      h12 ▸ o0.eulerClass hd =
        TauCeti.lineFirstChernClass ℂ F (Module.finrank_self ℂ) := by
    rw [hline]
  have hcoeff := singularCohomologyMap_uliftEquiv_coefficientChange
    (X := TopCat.of (borelApproximation Y s)) (Y := TopCat.of P)
    (TopCat.ofHom f) 2 (TauCeti.lineFirstChernClass ℂ F (Module.finrank_self ℂ))
  letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin s → ℂ) P
  letI := weightOneLineBundle_holomorphic s
  have hchern := complexIntegralClass_integralFirstChernClass_eq s P F
  have hweight :
      singularCohomologyULiftEquiv ℂ (TopCat.of P) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of P)).1.2 2
          (TauCeti.lineFirstChernClass ℂ F (Module.finrank_self ℂ))) =
        -weightOneChernClass s := by
    rw [weightOneChernClass_def s]
    simpa using congrArg Neg.neg hchern.symm
  have htr : (TauCeti.eulerClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ E 2).hom β = eInt :=
    eulerClass_hom_preadditiveIntLinear_eq_instLinear (E := E) 2 β
  refine heuler.trans ?_
  rw [← htr]
  rw [hbeta_euler, hbeta_line, ← hcoeff, hweight, map_neg]

end HodgeAtoms
