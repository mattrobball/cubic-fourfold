module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.def.stack_layer.complex_algebraic_space_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
import HodgeAtoms.Nodes.def.stack_layer.complex_algebraic_space_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "lbl" => (![MasterFixedComponent.X, MasterFixedComponent.Z, MasterFixedComponent.Xt] : Fin 3 → MasterFixedComponent)

/-- Local `ℚ`-module structure on complex cohomology used to reindex coefficients. -/
local instance OrdinaryCohomologyRingRatModule' (F : Type) [TopologicalSpace F] :
    Module ℚ (OrdinaryCohomologyRing F ℂ) :=
  Module.compHom _ (algebraMap ℚ ℂ)

/-- Pulling along a composite of continuous maps is the composite of the pullbacks,
with rational coefficients. -/
theorem ordinaryCohomologyPullback_comp_ℚ {U V W : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace W]
    (f : C(U, V)) (g : C(V, W)) (x : OrdinaryCohomologyRing W ℚ) :
    ordinaryCohomologyPullback ℚ (g.comp f) x =
      ordinaryCohomologyPullback ℚ f (ordinaryCohomologyPullback ℚ g x) := by
  have h : ordinaryCohomologyPullback ℚ ((TopCat.ofHom f) ≫ (TopCat.ofHom g)).hom x =
      ordinaryCohomologyPullback ℚ (TopCat.ofHom f).hom
        (ordinaryCohomologyPullback ℚ (TopCat.ofHom g).hom x) := by
    ext r
    rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply,
      Stack.ordinaryCohomologyPullback_apply, TopCat.singularCohomologyMap_comp]
    rfl
  rw [← TopCat.ofHom_comp] at h
  rwa [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom] at h

/-- Pulling classes back along the identity continuous map is the identity, with
rational coefficients. -/
theorem ordinaryCohomologyPullback_id_ℚ (U : Type) [TopologicalSpace U]
    (x : OrdinaryCohomologyRing U ℚ) :
    ordinaryCohomologyPullback ℚ (ContinuousMap.id U) x = x := by
  have h := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℚ (𝟙 (TopCat.of U)) x
  rw [TopCat.hom_id] at h
  ext r
  rw [h, TopCat.singularCohomologyMap_id]
  rfl

/-- The tensor-product map from localized rational Betti coefficients into localized
complex Betti coefficients is surjective: degreewise, complex tensor products of the
rational comparison are isomorphic to complex cohomology by the universal coefficient
theorem, and the trivial-torus scalar extension is split by the rational-to-complex
comparison. This is the coefficient part of surjectivity of
`complexifyFixedBorelCoefficients`. -/
theorem complexify_tensor_surjective
    (F : Type) [TopologicalSpace F]
    (hfin : ∀ q : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of F) q : Type)) :
    Function.Surjective
      ((TensorProduct.mapOfCompatibleSMul ℂ ℚ A A (OrdinaryCohomologyRing F ℂ)).comp
        (((DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap).baseChange
          A)) := by
  classical
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    induction w using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of q wq =>
      obtain ⟨E, hE⟩ := rationalTensorComplexEquiv_exists F hfin q
      have key : ∀ u : ℂ ⊗[ℚ] ratCoh (TopCat.of F) q,
          ∃ x : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ,
            ((TensorProduct.mapOfCompatibleSMul ℂ ℚ A A (OrdinaryCohomologyRing F ℂ)).comp
              (((DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap).baseChange
                A)) x = a ⊗ₜ[ℂ] DirectSum.of _ q (E u) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul c r =>
          refine ⟨(a * algebraMap ℂ A c) ⊗ₜ[ℚ] DirectSum.of _ q r, ?_⟩
          have hc : c • (1 ⊗ₜ[ℚ] r) = c ⊗ₜ[ℚ] r := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hEc : E (c ⊗ₜ[ℚ] r) = c • rationalToComplexCohomology (TopCat.of F) q r := by
            rw [← hc, map_smul, hE]
          have hch : ((DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap)
                (DirectSum.of _ q r) =
              DirectSum.of _ q (rationalToComplexCohomology (TopCat.of F) q r) := by
            rw [AddMonoidHom.coe_toRatLinearMap]
            exact DirectSum.map_of _ _ _
          show (TensorProduct.mapOfCompatibleSMul ℂ ℚ A A (OrdinaryCohomologyRing F ℂ))
              ((((DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap).baseChange
                A) ((a * algebraMap ℂ A c) ⊗ₜ[ℚ] DirectSum.of _ q r)) = _
          have hsm : ∀ y : stageCoh (TopCat.of F) q,
              DirectSum.of (stageCoh (TopCat.of F)) q (c • y) =
                c • DirectSum.of (stageCoh (TopCat.of F)) q y :=
            fun y => map_smul (DirectSum.lof ℂ ℕ (stageCoh (TopCat.of F)) q) c y
          rw [LinearMap.baseChange_tmul, hch, TensorProduct.mapOfCompatibleSMul_tmul, hEc,
            hsm, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
          rfl
        | add u v hu hv =>
          obtain ⟨x₁, hx₁⟩ := hu
          obtain ⟨x₂, hx₂⟩ := hv
          refine ⟨x₁ + x₂, ?_⟩
          rw [map_add, hx₁, hx₂, ← TensorProduct.tmul_add, ← map_add, ← map_add]
      obtain ⟨x, hx⟩ := key (E.symm wq)
      rw [LinearEquiv.apply_symm_apply] at hx
      exact ⟨x, hx⟩
    | add w₁ w₂ hw₁ hw₂ =>
      obtain ⟨x₁, hx₁⟩ := hw₁
      obtain ⟨x₂, hx₂⟩ := hw₂
      refine ⟨x₁ + x₂, ?_⟩
      rw [map_add, hx₁, hx₂, ← TensorProduct.tmul_add]
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨x₁, hx₁⟩ := hy₁
    obtain ⟨x₂, hx₂⟩ := hy₂
    refine ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩

/-- The map from localized rational Betti coefficients to the localized Borel loop of a
trivial action is surjective: the trivial-action comparison is an isomorphism and the
coefficient part is surjective by the degreewise universal coefficient theorem. -/
theorem complexifyFixedBorelCoefficients_surjective
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (hfin : ∀ q : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of F) q : Type)) :
    Function.Surjective (complexifyFixedBorelCoefficients F htriv) := by
  have htr : Function.Surjective ((trivialActionLocalizedHom F htriv).toLinearMap) :=
    (trivialActionLocalizedHom_bijective F htriv).surjective
  have hTC := complexify_tensor_surjective F hfin
  rw [complexifyFixedBorelCoefficients_def]
  exact htr.comp hTC

/-- The pullback map from the rational Betti model of the analytification to that of the
complex points is surjective after localization: the continuous map between complex
points and the analytification is a homeomorphism for each fixed component of a master
fixed variety, and its induced pullback on rational cohomology is bijective. -/
theorem nativeMap_surjective
    (F V : Over S) (h : F = V)
    [IsProper V.hom] [IsProjective V.hom] [Smooth V.hom]
    [MulAction ℂˣ (ComplexPoint V)] [ContinuousSMul ℂˣ (ComplexPoint V)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint V), t • x = x)
    (hfin : ∀ q : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint V)) q : Type)) :
    Function.Surjective (fun c =>
      complexifyFixedBorelCoefficients (ComplexPoint V) htriv
        ((ordinaryCohomologyPullback ℚ
          (((complexAlgebraicSpaceSchemeMap F (𝟙 (Space(F)))).hom).comp
            (Point.continuousMap (eqToHom h.symm)))).toLinearMap.baseChange A c)) := by
  set f := ((complexAlgebraicSpaceSchemeMap F (𝟙 (Space(F)))).hom).comp
    (Point.continuousMap (eqToHom h.symm)) with hf
  let cmpF := IsHomeomorph.homeomorph ((complexAlgebraicSpaceSchemeMap F (𝟙 (Space(F)))).hom)
    (isHomeomorph_complexAlgebraicSpaceSchemeMap_id F)
  let H₀ : ComplexPoint V ≃ₜ ↥(An(F)) := (Point.isoMapHomeomorph (eqToIso h.symm)).trans cmpF
  have hf' : f = H₀.toContinuousMap := by
    refine ContinuousMap.ext fun z => ?_
    show ((complexAlgebraicSpaceSchemeMap F (𝟙 (Space(F)))).hom) (Point.continuousMap _ z) =
      (Point.isoMapHomeomorph (eqToIso h.symm)).trans cmpF z
    rw [Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply, Point.isoMapHomeomorph_apply]
    rfl
  set Ψ := H₀.symm.toContinuousMap with hΨ
  have hcompΨΦ : Ψ.comp f = ContinuousMap.id (ComplexPoint V) := by
    rw [hf']
    refine ContinuousMap.ext fun z => ?_
    exact Homeomorph.symm_apply_apply H₀ z
  have hcompΦΨ : f.comp Ψ = ContinuousMap.id (↥(An(F))) := by
    rw [hf']
    refine ContinuousMap.ext fun z => ?_
    exact Homeomorph.apply_symm_apply H₀ z
  have hbij : Function.Bijective (ordinaryCohomologyPullback ℚ f) := by
    constructor
    · intro x y hxy
      have h2 := congrArg (ordinaryCohomologyPullback ℚ Ψ) hxy
      rw [← ordinaryCohomologyPullback_comp_ℚ Ψ f x, hcompΦΨ, ordinaryCohomologyPullback_id_ℚ,
        ← ordinaryCohomologyPullback_comp_ℚ Ψ f y, hcompΦΨ, ordinaryCohomologyPullback_id_ℚ] at h2
      exact h2
    · intro y
      exact ⟨ordinaryCohomologyPullback ℚ Ψ y, by
        rw [← ordinaryCohomologyPullback_comp_ℚ f Ψ y, hcompΨΦ, ordinaryCohomologyPullback_id_ℚ]⟩
  let e : OrdinaryCohomologyRing ↥(An(F)) ℚ ≃ₗ[ℚ]
      OrdinaryCohomologyRing (ComplexPoint V) ℚ :=
    LinearEquiv.ofBijective (ordinaryCohomologyPullback ℚ f).toLinearMap hbij
  have hPB : Function.Surjective ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A) :=
    (LinearEquiv.baseChange ℚ A _ _ e).surjective
  exact (complexifyFixedBorelCoefficients_surjective (ComplexPoint V) htriv
    hfin).comp hPB

/-- The Euler-specification conjunct of the localization formula is satisfiable: the
map from the localized rational Betti model of a fixed component into its localized
Borel loop cohomology is surjective, because pullback along the homeomorphism from
complex points to the analytification is bijective, complexification of coefficients
is surjective after the localization (by the degreewise rational-to-complex comparison),
and the trivial-torus comparison is an isomorphism. This is the existential half of the
`eulerSpec` specification; it is independent of the choice of witnesses. -/
theorem seidelPairingLocalizationFormulaEulerSpec
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (k : ℤ) (_hk : k = -1 ∨ k = 1) :
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let F (j : Fin 3) := (seidelMasterComponent g (label j)).1
    let points (V : Over S) := (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
    let native (j : Fin 3) {V : Over S} (h : F j = V) (c : A ⊗[ℚ] OrdinaryCohomologyRing (An(F j)) ℚ) :=
      letI : MulAction ℂˣ (ComplexPoint V) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V))
      letI := trivialTorusAction_continuousSMul (ComplexPoint V)
      let f := (points (F j)).comp (Point.continuousMap (eqToHom h.symm))
      complexifyFixedBorelCoefficients (ComplexPoint V) (fun _ _ => rfl)
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A c)
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    ∃ e s : ∀ j, A ⊗[ℚ] OrdinaryCohomologyRing (An(F j)) ℚ,
      (native 0 (seidelMasterComponent_scheme g .X) (e 0) = (Xf 0).val.val) ∧
      (native 1 (seidelMasterComponent_scheme g .Z) (e 1) = ((Zn 0) * (Zp 0)).val.val) ∧
      (native 2 (seidelMasterComponent_scheme g .Xt) (e 2) = (Tf 0).val.val) ∧
      (native 0 (seidelMasterComponent_scheme g .X) (s 0) = (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1)) ∧
      (native 1 (seidelMasterComponent_scheme g .Z) (s 1) = (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val)) ∧
      (native 2 (seidelMasterComponent_scheme g .Xt) (s 2) = (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val)) := by
  classical
  obtain ⟨P⟩ := (inferInstance : IsProjective X.structureMap).nonempty_presentation
  have hPimm := P.isClosedImmersion
  let PZ : ProjectiveSpace.Presentation (I.subschemeι ≫ X.over.hom) := {
    ambientDimension := P.ambientDimension
    immersion := I.subschemeι ≫ P.immersion
    immersion_toBase := by
      show (I.subschemeι ≫ P.immersion) ≫
        ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ) =
        I.subschemeι ≫ X.structureMap
      rw [Category.assoc, P.immersion_toBase] }
  have : IsProjective (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    (blowup_projectivity (X := X.over) I).2
  have : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := ⟨⟨PZ⟩⟩
  have : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    ‹Smooth (I.subschemeι ≫ X.over.hom)›
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hBl : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme)
      (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
  have : Smooth (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    SmoothOfRelativeDimension.smooth (TopologicalSpace.dim X.scheme) _
  have hfinCP : ∀ (V : Over S) [IsProper V.hom] [IsProjective V.hom] [Smooth V.hom] (q : ℕ),
      Module.Finite ℚ
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint V)) q : Type) := by
    intro V hP hP2 hSm q
    have hfin' := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ V q
    have hfinQ : Module.Finite ℚ (Homology ℚ (TopCat.of (ComplexPoint V)) q) := hfin'
    have := hfinQ
    have := (Module.finite_dual_iff (K := ℚ)
      (V := Homology ℚ (TopCat.of (ComplexPoint V)) q)).mpr hfinQ
    exact Module.Finite.equiv
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint V)) q).symm
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  have hsurjX := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.X).1)
    X.over (seidelMasterComponent_scheme g .X) (fun _ _ => rfl) (hfinCP X.over)
  have hsurjZ := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Z).1)
    (Over.mk (I.subschemeι ≫ X.over.hom)) (seidelMasterComponent_scheme g .Z)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.subschemeι ≫ X.over.hom)))
  have hsurjXt := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Xt).1)
    (Over.mk (I.blowUpπ ≫ X.over.hom)) (seidelMasterComponent_scheme g .Xt)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.blowUpπ ≫ X.over.hom)))
  obtain ⟨e0, he0⟩ := hsurjX ((seidelNormalFactorXUnit X.over I r hr hcodim g 0).val.val)
  obtain ⟨e1, he1⟩ :=
    hsurjZ (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0)).val.val)
  obtain ⟨e2, he2⟩ := hsurjXt ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0).val.val)
  obtain ⟨s0, hs0⟩ := hsurjX (if k = -1 then ((seidelNormalFactorXUnit X.over I r hr hcodim g 0) *
      (seidelNormalFactorXUnit X.over I r hr hcodim g (-1)))⁻¹.val.val else 1)
  obtain ⟨s1, hs1⟩ := hsurjZ (if k = -1 then ((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
      (seidelNormalFactorZNegUnit X.over I r hr hcodim g (-1)))⁻¹.val.val
      else ((seidelNormalFactorZPosUnit X.over I r hr hcodim g 0) *
        (seidelNormalFactorZPosUnit X.over I r hr hcodim g (-1)))⁻¹.val.val)
  obtain ⟨s2, hs2⟩ := hsurjXt (if k = -1 then (1 : LocalizedBorelLoopCohomology
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      else ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0) *
        (seidelNormalFactorXtUnit X.over I r hr hcodim g (-1)))⁻¹.val.val)
  refine ⟨fun j => match j with | 0 => e0 | 1 => e1 | 2 => e2,
    fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact he0
  · exact he1
  · exact he2
  · exact hs0
  · exact hs1
  · exact hs2

end HodgeAtoms
