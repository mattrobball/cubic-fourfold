module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Complex.Analytic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothSingular.SingularCohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold TensorProduct

namespace HodgeAtoms

@[blueprint "HodgeAtoms.singularCohomologyComplexification_naturality"]
theorem singularCohomologyComplexification_naturality
    {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (a : Y.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k) :
    singularCohomologyComplexification X k (1 ⊗ₜ[ℝ] TopCat.singularCohomologyMap f k a) =
      TopCat.singularCohomologyMap f k (singularCohomologyComplexification Y k (1 ⊗ₜ[ℝ] a)) := by
  have : Injective (ModuleCat.of ℝ ℝ) :=
    Module.injective_object_of_injective_module ℝ ℝ
      (inj := Module.injective_of_isSemisimpleRing ℝ ℝ)
  have : Injective (ModuleCat.of ℂ ℂ) :=
    Module.injective_object_of_injective_module ℂ ℂ
      (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  apply (X.singularKronecker_bijective (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  obtain ⟨u, rfl⟩ := (X.singularHomologyBaseChangeEquiv ℝ ℂ k).surjective w
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
    have hEval : ∀ (Z : TopCat.{0}) (b : Z.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k)
        (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℝ) k).obj (ModuleCat.of ℝ ℝ)).obj Z),
        (Z.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k
          (singularCohomologyComplexification Z k (1 ⊗ₜ[ℝ] b))).hom
          (Z.singularHomologyBaseChangeEquiv ℝ ℂ k (c ⊗ₜ[ℝ] z)) =
        c * ((Z.singularKronecker (R := ModuleCat.of ℝ ℝ) (M := ModuleCat.of ℝ ℝ) ℝ k b).hom z : ℂ) := by
      intro Z b z
      let κ := (Z.singularKroneckerEquiv
        (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k).trans ModuleCat.homLinearEquiv
      let e := Z.singularHomologyBaseChangeEquiv ℝ ℂ k
      rw [← Z.singularKroneckerEquiv_apply (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ k]
      change κ (singularCohomologyComplexification Z k (1 ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] z)) = _
      unfold singularCohomologyComplexification
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
        LinearMap.liftBaseChange_tmul]
      change κ (κ.symm _) (e (c ⊗ₜ[ℝ] z)) = _
      rw [κ.apply_symm_apply]
      change (LinearMap.liftBaseChange ℂ _) (e.symm (e (c ⊗ₜ[ℝ] z))) = _
      rw [e.symm_apply_apply, LinearMap.liftBaseChange_tmul, LinearEquiv.trans_apply,
        TopCat.singularKroneckerEquiv_apply]
      simp [ModuleCat.homLinearEquiv]
      left
      rfl
    rw [hEval X (TopCat.singularCohomologyMap f k a) v, TopCat.singularKronecker_naturality,
      TopCat.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    have hbc := TopCat.singularHomologyBaseChangeEquiv_baseChange (R := ℝ) (S := ℂ) f k (c ⊗ₜ[ℝ] v)
    rw [LinearMap.baseChange_tmul] at hbc
    rw [← hbc, hEval Y a]

/-- Pointwise pullback of Kähler fundamental forms induces pullback of their de Rham classes. -/
@[blueprint "kahler_form_pullback_de_rham_class"]
theorem kahlerFormPullbackDeRhamClass
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N n : ℕ)
    [SmoothOfRelativeDimension N Y.hom]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y)]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (TauCeti.ComplexProjectiveSpace n)]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [SecondCountableTopology (TauCeti.ComplexProjectiveSpace n)]
    (f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n)
    (hf : MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f)
    (g : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y))
    (hg : g.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexPoint Y)))
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
    (hG : G.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)))
    (hPullback : ∀ (x : ComplexPoint Y) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
      g.val x v = G.val (f x) (fun i => mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) f x (v i)))
    (ηY : (closedForms (Fin N → ℂ) (ComplexPoint Y)).1 2)
    (hηY : (ηY.1 : ∀ x : ComplexPoint Y, TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g).1)
    (ηG : (closedForms (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)).1 2)
    (hηG : (ηG.1 : ∀ x : TauCeti.ComplexProjectiveSpace n,
        TangentSpace 𝓘(ℝ, Fin n → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM G).1) :
    letI : LocallyCompactSpace (ComplexPoint Y) :=
      ChartedSpace.locallyCompactSpace (Fin N → ℂ) (ComplexPoint Y)
    (deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).1 2 ηY =
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
        (Opposite.op (TopCat.ofHom ⟨f, hf.continuous⟩))).hom
        ((deRhamClass (E := Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)).1 2 ηG) := by
  have : LocallyCompactSpace (ComplexPoint Y) :=
    ChartedSpace.locallyCompactSpace (Fin N → ℂ) (ComplexPoint Y)
  have hfC : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ f := hf.contMDiff
  have hfR : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f := hfC.restrictScalars' ℝ
  let gCl : TauCeti.closedForms 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y) 2 := ⟨g, hg.isClosed.mem_closedForms⟩
  let GCl : TauCeti.closedForms 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n) 2 :=
    ⟨G, hG.isClosed.mem_closedForms⟩
  have hηY_eq : ηY = TauCeti.closedForms.ofReal 𝓘(ℝ, Fin N → ℂ) gCl := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_ofReal]
    apply Subtype.ext
    exact hηY
  have hηG_eq : ηG = TauCeti.closedForms.ofReal 𝓘(ℝ, Fin n → ℂ) GCl := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_ofReal]
    apply Subtype.ext
    exact hηG
  have hg_pull : gCl = TauCeti.closedForms.mpullback f hfR 2 GCl := by
    apply Subtype.ext
    rw [TauCeti.closedForms.coe_mpullback]
    apply Subtype.ext
    funext x
    ext v
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    exact hPullback x v
  have hOfReal : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (α : TauCeti.closedForms 𝓘(ℝ, E) M 2),
      (deRhamClass (E := E) M).1 2 (TauCeti.closedForms.ofReal 𝓘(ℝ, E) α) =
        singularCohomologyComplexification (TopCat.of M) 2
          (1 ⊗ₜ[ℝ] TauCeti.deRhamHom 𝓘(ℝ, E) M 2 (TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) 2 α)) := by
    intro E _ _ _ _ M _ _ _ _ _ _ α
    rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClassMap_eq]
    change complexDeRhamComparison 𝓘(ℝ, E) M 2
      (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) 2 (TauCeti.closedForms.ofReal 𝓘(ℝ, E) α)) = _
    rw [← TauCeti.complexDeRhamCohomology.ofReal_mk]
    have hsymm : (TauCeti.complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) 2).symm
        (TauCeti.complexDeRhamCohomology.ofReal 𝓘(ℝ, E) 2
          (TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) 2 α)) =
        1 ⊗ₜ[ℝ] TauCeti.deRhamCohomology.mk 𝓘(ℝ, E) 2 α := by
      rw [LinearEquiv.symm_apply_eq, TauCeti.complexDeRhamCohomology.complexificationEquiv_tmul,
        one_smul]
    simp only [complexDeRhamComparison, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      hsymm, LinearMap.baseChange_tmul]
  rw [hηY_eq, hηG_eq, hOfReal, hOfReal, hg_pull, ← TauCeti.deRhamCohomology.map_mk,
    TauCeti.deRhamHom_map hfR 2]
  exact singularCohomologyComplexification_naturality (TopCat.ofHom ⟨f, hf.continuous⟩) 2 _

end HodgeAtoms
