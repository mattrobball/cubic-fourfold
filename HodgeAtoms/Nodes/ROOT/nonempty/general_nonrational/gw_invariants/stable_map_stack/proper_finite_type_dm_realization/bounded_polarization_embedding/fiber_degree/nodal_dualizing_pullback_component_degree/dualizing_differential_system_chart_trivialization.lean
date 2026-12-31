module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.lci_chart

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Modules.Sheaf

import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The equation `u * v` of a split node chart, as an element of the ambient ring. -/
noncomputable abbrev SplitNodeChart.equation {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} (A : SplitNodeChart ρ) : A.ambientRing :=
  algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0 * MvPolynomial.X 1)

/-- The restriction to the chart of the relative dualizing line is the trivial line bundle,
with its basis section read by the canonical trivialization. -/
noncomputable def SplitNodeChart.chartTrivialization {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    (A : SplitNodeChart ρ) :
    Nonempty (SheafOfModules.free
      (R := (Spec (CommRingCat.of A.chartRing)).ringCatSheaf.over ⊤) PUnit ≅
        ((Scheme.Modules.pullback A.toCurve).obj
          (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
            (Category.comp_id ρ)).1.obj).over ⊤) := by
  classical
  letI : Algebra K A.ambientRing := RingHom.toAlgebra
    (RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
      (algebraMap K (MvPolynomial (Fin 2) K)))
  letI : Algebra K A.chartRing := RingHom.toAlgebra
    (RingHom.comp A.restrict
      (RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
        (algebraMap K (MvPolynomial (Fin 2) K))))
  let P : Algebra.Extension.{u} K A.chartRing := Algebra.Extension.ofSurjective
    { A.restrict with commutes' := fun _ => rfl } A.restrict_surjective
  let x₀ : P.Ring := A.equation
  have hker : P.ker = Ideal.span {x₀} := by
    change RingHom.ker A.restrict = _
    exact A.ker_restrict
  have ht0 : x₀ ∈ P.ker := by
    rw [hker]
    exact Ideal.mem_span_singleton_self _
  -- The cotangent class of the equation generates the cotangent module.
  set v : P.Cotangent := Algebra.Extension.Cotangent.mk ⟨x₀, ht0⟩ with hv
  let ψ : A.chartRing →ₗ[A.chartRing] P.Cotangent :=
    LinearMap.toSpanSingleton A.chartRing P.Cotangent v
  have hspan : Ideal.span (Set.range fun _ : Unit => x₀) = P.ker := by
    rw [show (Set.range fun _ : Unit => x₀) = {x₀} from by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        rfl
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨PUnit.unit, rfl⟩]
    exact hker.symm
  have hsurj : Function.Surjective ψ := by
    have hspan' := Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker (P := P)
      (fun _ : Unit => x₀) hspan
    have hrange : Set.range
        (fun i : Unit ↦ Algebra.Extension.Cotangent.mk
          (P := P) ⟨x₀, hspan.le (Ideal.subset_span ⟨i, rfl⟩)⟩)
        = {v} := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        rfl
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨PUnit.unit, rfl⟩
    rw [hrange] at hspan'
    intro m
    have hm : m ∈ Submodule.span A.chartRing {v} := hspan' ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, hc⟩
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    ext c
    constructor
    · intro hc
      rw [LinearMap.mem_ker] at hc
      have h1 : (c • v).val = (0 : P.Cotangent).val :=
        congrArg Algebra.Extension.Cotangent.val hc
      simp only [hv, Algebra.Extension.Cotangent.val_smul, Algebra.Extension.Cotangent.val_mk,
        Algebra.Extension.Cotangent.val_zero] at h1
      rw [← (Ideal.toCotangent P.ker).map_smul, Ideal.toCotangent_eq_zero] at h1
      change P.σ c * x₀ ∈ P.ker ^ 2 at h1
      rw [hker, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
      obtain ⟨w, hw⟩ := h1
      have hw' : P.σ c * x₀ = w * x₀ ^ 2 := hw.symm
      have hzero : P.σ c = w * x₀ := by
        have h3 : x₀ * (P.σ c - w * x₀) = x₀ * 0 := by
          calc x₀ * (P.σ c - w * x₀)
              = x₀ * P.σ c - w * x₀ ^ 2 := by ring
            _ = 0 := by rw [← hw']; ring
            _ = x₀ * 0 := by ring
        have h4 := A.isSMulRegular_equation h3
        exact sub_eq_zero.mp h4
      have hte : algebraMap P.Ring A.chartRing x₀ = 0 :=
        RingHom.mem_ker.mp ht0
      have hres : algebraMap P.Ring A.chartRing (P.σ c) = 0 := by
        rw [hzero, map_mul, hte, mul_zero]
      have hc0 : c = 0 := by
        have e : algebraMap P.Ring A.chartRing (P.σ c) = c := P.algebraMap_σ c
        rw [hres] at e
        exact e.symm
      rw [Submodule.mem_bot]
      exact hc0
    · intro hc
      rw [Submodule.mem_bot] at hc
      subst hc
      simp [LinearMap.mem_ker]
  let η : P.Cotangent ≃ₗ[A.chartRing] A.chartRing :=
    (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm
  -- The cotangent module is finitely presented.
  haveI : Module.FinitePresentation A.chartRing (⋀[A.chartRing]^1 P.Cotangent) := by
    have e1 : (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing] A.chartRing :=
      (exteriorPower.oneEquiv A.chartRing P.Cotangent).trans η
    have hl : Function.Surjective e1.symm.toLinearMap := e1.symm.surjective
    have hker : LinearMap.ker e1.symm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr e1.symm.injective
    exact Module.finitePresentation_of_surjective e1.symm.toLinearMap hl (hker ▸ Submodule.fg_bot)
  -- A basis of the cotangent space from the coordinates of the plane.
  letI : Algebra A.ambientRing A.chartRing := Algebra.Extension.algebra₂ P
  letI : IsScalarTower K (MvPolynomial (Fin 2) K) A.ambientRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  let Φ : A.ambientRing ⊗[MvPolynomial (Fin 2) K] Ω[MvPolynomial (Fin 2) K⁄K] ≃ₗ[A.ambientRing]
      Ω[A.ambientRing⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin 2) K)
      A.ambientRing
  let bA : Module.Basis (Fin 2) A.ambientRing Ω[A.ambientRing⁄K] :=
    ((KaehlerDifferential.mvPolynomialBasis K (Fin 2)).baseChange A.ambientRing).map Φ
  let bC : Module.Basis (Fin 2) A.chartRing P.CotangentSpace := bA.baseChange A.chartRing
  -- The determinant of the cotangent space is rank one.
  have hsub : Subsingleton (Set.powersetCard (Fin 2) 2) := by
    constructor
    intro s t
    have hs : s.1 = Finset.univ :=
      Finset.eq_univ_of_card s.1 (by simpa [Fintype.card_fin] using s.2)
    have ht : t.1 = Finset.univ :=
      Finset.eq_univ_of_card t.1 (by simpa [Fintype.card_fin] using t.2)
    exact Subtype.ext (hs.trans ht.symm)
  haveI : Subsingleton (Set.powersetCard (Fin 2) 2) := hsub
  haveI : Nonempty (Set.powersetCard (Fin 2) 2) :=
    ⟨⟨Finset.univ, by simpa [Fintype.card_fin] using Finset.card_univ⟩⟩
  letI detUniq : Unique (Set.powersetCard (Fin 2) 2) :=
    uniqueOfSubsingleton ⟨Finset.univ, by simpa [Fintype.card_fin] using Finset.card_univ⟩
  let detBasis : Module.Basis (Set.powersetCard (Fin 2) 2) A.chartRing (⋀[A.chartRing]^2 P.CotangentSpace) :=
    bC.exteriorPower 2
  let detLin : (⋀[A.chartRing]^2 P.CotangentSpace) ≃ₗ[A.chartRing] A.chartRing :=
    detBasis.equivFun.trans (LinearEquiv.funUnique _ A.chartRing A.chartRing)
  -- The dual of the cotangent line is rank one.
  let dualSelf : Module.Dual A.chartRing A.chartRing ≃ₗ[A.chartRing] A.chartRing :=
    { toLinearMap :=
        { toFun := fun f => f 1
          map_add' := fun _ _ => rfl
          map_smul' := fun c f => by
            show (c • f) 1 = c * f 1
            rw [LinearMap.smul_apply, smul_eq_mul] }
      invFun := fun c =>
        { toFun := fun d => c * d
          map_add' := fun x y => by ring
          map_smul' := fun d x => by
            show c * (d * x) = d * (c * x)
            ring }
      left_inv := fun f => by
        refine LinearMap.ext fun d => ?_
        show f 1 * d = f d
        have h : f d = d * f 1 := by
          have h2 := map_smul f d (1 : A.chartRing)
          rwa [smul_eq_mul, mul_one, smul_eq_mul] at h2
        rw [mul_comm]
        exact h.symm
      right_inv := fun c => by
        show c * 1 = c
        rw [mul_one] }
  let dualLin : Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing]
      A.chartRing :=
    ((LinearEquiv.dualMap ((exteriorPower.oneEquiv A.chartRing P.Cotangent).trans η)).symm).trans
      dualSelf
  -- The determinant-of-differentials tensor power pairing.
  let μ : (⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
      Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing] A.chartRing :=
    (TensorProduct.congr detLin dualLin).trans (TensorProduct.lid A.chartRing A.chartRing)
  -- The local presentation data.
  let W : Scheme.{u} := A.lciChart.W
  let Pbase : Scheme.{u} := A.lciChart.P
  let p : Pbase ⟶ Spec (CommRingCat.of K) := A.lciChart.p
  let i : W ⟶ Pbase := A.lciChart.i
  haveI : IsClosedImmersion i := A.lciChart.regular.1
  letI : SmoothOfRelativeDimension 2 p := A.lciChart.smooth
  letI : Smooth p := SmoothOfRelativeDimension.smooth 2 p
  let Line : W.Modules :=
    localDeterminantLine p i 2 A.lciChart.smooth one_le_two A.lciChart.regular
      A.lciChart.conormalRank
  let M₀ : ModuleCat.{u} (CommRingCat.of A.chartRing) :=
    ModuleCat.of (CommRingCat.of A.chartRing) P.CotangentSpace
  let M₁ : ModuleCat.{u} (CommRingCat.of A.chartRing) :=
    ModuleCat.of (CommRingCat.of A.chartRing) P.Cotangent
  have ha : (𝟙 Pbase) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap K P.Ring)) ≫ 𝟙 (Spec (CommRingCat.of K)) := by
    rw [Category.id_comp, Category.comp_id]
    have e : (algebraMap K P.Ring : K →+* P.Ring) =
        RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
          (algebraMap K (MvPolynomial (Fin 2) K)) := rfl
    have yk : (p : Pbase ⟶ Spec (CommRingCat.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K))) := rfl
    rw [e, yk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  letI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap P.Ring A.chartRing))) := A.lciChart.regular.1
  have hOI₀ : IsOpenImmersion (𝟙 Pbase) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  have hOI₁ : IsOpenImmersion (𝟙 (Spec (CommRingCat.of K))) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  have hA : IsPullback (𝟙 W) (Spec.map (CommRingCat.ofHom A.restrict)) i (𝟙 Pbase) :=
    IsPullback.of_id_fst
  let factors := @HodgeAtoms.affineChartCotangentFactors K A.chartRing
    inferInstance inferInstance
    (RingHom.toAlgebra (RingHom.comp A.restrict
      (RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
        (algebraMap K (MvPolynomial (Fin 2) K)))))
    (Spec (CommRingCat.of K)) W Pbase i (A.lciChart.regular.1)
    p (𝟙 (Spec (CommRingCat.of K))) hOI₁
    P (𝟙 Pbase) hOI₀ (𝟙 W) ha hA
  let e₀ := Classical.choose (ExistsUnique.exists factors.1)
  let e₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec factors.2))
  haveI : Module.FinitePresentation (CommRingCat.of A.chartRing) (M₁.exteriorPower (2 - 1)) := by
    have e1 : (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing] A.chartRing :=
      (exteriorPower.oneEquiv A.chartRing P.Cotangent).trans η
    have hl : Function.Surjective e1.symm.toLinearMap := e1.symm.surjective
    have hker0 : LinearMap.ker e1.symm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr e1.symm.injective
    exact Module.finitePresentation_of_surjective e1.symm.toLinearMap hl (hker0 ▸ Submodule.fg_bot)
  have hrank : FlagModuli.HasConstantRank i.conormal.obj 1 :=
    hasConstantRank_of_free_cover i.conormal.obj 1 fun w => A.lciChart.conormalRank w
  have hcoh := affineOrientationComparisonChartCoherence p 2 1 i hrank
  have hqcΩ : ((Scheme.Modules.pullback i).obj
      ((PresheafOfModules.sheafification (𝟙 Pbase.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
            (Spec (CommRingCat.of K)).sheaf Pbase.sheaf).symm
              { hom := p.c }).hom))).IsQuasicoherent := hcoh.1
  have hqcE₁ : (i.conormal.obj).IsQuasicoherent := hcoh.2.1
  have hqD : ((SheafOfModules.exteriorPower W.sheaf 2).obj
      ((Scheme.Modules.pullback i).obj
        ((PresheafOfModules.sheafification (𝟙 Pbase.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
              (Spec (CommRingCat.of K)).sheaf Pbase.sheaf).symm
                { hom := p.c }).hom)))).IsQuasicoherent := hcoh.2.2.1
  have hqC : ((SheafOfModules.exteriorPower W.sheaf 1).obj
      i.conormal.obj).IsFinitePresentation := hcoh.2.2.2
  haveI := hqcΩ
  haveI := hqcE₁
  haveI := hqD
  haveI := hqC
  let htilde := affineLocalDeterminantTildeIso p i 2 A.lciChart.regular
    one_le_two A.lciChart.conormalRank (𝟙 W) M₀ M₁ e₀ e₁
  let tLine : Line ≅ tilde (ModuleCat.of (CommRingCat.of A.chartRing) A.chartRing) :=
    ((Scheme.Modules.pullbackId W).app Line).symm ≪≫ htilde ≪≫
      (tilde.functor (CommRingCat.of A.chartRing)).mapIso
        (LinearEquiv.toModuleIso μ)
  let ω := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
    (Category.comp_id ρ)).1.obj
  let phiA := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
    (Category.comp_id ρ)).2.1 A.lciChart
  let t : SheafOfModules.free (R := W.ringCatSheaf.over ⊤) PUnit ≅
      ((Scheme.Modules.pullback A.toCurve).obj ω).over ⊤ :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over ⊤) ≪≫
    (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤)) :
      SheafOfModules.unit (W.ringCatSheaf.over ⊤) ≅
        (tilde (ModuleCat.of (CommRingCat.of A.chartRing) A.chartRing)).over ⊤) ≪≫
    ((SheafOfModules.overFunctor W.ringCatSheaf ⊤).mapIso tLine).symm ≪≫
    (SheafOfModules.overFunctor W.ringCatSheaf ⊤).mapIso phiA.symm
  exact ⟨t⟩
end HodgeAtoms
