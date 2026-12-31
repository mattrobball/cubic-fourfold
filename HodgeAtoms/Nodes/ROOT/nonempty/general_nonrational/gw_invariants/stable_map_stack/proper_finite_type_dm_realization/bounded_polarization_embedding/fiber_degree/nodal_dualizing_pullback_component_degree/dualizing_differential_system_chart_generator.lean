module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.lci_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.chart_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_split_node_presentation
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_trivialization_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.determinant_base_change_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.tilde_transport_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback

import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.Data.Finset.Sort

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

section

variable {K : Type u} [Field K] {D : Scheme.{u}}
  {ρ : D ⟶ Spec (CommRingCat.of K)} [TauCeti.AlgebraicGeometry.PrestableFamily ρ]

/-- The extension presentation associated to a split node chart. -/
noncomputable abbrev SplitNodeChart.chartP (A : SplitNodeChart ρ) :
    Algebra.Extension.{u} K A.chartRing :=
  (A.affinePresentationChoice).extension

/-- The restriction to the chart of the relative dualizing line. -/
noncomputable abbrev SplitNodeChart.chartLine (A : SplitNodeChart ρ) :
    A.lciChart.W.Modules :=
  localDeterminantLine A.lciChart.p A.lciChart.i 2 A.lciChart.smooth one_le_two
    A.lciChart.regular A.lciChart.conormalRank

/-- The pulled-back relative dualizing line on the chart source. -/
noncomputable abbrev SplitNodeChart.chartM (A : SplitNodeChart ρ) :
    (Spec (CommRingCat.of A.chartRing)).Modules :=
  (Scheme.Modules.pullback A.toCurve).obj
    (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
      (Category.comp_id ρ)).1.obj

/-- The chart comparison isomorphism between the pullback of the descended line and the local
determinant line. -/
noncomputable abbrev SplitNodeChart.chartPhi (A : SplitNodeChart ρ) :
    chartM A ≅ chartLine A :=
  (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
    (Category.comp_id ρ)).2.1 A.lciChart

/-- The degree-zero cotangent module of the chart presentation. -/
noncomputable abbrev SplitNodeChart.chartM₀ (A : SplitNodeChart ρ) :
    ModuleCat.{u} (CommRingCat.of A.chartRing) :=
  ModuleCat.of (CommRingCat.of A.chartRing) (chartP A).CotangentSpace

/-- The degree-minus-one conormal module of the chart presentation. -/
noncomputable abbrev SplitNodeChart.chartM₁ (A : SplitNodeChart ρ) :
    ModuleCat.{u} (CommRingCat.of A.chartRing) :=
  ModuleCat.of (CommRingCat.of A.chartRing) (chartP A).Cotangent

/-- The affine determinant identification for the split node chart presentation, with the two
canonical term identifications from `affineChartCotangentFactors`. -/
noncomputable def SplitNodeChart.chartHtilde (A : SplitNodeChart ρ) :
    (Scheme.Modules.pullback (𝟙 A.lciChart.W)).obj (chartLine A) ≅
      tilde (ModuleCat.of (CommRingCat.of A.chartRing)
        ((⋀[A.chartRing]^2 (chartP A).CotangentSpace) ⊗[A.chartRing]
          Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent))) := by
  classical
  let U := SplitNodeChart.affinePresentationChoice A
  have hker : (chartP A).ker = Ideal.span {SplitNodeChart.equation A} := by
    change RingHom.ker A.restrict = _
    exact A.ker_restrict
  have hreg : IsSMulRegular (R := (chartP A).Ring) (chartP A).Ring
      (SplitNodeChart.equation A) :=
    A.isSMulRegular_equation
  let η : (chartP A).Cotangent ≃ₗ[A.chartRing] A.chartRing :=
    (cotangentEquivOfPrincipal (chartP A) (SplitNodeChart.equation A) hker hreg).1
  haveI : Module.FinitePresentation (CommRingCat.of A.chartRing)
      ((chartM₁ A).exteriorPower (2 - 1)) := by
    have e1 : (⋀[A.chartRing]^1 (chartP A).Cotangent) ≃ₗ[A.chartRing] A.chartRing :=
      (exteriorPower.oneEquiv A.chartRing (chartP A).Cotangent).trans η
    have hl : Function.Surjective e1.symm.toLinearMap := e1.symm.surjective
    have hker0 : LinearMap.ker e1.symm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr e1.symm.injective
    exact Module.finitePresentation_of_surjective e1.symm.toLinearMap hl
      (hker0 ▸ Submodule.fg_bot)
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
    ModuleCat.of (CommRingCat.of A.chartRing) (chartP A).CotangentSpace
  let M₁ : ModuleCat.{u} (CommRingCat.of A.chartRing) :=
    ModuleCat.of (CommRingCat.of A.chartRing) (chartP A).Cotangent
  have ha : (𝟙 Pbase) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap K (chartP A).Ring)) ≫
        𝟙 (Spec (CommRingCat.of K)) := by
    rw [Category.id_comp, Category.comp_id]
    have e : (algebraMap K (chartP A).Ring : K →+* (chartP A).Ring) =
        RingHom.comp (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
          (algebraMap K (MvPolynomial (Fin 2) K)) := rfl
    have yk : (p : Pbase ⟶ Spec (CommRingCat.of K)) =
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K))) := rfl
    rw [e, yk, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  letI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (chartP A).Ring A.chartRing))) :=
    A.lciChart.regular.1
  have hOI₀ : IsOpenImmersion (𝟙 Pbase) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  have hOI₁ : IsOpenImmersion (𝟙 (Spec (CommRingCat.of K))) := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  have hA : IsPullback (𝟙 W) (Spec.map (CommRingCat.ofHom A.restrict)) i (𝟙 Pbase) :=
    IsPullback.of_id_fst
  let factors := @HodgeAtoms.affineChartCotangentFactors K A.chartRing
    inferInstance inferInstance inferInstance
    (Spec (CommRingCat.of K)) A.lciChart.W A.lciChart.P A.lciChart.i (A.lciChart.regular.1)
    A.lciChart.p (𝟙 (Spec (CommRingCat.of K))) hOI₁ U.extension U.ambient hOI₀
    U.source U.overBase U.cartesian
  let e₀ := Classical.choose (ExistsUnique.exists factors.1)
  let e₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec factors.2))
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
  exact affineLocalDeterminantTildeIso p i 2 A.lciChart.regular one_le_two
    A.lciChart.conormalRank (𝟙 W) M₀ M₁ e₀ e₁

/-- The chart trivialization has a basis generator and its pulled affine determinant
identification sends that generator to the determinant pairing of the chart. -/
theorem SplitNodeChart.chartTrivialization_generator
    (A : SplitNodeChart ρ)
    (μ : (⋀[A.chartRing]^2 (chartP A).CotangentSpace) ⊗[A.chartRing]
        Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent) ≃ₗ[A.chartRing]
          A.chartRing) :
    ∃ t : SheafOfModules.free
        (R := (Spec (CommRingCat.of A.chartRing)).ringCatSheaf.over ⊤) PUnit ≅
        (chartM A).over ⊤,
      (∀ (V : (Spec (CommRingCat.of A.chartRing)).Opens)
        (y : Γ(chartM A, V)),
        ∃! c : Γ(Spec (CommRingCat.of A.chartRing), V),
          y = c • (chartM A).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
                (Scheme.Modules.trivializationGenerator (chartM A) t)) ∧
      Scheme.Modules.Hom.app (chartHtilde A).hom ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId A.lciChart.W).app (chartLine A)).inv ⊤
          ((chartPhi A).hom.app ⊤
            (Scheme.Modules.trivializationGenerator (chartM A) t))) =
        tilde.toOpen (R := CommRingCat.of A.chartRing)
          (ModuleCat.of (CommRingCat.of A.chartRing)
            ((⋀[A.chartRing]^2 (chartP A).CotangentSpace) ⊗[A.chartRing]
              Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent))) ⊤ (μ.symm 1) := by
  classical
  let W : Scheme.{u} := A.lciChart.W
  let P : Algebra.Extension.{u} K A.chartRing := chartP A
  let M : (Spec (CommRingCat.of A.chartRing)).Modules := chartM A
  let Line : W.Modules := chartLine A
  let htilde := chartHtilde A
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
  let n := phiA.hom.app ⊤ (Scheme.Modules.trivializationGenerator M t)
  let oneRing : Γ((tilde.functor (CommRingCat.of A.chartRing)).obj
      (ModuleCat.of (CommRingCat.of A.chartRing) A.chartRing), ⊤) :=
    tilde.toOpen (R := CommRingCat.of A.chartRing)
      (ModuleCat.of (CommRingCat.of A.chartRing) A.chartRing) ⊤ (1 : A.chartRing)
  have hgen_t : Scheme.Modules.trivializationGenerator M t =
      phiA.inv.app ⊤ (tLine.inv.app ⊤ oneRing) := by
    have hgen_rfl : Scheme.Modules.trivializationGenerator M t =
        (Scheme.Modules.trivializationCoordinateIso M t).inv.val.app
          (Opposite.op (Over.mk (𝟙 ⊤))) (1 : Γ(W, ⊤)) :=
      trivializationGenerator_eq_coordinateIso_inv_app M t
    let e : SheafOfModules.unit (W.ringCatSheaf.over ⊤) ≅ M.over ⊤ :=
      (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤))) ≪≫
        ((SheafOfModules.overFunctor W.ringCatSheaf ⊤).mapIso tLine).symm ≪≫
        (SheafOfModules.overFunctor W.ringCatSheaf ⊤).mapIso phiA.symm
    have ht : t = TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over ⊤) ≪≫ e := rfl
    have hcoord : Scheme.Modules.trivializationCoordinateIso M t = e.symm := by
      rw [ht]
      exact Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans M e
    have h1 : (1 : Γ(W, ⊤)) = oneRing := by
      exact (AlgebraicGeometry.StructureSheaf.const_self 1 ⊤ (by simp)).symm
    have hmap : ∀ {X Y : W.Modules} (f : X ⟶ Y),
        (((SheafOfModules.overFunctor W.ringCatSheaf ⊤).map f).val.app
          (Opposite.op (Over.mk (𝟙 ⊤)))) = f.val.app (Opposite.op ⊤) := by
      intro X Y f
      exact overFunctor_map_val_app_mk_one ⊤ f
    have heval : (e.hom.val.app (Opposite.op (Over.mk (𝟙 ⊤)))) (1 : Γ(W, ⊤)) =
        phiA.inv.app ⊤ (tLine.inv.app ⊤ oneRing) := by
      rw [h1]
      let F := SheafOfModules.overFunctor W.ringCatSheaf ⊤
      let A := (F.mapIso tLine).symm
      let B := F.mapIso phiA.symm
      have hA : A.hom = F.map tLine.inv :=
        (Iso.symm_hom (F.mapIso tLine)).trans (Functor.mapIso_inv F tLine)
      have hB : B.hom = F.map phiA.inv :=
        (Functor.mapIso_hom F phiA.symm).trans (congrArg F.map (Iso.symm_hom phiA))
      have hcomp : e.hom = F.map tLine.inv ≫ F.map phiA.inv := by
        have he : e = Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤)) ≪≫ A ≪≫ B := rfl
        have h1 : e.hom =
            (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤)) ≪≫ A ≪≫ B).hom :=
          congrArg Iso.hom he
        have h2 : (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤)) ≪≫ A ≪≫ B).hom =
            (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤))).hom ≫ (A ≪≫ B).hom :=
          Iso.trans_hom _ _
        have h3 : (Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over ⊤))).hom ≫
              (A ≪≫ B).hom = (A ≪≫ B).hom :=
          (congrArg (fun g => g ≫ (A ≪≫ B).hom) (Iso.refl_hom _)).trans (Category.id_comp _)
        have h4 : (A ≪≫ B).hom = A.hom ≫ B.hom := Iso.trans_hom A B
        exact h1.trans (h2.trans (h3.trans (h4.trans (by rw [hA, hB]))))
      rw [hcomp]
      change ((F.map phiA.inv).val.app (Opposite.op (Over.mk (𝟙 ⊤))))
        (((F.map tLine.inv).val.app (Opposite.op (Over.mk (𝟙 ⊤)))) oneRing) = _
      rw [hmap tLine.inv, hmap phiA.inv]
      rfl
    rw [hgen_rfl, hcoord]
    have hsymminv : e.symm.inv = e.hom := Iso.symm_inv e
    rw [hsymminv]
    exact heval
  have hn_eq : n = tLine.inv.app ⊤ oneRing := by
    change phiA.hom.app ⊤ (Scheme.Modules.trivializationGenerator M t) = _
    rw [hgen_t]
    exact modules_iso_hom_app_inv_app phiA ⊤ (tLine.inv.app ⊤ oneRing)
  have hhtilde_n : htilde.hom.app ⊤
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId W).app Line).inv ⊤ n) =
      tilde.toOpen (R := CommRingCat.of A.chartRing)
        (ModuleCat.of (CommRingCat.of A.chartRing)
          ((⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
            Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent))) ⊤ (μ.symm 1) := by
    rw [hn_eq]
    let Mmod : ModuleCat.{u} (CommRingCat.of A.chartRing) :=
      ModuleCat.of (CommRingCat.of A.chartRing)
        ((⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
          Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent))
    let Nmod : ModuleCat.{u} (CommRingCat.of A.chartRing) :=
      ModuleCat.of (CommRingCat.of A.chartRing) A.chartRing
    let eMod : Mmod ≅ Nmod := LinearEquiv.toModuleIso μ
    let μIso : (tilde.functor (CommRingCat.of A.chartRing)).obj Mmod ≅
        (tilde.functor (CommRingCat.of A.chartRing)).obj Nmod :=
      (tilde.functor (CommRingCat.of A.chartRing)).mapIso eMod
    have hCinv : μIso.inv.app ⊤ oneRing =
        tilde.toOpen (R := CommRingCat.of A.chartRing)
          Mmod ⊤ (μ.symm 1) := by
      have h := tilde_functor_mapIso_inv_app_toOpen
        (R := CommRingCat.of A.chartRing) (M := Mmod) (N := Nmod)
        (e := eMod) (x := (1 : A.chartRing))
      have hinv : eMod.inv (1 : A.chartRing) = μ.symm 1 := rfl
      rw [hinv] at h
      simpa [μIso, oneRing, Mmod, Nmod] using h
    have htlinv : tLine.inv.app ⊤ oneRing =
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId W).app Line).hom ⊤)
          (htilde.inv.app ⊤ (μIso.inv.app ⊤ oneRing)) := by
      have hinner : (htilde ≪≫ μIso).inv = μIso.inv ≫ htilde.inv :=
        Iso.trans_inv htilde μIso
      have hcomp : tLine.inv = μIso.inv ≫ htilde.inv ≫
          ((Scheme.Modules.pullbackId W).app Line).hom := by
        have h1 : tLine.inv =
            ((htilde ≪≫ μIso).inv) ≫
              ((Scheme.Modules.pullbackId W).app Line).hom := by
          have ht : tLine = ((Scheme.Modules.pullbackId W).app Line).symm ≪≫
              (htilde ≪≫ μIso) := rfl
          rw [ht]
          exact (Iso.trans_inv ((Scheme.Modules.pullbackId W).app Line).symm
              (htilde ≪≫ μIso)).trans
            (congrArg (fun f => (htilde ≪≫ μIso).inv ≫ f)
              (Iso.symm_inv ((Scheme.Modules.pullbackId W).app Line)))
        rw [h1, hinner]
        exact Category.assoc _ _ _
      rw [hcomp]
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      rfl
    rw [htlinv, hCinv]
    have hx : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId W).app Line).inv ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId W).app Line).hom ⊤
          (htilde.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of A.chartRing)
            (ModuleCat.of (CommRingCat.of A.chartRing)
              ((⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
                Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent))) ⊤ (μ.symm 1)))) =
        htilde.inv.app ⊤ (tilde.toOpen (R := CommRingCat.of A.chartRing)
          (ModuleCat.of (CommRingCat.of A.chartRing)
            ((⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
              Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent))) ⊤ (μ.symm 1)) :=
      modules_iso_inv_app_hom_app ((Scheme.Modules.pullbackId W).app Line) ⊤ _
    rw [hx]
    exact modules_iso_hom_app_inv_app htilde ⊤ _
  refine ⟨t, ?_, ?_⟩
  · intro V y
    exact Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator M t
      (homOfLE (le_top : V ≤ ⊤)) y
  · simpa only [htilde, Line, phiA, M, P] using hhtilde_n

/-- Evaluation of the pulled affine determinant comparison on the chart trivialization generator
over an étale chart algebra. -/
theorem SplitNodeChart.chart_affine_comparison
    (A : SplitNodeChart ρ)
    (b : Module.Basis (Fin 2) A.chartRing (chartP A).CotangentSpace)
    (v : (chartP A).Cotangent)
    (η : (chartP A).Cotangent ≃ₗ[A.chartRing] A.chartRing)
    (dualLin : Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent) ≃ₗ[A.chartRing]
      A.chartRing)
    (μ : (⋀[A.chartRing]^2 (chartP A).CotangentSpace) ⊗[A.chartRing]
        Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent) ≃ₗ[A.chartRing]
          A.chartRing)
    (hdual_v : dualLin.symm 1 (exteriorPower.ιMulti A.chartRing 1 ![v]) = 1)
    (hμ : μ.symm 1 = exteriorPower.ιMulti A.chartRing 2 (fun i => b i) ⊗ₜ[A.chartRing]
      dualLin.symm 1)
    (t : SheafOfModules.free
        (R := (Spec (CommRingCat.of A.chartRing)).ringCatSheaf.over ⊤) PUnit ≅
        (chartM A).over ⊤)
    (hhtilde_n : Scheme.Modules.Hom.app (chartHtilde A).hom ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId A.lciChart.W).app (chartLine A)).inv ⊤
          ((chartPhi A).hom.app ⊤
            (Scheme.Modules.trivializationGenerator (chartM A) t))) =
        tilde.toOpen (R := CommRingCat.of A.chartRing)
          (ModuleCat.of (CommRingCat.of A.chartRing)
            ((⋀[A.chartRing]^2 (chartP A).CotangentSpace) ⊗[A.chartRing]
              Module.Dual A.chartRing (⋀[A.chartRing]^1 (chartP A).Cotangent))) ⊤ (μ.symm 1)) :
    ∀ {L : Type u} [CommRing L] [Algebra K L]
      [Algebra A.chartRing L] [IsScalarTower K A.chartRing L] [Algebra.Etale A.chartRing L],
      let U := SplitNodeChart.affinePresentationChoice A
      let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
      let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
      let CP := HomologicalComplex.double dP hRel
      let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
      let δ := Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L))
      let F := tilde.functor (CommRingCat.of L)
      letI : IsClosedImmersion A.lciChart.i := A.lciChart.regular.1
      letI : SmoothOfRelativeDimension A.lciChart.d A.lciChart.p := A.lciChart.smooth
      letI : Smooth A.lciChart.p :=
        SmoothOfRelativeDimension.smooth A.lciChart.d A.lciChart.p
      letI : IsOpenImmersion U.source := U.sourceOpen
      letI : IsOpenImmersion U.ambient := U.ambientOpen
      letI : IsOpenImmersion base := by
        show PresheafedSpace.IsOpenImmersion _
        infer_instance
      letI : Flat δ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      ∀ [((Scheme.Modules.pullback A.lciChart.i).obj
          ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                  { hom := A.lciChart.p.c }).hom))).IsQuasicoherent]
        [((A.lciChart.i.conormal.obj)).IsQuasicoherent]
        [((SheafOfModules.exteriorPower A.lciChart.W.sheaf A.lciChart.d).obj
          ((Scheme.Modules.pullback A.lciChart.i).obj
            ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
              (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
                (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                  (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                    { hom := A.lciChart.p.c }).hom)))).IsQuasicoherent]
        [((SheafOfModules.exteriorPower A.lciChart.W.sheaf (A.lciChart.d - 1)).obj
          A.lciChart.i.conormal.obj).IsFinitePresentation]
        [Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1))],
        let srcTerms := affineChartCotangentFactors A.lciChart.p base U.extension
          U.ambient U.source U.overBase U.cartesian
        let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
        let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
        let pullbackTerm {M' : A.lciChart.W.Modules} {N' : ModuleCat.{u} A.chartRing}
            (e : (Scheme.Modules.pullback U.source).obj M' ≅ tilde N') :
            (Scheme.Modules.pullback (δ ≫ U.source)).obj M' ≅
              F.obj (ModuleCat.of L (L ⊗[A.chartRing] N')) :=
          ((Scheme.Modules.pullbackComp δ U.source).symm.app M') ≪≫
            (Scheme.Modules.pullback δ).mapIso e ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A.chartRing L))).app N' ≪≫
            F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) N')
        let α := affineLocalDeterminantTildeIso A.lciChart.p A.lciChart.i A.lciChart.d
          A.lciChart.regular A.lciChart.positive A.lciChart.conormalRank
          (δ ≫ U.source) (CP.X 0) (CP.X (-1))
          (pullbackTerm eP₀ ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
          (pullbackTerm eP₁ ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
        ∃ (ψ : Module.Dual L (⋀[L]^1 (CP.X (-1)))),
          ψ (exteriorPower.ιMulti L 1 ![
            (HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[A.chartRing] v)]) = 1 ∧
          α.hom.app ⊤ ((δ ≫ U.source).pullbackSectionsLE
            (localDeterminantLine A.lciChart.p A.lciChart.i A.lciChart.d A.lciChart.smooth
              A.lciChart.positive A.lciChart.regular A.lciChart.conormalRank)
            ⊤ ⊤ le_top
            ((schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
              (Category.comp_id ρ)).2.1 A.lciChart |>.hom.app ⊤
              (Scheme.Modules.trivializationGenerator (chartM A) t))) =
            tilde.toOpen (R := CommRingCat.of L)
              (ModuleCat.of L ((⋀[L]^A.lciChart.d (CP.X 0)) ⊗[L]
                Module.Dual L (⋀[L]^(A.lciChart.d - 1) (CP.X (-1))))) ⊤
              ((exteriorPower.ιMulti L A.lciChart.d (fun i =>
                  (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
                    ((1 : L) ⊗ₜ[A.chartRing] b i))) ⊗ₜ[L] ψ) := by
  classical
  intro L _ _ _ _ _
  intro U hRel dP CP base δ F
  intro instQ0 instQ1 instQD instQC instFP
  haveI := instQ0
  haveI := instQ1
  haveI := instQD
  haveI := instQC
  haveI := instFP
  haveI : IsClosedImmersion A.lciChart.i := A.lciChart.regular.1
  haveI : SmoothOfRelativeDimension A.lciChart.d A.lciChart.p := A.lciChart.smooth
  haveI : Smooth A.lciChart.p :=
    SmoothOfRelativeDimension.smooth A.lciChart.d A.lciChart.p
  haveI : IsOpenImmersion U.source := U.sourceOpen
  haveI : IsOpenImmersion U.ambient := U.ambientOpen
  haveI : IsOpenImmersion base := by
    show PresheafedSpace.IsOpenImmersion _
    infer_instance
  haveI : Flat δ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let P : Algebra.Extension.{u} K A.chartRing := chartP A
  let W : Scheme.{u} := A.lciChart.W
  let M₀ : ModuleCat.{u} (CommRingCat.of A.chartRing) := chartM₀ A
  let M₁ : ModuleCat.{u} (CommRingCat.of A.chartRing) := chartM₁ A
  let htilde := chartHtilde A
  intro srcTerms eP₀ eP₁ pullbackTerm α
  let LineL := localDeterminantLine A.lciChart.p A.lciChart.i A.lciChart.d
    A.lciChart.smooth A.lciChart.positive A.lciChart.regular A.lciChart.conormalRank
  let ω := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
    (Category.comp_id ρ)).1.obj
  let phiA := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
    (Category.comp_id ρ)).2.1 A.lciChart
  let M := (Scheme.Modules.pullback A.toCurve).obj ω
  let n := phiA.hom.app ⊤ (Scheme.Modules.trivializationGenerator M t)
  change ∃ (ψ : Module.Dual L (⋀[L]^1 (CP.X (-1)))),
    ψ (exteriorPower.ιMulti L 1 ![
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[A.chartRing] v)]) = 1 ∧
    α.hom.app ⊤ ((δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n) =
      tilde.toOpen (R := CommRingCat.of L)
        (ModuleCat.of L ((⋀[L]^A.lciChart.d (CP.X 0)) ⊗[L]
          Module.Dual L (⋀[L]^(A.lciChart.d - 1) (CP.X (-1))))) ⊤
        ((exteriorPower.ιMulti L A.lciChart.d (fun i =>
            (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
              ((1 : L) ⊗ₜ[A.chartRing] b i))) ⊗ₜ[L] ψ)
  let hη1 : (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing] A.chartRing :=
    (exteriorPower.oneEquiv A.chartRing P.Cotangent).trans η
  haveI : Module.Finite A.chartRing (⋀[A.chartRing]^1 P.Cotangent) :=
    Module.Finite.equiv hη1.symm
  haveI : Module.Projective A.chartRing (⋀[A.chartRing]^1 P.Cotangent) :=
    Module.Projective.of_equiv hη1.symm
  haveI hFPM1 : Module.FinitePresentation A.chartRing (M₁.exteriorPower (2 - 1)) := by
    have e1 : (⋀[A.chartRing]^1 P.Cotangent) ≃ₗ[A.chartRing] A.chartRing := hη1
    have hl : Function.Surjective e1.symm.toLinearMap := e1.symm.surjective
    have hker0 : LinearMap.ker e1.symm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr e1.symm.injective
    exact Module.finitePresentation_of_surjective e1.symm.toLinearMap hl
      (hker0 ▸ Submodule.fg_bot)
  let Mdet : ModuleCat.{u} A.chartRing :=
    ModuleCat.of A.chartRing
      ((⋀[A.chartRing]^2 P.CotangentSpace) ⊗[A.chartRing]
        Module.Dual A.chartRing (⋀[A.chartRing]^1 P.Cotangent))
  let B0 : ModuleCat.{u} L := ModuleCat.of L (L ⊗[A.chartRing] M₀)
  let B1 : ModuleCat.{u} L := ModuleCat.of L (L ⊗[A.chartRing] M₁)
  let w₀ : B0 ≅ CP.X 0 :=
    (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
  let w₁ : B1 ≅ CP.X (-1) :=
    (HomologicalComplex.doubleXIso₀ dP hRel).symm
  obtain ⟨ψ, hψval, hψmap⟩ := determinant_base_change_value
    (A := A.chartRing) (B := L) (d := 2) (k := 1)
    (M₀ := M₀) (M₁ := M₁) (N₀ := CP.X 0) (N₁ := CP.X (-1))
    w₀ w₁ (fun i => b i) ![v] (dualLin.symm 1)
  have hψval_goal : ψ (exteriorPower.ιMulti L 1 ![
      (HomologicalComplex.doubleXIso₀ dP hRel).inv
        ((1 : L) ⊗ₜ[A.chartRing] v)]) = 1 := by
    have hfun : (fun j : Fin 1 =>
        w₁.hom ((1 : L) ⊗ₜ[A.chartRing] (![v] : Fin 1 → P.Cotangent) j)) =
        ![(HomologicalComplex.doubleXIso₀ dP hRel).inv
          ((1 : L) ⊗ₜ[A.chartRing] v)] := by
      funext j
      fin_cases j
      simp [w₁]
    rw [hfun, hdual_v, map_one] at hψval
    exact hψval
  let Npre : ModuleCat.{u} L :=
    ModuleCat.of L ((⋀[L]^2 B0) ⊗[L] Module.Dual L (⋀[L]^1 B1))
  let Nfin : ModuleCat.{u} L :=
    ModuleCat.of L
      ((⋀[L]^2 (CP.X 0)) ⊗[L] Module.Dual L (⋀[L]^1 (CP.X (-1))))
  let EbaseLin :
      (L ⊗[A.chartRing] ((⋀[A.chartRing]^2 M₀) ⊗[A.chartRing]
        Module.Dual A.chartRing (⋀[A.chartRing]^1 M₁))) ≃ₗ[L]
      ((⋀[L]^2 B0) ⊗[L] Module.Dual L (⋀[L]^1 B1)) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange A.chartRing L
        (⋀[A.chartRing]^2 M₀)
        (Module.Dual A.chartRing (⋀[A.chartRing]^1 M₁)) ≪≫ₗ
      TensorProduct.congr
        (exteriorPower.baseChangeEquiv A.chartRing M₀ L 2)
        (Stacks.TwoTermComplex.homBaseChangeEquiv L (⋀[A.chartRing]^1 M₁) A.chartRing ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl L (L ⊗[A.chartRing] (⋀[A.chartRing]^1 M₁)))
            ((lidEquivBC (A := A.chartRing) (B := L)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A.chartRing M₁ L 1)
            (LinearEquiv.refl L L)))
  let Ebase : ModuleCat.of L (L ⊗[A.chartRing] Mdet) ≅ Npre :=
    EbaseLin.toModuleIso
  let detCongrLin :
      ((⋀[L]^2 B0) ⊗[L] Module.Dual L (⋀[L]^1 B1)) ≃ₗ[L]
      ((⋀[L]^2 (CP.X 0)) ⊗[L] Module.Dual L (⋀[L]^1 (CP.X (-1)))) :=
    TensorProduct.congr (w₀.toLinearEquiv.exteriorPower 2)
      ((w₁.toLinearEquiv.exteriorPower (2 - 1)).symm.dualMap)
  let detCongr :
      ModuleCat.of L ((⋀[L]^2 B0) ⊗[L] Module.Dual L (⋀[L]^1 B1)) ≅
      ModuleCat.of L
        ((⋀[L]^2 (CP.X 0)) ⊗[L] Module.Dual L (⋀[L]^1 (CP.X (-1)))) :=
    detCongrLin.toModuleIso
  haveI : Flat U.source := by
    rw [show U.source = 𝟙 W from rfl]
    infer_instance
  haveI : Flat (δ ≫ U.source) := by
    have hU : U.source = 𝟙 W := rfl
    rw [hU, Category.comp_id]
    exact (inferInstance : Flat δ)
  haveI hFPB1 : Module.FinitePresentation L (B1.exteriorPower (2 - 1)) := by
    haveI hsrc : Module.FinitePresentation L
        ((ModuleCat.exteriorPower.functor L (2 - 1)).obj (CP.X (-1))) := by
      rw [ModuleCat.exteriorPower.functor_obj]
      change Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1))
      exact instFP
    exact Module.FinitePresentation.of_equiv
      ((ModuleCat.exteriorPower.functor L (2 - 1)).mapIso w₁.symm).toLinearEquiv
  haveI hfinM0 : Module.Finite A.chartRing M₀ :=
    Module.Finite.of_basis b
  haveI hfreeM0 : Module.Free A.chartRing M₀ :=
    Module.Free.of_basis b
  haveI hprojM0 : Module.Projective A.chartRing M₀ := inferInstance
  haveI hfinM1 : Module.Finite A.chartRing M₁ :=
    Module.Finite.equiv η.symm
  haveI hprojM1 : Module.Projective A.chartRing M₁ :=
    Module.Projective.of_equiv η.symm
  let β : (Scheme.Modules.pullback (δ ≫ U.source)).obj LineL ≅
      (tilde.functor (CommRingCat.of L)).obj Npre :=
    affineLocalDeterminantTildeIso A.lciChart.p A.lciChart.i 2
      A.lciChart.regular A.lciChart.positive A.lciChart.conormalRank
      (δ ≫ U.source) B0 B1 (pullbackTerm eP₀) (pullbackTerm eP₁)
  have hα_congr := affineLocalDeterminantTildeIso_congr
    A.lciChart.p A.lciChart.i 2 A.lciChart.regular A.lciChart.positive
    A.lciChart.conormalRank
    (A := CommRingCat.of L) (f := δ ≫ U.source)
    B0 B1 (CP.X 0) (CP.X (-1))
    (pullbackTerm eP₀) (pullbackTerm eP₁) w₀ w₁
  have hα_eq : α = β ≪≫ (tilde.functor (CommRingCat.of L)).mapIso detCongr := by
    exact hα_congr
  haveI hFlatδ : Flat (Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L))) :=
    (inferInstance : Flat δ)
  have hβ_eq : β =
      ((Scheme.Modules.pullbackComp δ U.source).app LineL).symm ≪≫
        (Scheme.Modules.pullback δ).mapIso htilde ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A.chartRing L))).app Mdet ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L) Mdet ≪≫ Ebase) := by
    exact affineLocalDeterminantTilde_pullback
      (p := A.lciChart.p) (i := A.lciChart.i) (d := 2)
      A.lciChart.regular A.lciChart.positive A.lciChart.conormalRank
      (A := A.chartRing) (B := L) (f := U.source)
      M₀ M₁ eP₀ eP₁
  let m : Γ((Scheme.Modules.pullback U.source).obj LineL, ⊤) :=
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId W).app LineL).inv ⊤ n
  have harg :
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp δ U.source).hom.app LineL) ⊤
        (Scheme.Hom.pullbackSectionsLE δ ((Scheme.Modules.pullback U.source).obj LineL)
          ⊤ ⊤ le_top m) =
      (δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n := by
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality δ LineL ⊤ ⊤ (le_top :
      (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ δ ⁻¹ᵁ (⊤ : W.Opens))
      ((Scheme.Modules.pullbackId W).inv.app LineL) n
    have hcomp := HodgeAtoms.identity_pullbackSectionsLE_comp
      δ LineL ⊤ ⊤ le_top n
    have hz : Scheme.Hom.pullbackSectionsLE δ ((Scheme.Modules.pullback U.source).obj LineL)
        ⊤ ⊤ le_top m =
        ((Scheme.Modules.pullbackComp δ U.source).inv.app LineL).app ⊤
          ((δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n) :=
      hnat.symm.trans hcomp
    rw [hz]
    exact modules_iso_hom_app_inv_app
      ((Scheme.Modules.pullbackComp δ U.source).app LineL) ⊤ _
  have hcongr_id : ((Scheme.Modules.pullbackCongr
      (rfl : δ ≫ U.source = δ ≫ U.source)).app LineL) = Iso.refl _ := rfl
  have hcongr_hom : ((Scheme.Modules.pullbackCongr
      (rfl : δ ≫ U.source = δ ≫ U.source)).hom.app LineL) =
      𝟙 ((Scheme.Modules.pullback (δ ≫ U.source)).obj LineL) := by
    rw [← Iso.app_hom, hcongr_id]
    rfl
  have hbβ : β =
      ((Scheme.Modules.pullbackCongr
        (rfl : δ ≫ U.source = δ ≫ U.source)).app LineL).symm ≪≫
        ((Scheme.Modules.pullbackComp δ U.source).app LineL).symm ≪≫
        (Scheme.Modules.pullback δ).mapIso htilde ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A.chartRing L))).app Mdet ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L) Mdet ≪≫ Ebase) := by
    simpa only [hcongr_id, Iso.refl_symm, Iso.refl_trans, Iso.refl_hom,
      Category.id_comp] using hβ_eq
  have hm : htilde.hom.app ⊤ m =
      tilde.toOpen (R := CommRingCat.of A.chartRing) Mdet ⊤ (μ.symm 1) := by
    simpa only [m, n, LineL, Mdet, M, phiA, W, P, htilde] using hhtilde_n
  have htrans := tilde_transport_section
    (W := W) (A := A.chartRing) (B := L)
    (f := U.source) (g := δ ≫ U.source)
    (h := rfl) (L := LineL) (M := Mdet) (N := Npre)
    (a := htilde) (E := Ebase) (b := β) hbβ m (μ.symm 1) hm
  have hβ_s : β.hom.app ⊤
      ((δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n) =
      tilde.toOpen (R := CommRingCat.of L) Npre ⊤
        (Ebase.hom ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing)))) := by
    have h := htrans
    rw [hcongr_hom] at h
    simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
    dsimp only [δ] at h harg ⊢
    rw [harg] at h
    exact h
  have hα_s : α.hom.app ⊤
      ((δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n) =
      tilde.toOpen (R := CommRingCat.of L) Nfin ⊤
        (detCongr.hom (Ebase.hom
          ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing))))) := by
    rw [hα_eq]
    change ((tilde.functor (CommRingCat.of L)).mapIso detCongr).hom.app ⊤
      (β.hom.app ⊤ ((δ ≫ U.source).pullbackSectionsLE LineL ⊤ ⊤ le_top n)) =
      tilde.toOpen (R := CommRingCat.of L) Nfin ⊤
        (detCongr.hom (Ebase.hom
          ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing)))))
    rw [hβ_s]
    exact tilde_functor_mapIso_hom_app_toOpen (R := CommRingCat.of L) detCongr
      (Ebase.hom ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing))))
  have hfin_arg :
      detCongr.hom (Ebase.hom
          ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing)))) =
      (exteriorPower.ιMulti L 2 (fun i =>
          (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
            ((1 : L) ⊗ₜ[A.chartRing] b i))) ⊗ₜ[L] ψ := by
    have hE : Ebase.hom ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing))) =
        EbaseLin ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing))) := rfl
    have hdet : detCongr.hom (EbaseLin ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing)))) =
        detCongrLin (EbaseLin ((1 : L) ⊗ₜ[A.chartRing] (μ.symm (1 : A.chartRing)))) := rfl
    rw [hE, hdet, hμ]
    have hsub : (2 - 1 : ℕ) = 1 := rfl
    simpa only [hsub, detCongrLin, EbaseLin, w₀, w₁, Iso.symm_hom,
      LinearEquiv.toModuleIso_hom, ModuleCat.ofHom] using hψmap
  refine ⟨ψ, hψval_goal, ?_⟩
  rw [hα_s]
  exact congrArg (tilde.toOpen (R := CommRingCat.of L) Nfin ⊤) hfin_arg

/-- The conormal class of the chart equation. -/
noncomputable def SplitNodeChart.chartV (A : SplitNodeChart ρ) : (chartP A).Cotangent :=
  Algebra.Extension.Cotangent.mk ⟨SplitNodeChart.equation A, by
    rw [show (chartP A).ker = Ideal.span {SplitNodeChart.equation A} from by
      change RingHom.ker A.restrict = _
      exact A.ker_restrict]
    exact Ideal.mem_span_singleton_self _⟩

/-- The conormal module of the chart extension is free of rank one, with the class of the chart
equation as a generator. -/
theorem SplitNodeChart.chartCotangentEquiv_exists (A : SplitNodeChart ρ) :
    ∃ η : (chartP A).Cotangent ≃ₗ[A.chartRing] A.chartRing, η (chartV A) = 1 := by
  have hker : (chartP A).ker = Ideal.span {SplitNodeChart.equation A} := by
    change RingHom.ker A.restrict = _
    exact A.ker_restrict
  have hreg : IsSMulRegular (R := (chartP A).Ring) (chartP A).Ring
      (SplitNodeChart.equation A) := A.isSMulRegular_equation
  refine ⟨(cotangentEquivOfPrincipal (chartP A) (SplitNodeChart.equation A) hker hreg).1, ?_⟩
  simpa only [chartV] using
    (cotangentEquivOfPrincipal (chartP A) (SplitNodeChart.equation A) hker hreg).2

/-- The cotangent space of the chart extension has a basis given by the two coordinate
differentials. -/
theorem SplitNodeChart.chartCotangentBasis_data (A : SplitNodeChart ρ) :
    letI : Algebra A.ambientRing A.chartRing := (chartP A).algebra₂
    ∃ b : Module.Basis (Fin 2) A.chartRing (chartP A).CotangentSpace,
      ∀ i : Fin 2, b i = (1 : A.chartRing) ⊗ₜ[A.ambientRing]
        KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X i)) := by
  classical
  letI : Algebra A.ambientRing A.chartRing := (chartP A).algebra₂
  letI : IsScalarTower K (MvPolynomial (Fin 2) K) A.ambientRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  let b := mvPolynomialCotangentBasis (K := K) (S := A.ambientRing) (R := A.chartRing)
  exact ⟨b, fun i =>
    mvPolynomialCotangentBasis_apply (K := K) (S := A.ambientRing) (R := A.chartRing) i⟩

/-- The cotangent complex of the chart extension sends the class of the equation `X₀ X₁` to
`X₁ dX₀ + X₀ dX₁`. -/
theorem SplitNodeChart.chart_cotangentComplex_eq (A : SplitNodeChart ρ) :
    letI : Algebra A.ambientRing A.chartRing := (chartP A).algebra₂
    (chartP A).cotangentComplex (chartV A) =
      A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1)) •
        ((1 : A.chartRing) ⊗ₜ[A.ambientRing] KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0))) +
      A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0)) •
        ((1 : A.chartRing) ⊗ₜ[A.ambientRing] KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1))) := by
  classical
  letI : Algebra A.ambientRing A.chartRing := (chartP A).algebra₂
  let P : Algebra.Extension.{u} K A.chartRing := chartP A
  let x₀ : P.Ring := SplitNodeChart.equation A
  have hker : P.ker = Ideal.span {x₀} := by
    change RingHom.ker A.restrict = _
    exact A.ker_restrict
  have ht0 : x₀ ∈ P.ker := by
    rw [hker]
    exact Ideal.mem_span_singleton_self x₀
  have hcomplex : P.cotangentComplex (chartV A) =
      (1 : A.chartRing) ⊗ₜ[A.ambientRing] KaehlerDifferential.D K A.ambientRing x₀ := by
    change P.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨x₀, ht0⟩) = _
    rw [Algebra.Extension.cotangentComplex_mk]
    rfl
  have hD : KaehlerDifferential.D K A.ambientRing x₀ =
      algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1) •
        KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0)) +
      algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0) •
        KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1)) := by
    have hx0 : x₀ = algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0) *
        algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1) := by
      dsimp [x₀, SplitNodeChart.equation]
      rw [map_mul]
    rw [hx0, Derivation.leibniz, add_comm]
  have hsmul : ∀ (r : A.ambientRing) (ω : Ω[A.ambientRing⁄K]),
      (1 : A.chartRing) ⊗ₜ[A.ambientRing] (r • ω) =
        A.restrict r • ((1 : A.chartRing) ⊗ₜ[A.ambientRing] ω) := by
    intro r ω
    rw [TensorProduct.tmul_smul]
    congr 1
  change P.cotangentComplex (chartV A) = _
  rw [hcomplex, hD, TensorProduct.tmul_add, hsmul, hsmul]

/-- The chart trivialization has a basis generator with the specified basis and conormal class,
and over every étale chart algebra its pulled determinant comparison sends the generator to the
corresponding affine tensor product. -/
theorem SplitNodeChart.exists_chartTrivialization_generator
    {K : Type u} [Field K] {D : Scheme.{u}}
    {ρ : D ⟶ Spec (CommRingCat.of K)} [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    (A : SplitNodeChart ρ) :
    let ω := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
      (Category.comp_id ρ)).1.obj
    let M := (Scheme.Modules.pullback A.toCurve).obj ω
    let P := (SplitNodeChart.affinePresentationChoice A).extension
    letI : Algebra A.ambientRing A.chartRing := P.algebra₂
    ∃ (t : SheafOfModules.free
        (R := (Spec (CommRingCat.of A.chartRing)).ringCatSheaf.over ⊤) PUnit ≅ M.over ⊤)
      (x : Fin 2 → P.CotangentSpace)
      (v : P.Cotangent),
      (∀ (V : (Spec (CommRingCat.of A.chartRing)).Opens)
        (y : Γ(M, V)),
        ∃! c : Γ(Spec (CommRingCat.of A.chartRing), V),
          y = c • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
                (Scheme.Modules.trivializationGenerator M t)) ∧
      (∀ i : Fin 2, x i = (1 : A.chartRing) ⊗ₜ[A.ambientRing]
        KaehlerDifferential.D K A.ambientRing
          (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X i))) ∧
      (P.cotangentComplex v =
        A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 1)) • x 0 +
        A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X 0)) • x 1) ∧
      (∀ {L : Type u} [CommRing L] [Algebra K L]
        [Algebra A.chartRing L] [IsScalarTower K A.chartRing L] [Algebra.Etale A.chartRing L],
        let U := SplitNodeChart.affinePresentationChoice A
        let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
        let dP := ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)
        let CP := HomologicalComplex.double dP hRel
        let base : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
        let δ := Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L))
        let F := tilde.functor (CommRingCat.of L)
        letI : IsClosedImmersion A.lciChart.i := A.lciChart.regular.1
        letI : SmoothOfRelativeDimension A.lciChart.d A.lciChart.p := A.lciChart.smooth
        letI : Smooth A.lciChart.p :=
          SmoothOfRelativeDimension.smooth A.lciChart.d A.lciChart.p
        letI : IsOpenImmersion U.source := U.sourceOpen
        letI : IsOpenImmersion U.ambient := U.ambientOpen
        letI : IsOpenImmersion base := by
          show PresheafedSpace.IsOpenImmersion _
          infer_instance
        letI : Flat δ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
        ∀ [((Scheme.Modules.pullback A.lciChart.i).obj
            ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
              (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
                (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                  (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                    { hom := A.lciChart.p.c }).hom))).IsQuasicoherent]
          [((A.lciChart.i.conormal.obj)).IsQuasicoherent]
          [((SheafOfModules.exteriorPower A.lciChart.W.sheaf A.lciChart.d).obj
            ((Scheme.Modules.pullback A.lciChart.i).obj
              ((PresheafOfModules.sheafification (𝟙 A.lciChart.P.ringCatSheaf.obj)).obj
                (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
                  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.lciChart.p.base).homEquiv
                    (Spec (CommRingCat.of K)).sheaf A.lciChart.P.sheaf).symm
                      { hom := A.lciChart.p.c }).hom)))).IsQuasicoherent]
          [((SheafOfModules.exteriorPower A.lciChart.W.sheaf (A.lciChart.d - 1)).obj
            A.lciChart.i.conormal.obj).IsFinitePresentation]
          [Module.FinitePresentation L ((CP.X (-1)).exteriorPower (A.lciChart.d - 1))],
          let srcTerms := affineChartCotangentFactors A.lciChart.p base U.extension
            U.ambient U.source U.overBase U.cartesian
          let eP₀ := Classical.choose (ExistsUnique.exists srcTerms.1)
          let eP₁ := Classical.choose (ExistsUnique.exists (Classical.choose_spec srcTerms.2))
          let pullbackTerm {M' : A.lciChart.W.Modules} {N' : ModuleCat.{u} A.chartRing}
              (e : (Scheme.Modules.pullback U.source).obj M' ≅ tilde N') :
              (Scheme.Modules.pullback (δ ≫ U.source)).obj M' ≅
                F.obj (ModuleCat.of L (L ⊗[A.chartRing] N')) :=
            ((Scheme.Modules.pullbackComp δ U.source).symm.app M') ≪≫
              (Scheme.Modules.pullback δ).mapIso e ≪≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A.chartRing L))).app N' ≪≫
              F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L) N')
          let α := affineLocalDeterminantTildeIso A.lciChart.p A.lciChart.i A.lciChart.d
            A.lciChart.regular A.lciChart.positive A.lciChart.conormalRank
            (δ ≫ U.source) (CP.X 0) (CP.X (-1))
            (pullbackTerm eP₀ ≪≫
              F.mapIso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm)
            (pullbackTerm eP₁ ≪≫
              F.mapIso (HomologicalComplex.doubleXIso₀ dP hRel).symm)
          ∃ (ψ : Module.Dual L (⋀[L]^1 (CP.X (-1)))),
            ψ (exteriorPower.ιMulti L 1 ![
              (HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[A.chartRing] v)]) = 1 ∧
            α.hom.app ⊤ ((δ ≫ U.source).pullbackSectionsLE
              (localDeterminantLine A.lciChart.p A.lciChart.i A.lciChart.d A.lciChart.smooth
                A.lciChart.positive A.lciChart.regular A.lciChart.conormalRank)
              ⊤ ⊤ le_top
              ((schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
                (Category.comp_id ρ)).2.1 A.lciChart |>.hom.app ⊤
                (Scheme.Modules.trivializationGenerator M t))) =
              tilde.toOpen (R := CommRingCat.of L)
                (ModuleCat.of L ((⋀[L]^A.lciChart.d (CP.X 0)) ⊗[L]
                  Module.Dual L (⋀[L]^(A.lciChart.d - 1) (CP.X (-1))))) ⊤
                ((exteriorPower.ιMulti L A.lciChart.d (fun i =>
                    (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
                      ((1 : L) ⊗ₜ[A.chartRing] x i))) ⊗ₜ[L] ψ)) := by
  classical
  obtain ⟨η, hη⟩ := SplitNodeChart.chartCotangentEquiv_exists (K := K) (D := D) (ρ := ρ) A
  let v : (chartP A).Cotangent := SplitNodeChart.chartV A
  have hv : η v = 1 := by simpa only [v] using hη
  letI : IsScalarTower K (MvPolynomial (Fin 2) K) A.ambientRing :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨b, hb⟩ := SplitNodeChart.chartCotangentBasis_data (K := K) (D := D) (ρ := ρ) A
  obtain ⟨dualLin, μ, hdual_v, hμ⟩ := exists_determinant_pairing
    (R := A.chartRing) ((chartP A).CotangentSpace) ((chartP A).Cotangent) b η v hv
  obtain ⟨t, hbasis, hgen⟩ := SplitNodeChart.chartTrivialization_generator (K := K) (D := D)
    (ρ := ρ) A μ
  refine ⟨t, fun i => b i, v, ?_, ?_, ?_, ?_⟩
  · exact hbasis
  · intro i
    exact hb i
  · have hcot := SplitNodeChart.chart_cotangentComplex_eq (K := K) (D := D) (ρ := ρ) A
    have hv_def : v = SplitNodeChart.chartV A := rfl
    rw [hv_def, hcot]
    simp only [hb 0, hb 1]
    rfl
  · exact SplitNodeChart.chart_affine_comparison (K := K) (D := D) (ρ := ρ)
      A b v η dualLin μ hdual_v hμ t hgen

end

end HodgeAtoms
