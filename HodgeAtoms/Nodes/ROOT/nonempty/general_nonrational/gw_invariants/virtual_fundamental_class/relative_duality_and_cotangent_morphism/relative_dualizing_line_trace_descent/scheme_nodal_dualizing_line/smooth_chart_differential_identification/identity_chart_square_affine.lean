module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.wedge_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_etale_cotangent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.aff_comp_theta_surjective_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_source_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.chart_target_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_chart_sigma_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.etale_chart_square_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.self_chart_comparison_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.functor_affine_det_iso_zero_eval_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_affine_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry MonoidalCategory TensorProduct

universe u

namespace HodgeAtoms

/-- Affine local form of the square for the identity charts. -/
theorem identity_chart_square_affine
    {S C : Scheme.{u}} (f : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (A B : LCICurveChart f)
    (hA : ∀ x : A.W, A.e x ∈ f.smoothLocus)
    (hB : ∀ x : B.W, B.e x ∈ f.smoothLocus)
    (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [Algebra.Etale K L]
    [Nontrivial K] [Nontrivial L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (V : AffineLCIChartPresentation B (B := L) base)
    (hcomp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ r)
    (hUsmooth : Algebra.Smooth R K) (hVsmooth : Algebra.Smooth R L) :
    let hsmA := smoothChart_structural_smooth f A hA
    let hsmB := smoothChart_structural_smooth f B hB
    let IA := smooth_identity_chart A hsmA
    let IB := smooth_identity_chart B hsmB
    let θ := (local_orientation_comparison_exists f IA IB r hr).exists.choose
    let δ := (schemeDifferentialPair_etaleComparison (IA.e ≫ f) (IB.e ≫ f) r (𝟙 S)
      (by rw [← Category.assoc, hr, Category.comp_id])).exists.choose
    (Scheme.Modules.pullback V.source).map (θ.hom ≫
        (Classical.choose (smoothChart_wedge_data f IB hB)).hom) =
      (Scheme.Modules.pullback V.source).map
        (((Scheme.Modules.pullback r).map
          (Classical.choose (smoothChart_wedge_data f IA hA)).hom) ≫ δ.hom) := by
  classical
  intro hsmA hsmB IA IB θ δ
  let UI := smooth_identity_presentation A hsmA U hUsmooth
  let VI := smooth_identity_presentation B hsmB V hVsmooth
  have : SmoothOfRelativeDimension IA.d IA.p := IA.smooth
  have : SmoothOfRelativeDimension IB.d IB.p := IB.smooth
  have : Smooth IA.p := SmoothOfRelativeDimension.smooth IA.d IA.p
  have : Smooth IB.p := SmoothOfRelativeDimension.smooth IB.d IB.p
  have : IsOpenImmersion U.source := U.sourceOpen
  have : IsOpenImmersion V.source := V.sourceOpen
  have : IsOpenImmersion UI.source := UI.sourceOpen
  have : IsOpenImmersion VI.source := VI.sourceOpen
  have : IsOpenImmersion UI.ambient := UI.ambientOpen
  have : IsOpenImmersion VI.ambient := VI.ambientOpen
  have : IsClosedImmersion IA.i := IA.regular.1
  have : IsClosedImmersion IB.i := IB.regular.1
  have : Algebra.Smooth R UI.extension.Ring := UI.smooth
  have : Algebra.Smooth R VI.extension.Ring := VI.smooth
  have : Algebra.Smooth R K := hUsmooth
  have : Algebra.Smooth R L := hVsmooth
  let φ : UI.extension.Hom VI.extension := self_extension_map (R := R) (K := K) (L := L)
  have hcmp := affine_orientation_comparison (R := R) (B := K) (B' := L)
    base r IA.p IB.p IA.d IB.d IA.positive IB.positive IA.i IB.i IA.regular IB.regular
    IA.conormalRank IB.conormalRank UI.source VI.source hcomp UI.extension VI.extension
    UI.ambient VI.ambient UI.overBase VI.overBase UI.cartesian VI.cartesian φ
  obtain ⟨hP, hQ, hEP₀, hEP₁, hEQ₀, hEQ₁, hExtP, hExtQ, hFPP, hFPQ⟩ := hcmp.1
  obtain ⟨⟨g, hg, hq, _⟩, _⟩ :=
    @hcmp.2 hP hQ hEP₀ hEP₁ hEQ₀ hEQ₁ hExtP hExtQ hFPP hFPQ
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let dP := ModuleCat.ofHom (UI.extension.cotangentComplex.baseChange L)
  let dQ := ModuleCat.ofHom VI.extension.cotangentComplex
  let P := HomologicalComplex.double dP hRel
  let Q := HomologicalComplex.double dQ hRel
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : QuasiIso g := hq
  have : IsIso g := self_chart_comparison_isIso (R := R) (K := K) (L := L) g
  let m : P ≅ Q := asIso g
  have hs₀ : Function.Surjective (g.f 0).hom :=
    (HomologicalComplex.Hom.isoApp m 0).toLinearEquiv.surjective
  have hs₁ : Function.Surjective (g.f (-1)).hom :=
    (HomologicalComplex.Hom.isoApp m (-1)).toLinearEquiv.surjective
  have hθ := (local_orientation_comparison_eq_affCompTheta f (A := IA) (B := IB)
    r hr UI VI hcomp φ).trans
    (affCompTheta_surjective_spec UI VI r hcomp φ hP hQ φ g hs₀ hs₁ rfl hg)
  have hδ := identity_chart_etale_cotangent_square U V r hr hcomp δ
    (schemeDifferentialPair_etaleComparison (IA.e ≫ f) (IB.e ≫ f) r (𝟙 S)
      (by rw [← Category.assoc, hr, Category.comp_id])).exists.choose_spec
    hsmA hsmB hUsmooth hVsmooth
  let F := tilde.functor (CommRingCat.of L)
  let M := ModuleCat.of K UI.extension.CotangentSpace
  let X := ModuleCat.of L (L ⊗[K] M)
  let Y := ModuleCat.of L VI.extension.CotangentSpace
  let wP : X ≅ P.X 0 := (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
  let wQ : Y ≅ Q.X 0 := (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
  let v0 : X ≃ₗ[L] Y := LinearEquiv.ofBijective
    ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)
    (self_etale_space_bijective (R := R) (K := K) (L := L))
  have hpos : wP.hom ≫ (HomologicalComplex.Hom.isoApp m 0).hom =
      v0.toModuleIso.hom ≫ wQ.hom := by
    apply (cancel_mono wQ.inv).1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hg.2
  have hd := functor_affineDetIso_zero_eval_one F hP hQ m hs₀ hs₁ wP wQ v0 hpos
  have : Module.Finite L (Q.X (-1)) := hQ.finite₁
  have : Module.Projective L (Q.X (-1)) := hQ.projective₁
  have hQ₁ : Module.FinitePresentation L ((Q.X (-1)).exteriorPower 0) :=
    Module.finitePresentation_of_projective L (⋀[L]^0 (Q.X (-1)))
  have : Module.FinitePresentation L ((Q.X (-1)).exteriorPower (IB.d - 1)) := hQ₁
  let tgt := affineChartCotangentFactors IB.p base VI.extension VI.ambient VI.source
    VI.overBase VI.cartesian
  let eL := (Scheme.Modules.pullback VI.source).mapIso
      ((Scheme.Modules.pullbackId B.W).symm.app (schemeDifferentialPair (B.e ≫ f)).1) ≪≫
    tgt.1.exists.choose
  let s := (Classical.choose (smoothChart_wedge_data f IA hA)).hom
  let t := (Classical.choose (smoothChart_wedge_data f IB hB)).hom
  let β := affineLocalDeterminantTildeIso IB.p IB.i IB.d IB.regular IB.positive
    IB.conormalRank VI.source (Q.X 0) (Q.X (-1))
    (tgt.1.exists.choose ≪≫ F.mapIso wQ)
    (tgt.2.choose_spec.exists.choose ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm)
  have hs := identity_chart_source_pullback f A hA U hUsmooth (L := L) hP
  have ht := chart_target_coordinate F Y (Q.X 0) (Q.X (-1)) wQ
    ((Scheme.Modules.pullback VI.source).map t) eL β
    (identity_chart_sigma_formula f B hB V hVsmooth)
  exact etale_chart_square_glue r V.source (ρ ≫ U.source) hcomp θ δ s t
    _ β _ eL _ _ _ _ hθ hδ hs ht hd

end HodgeAtoms
