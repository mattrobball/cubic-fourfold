module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.descent_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The dualizing-line pullback along an isomorphism over the base is uniquely determined by
the normalized determinant identifications on charts. Postcomposing the chart map with the
isomorphism leaves its local complete intersection presentation unchanged. -/
@[blueprint "nodal_dualizing_line_iso_pullback"]
theorem schemeNodalDualizingLine_iso_pullback
    {S C C' : Scheme.{u}} (π : C ⟶ S) (π' : C' ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    [TauCeti.AlgebraicGeometry.PrestableFamily π']
    (c : C' ⟶ C) [IsIso c] (hc : c ≫ π = π') :
    let ω := schemeNodalDualizingLine (𝟙 S) π π (Category.comp_id π)
    let ω' := schemeNodalDualizingLine (𝟙 S) π' π' (Category.comp_id π')
    let overIso (A : LCICurveChart π') : LCICurveChart π :=
      { A with
        e := A.e ≫ c
        etale := by
          letI := A.etale
          infer_instance
        comm := by rw [Category.assoc, hc, A.comm] }
    ∃! α : (Scheme.Modules.pullback c).obj ω ≅ ω',
      ∀ A : LCICurveChart π',
        (Scheme.Modules.pullback A.e).mapIso α ≪≫
          schemeNodalDualizingLine_chartIso (𝟙 S) π' π' (Category.comp_id π') A =
        (Scheme.Modules.pullbackComp A.e c).app ω ≪≫
          schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso A) := by
  intro ω ω' overIso
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C ω :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) π π (Category.comp_id π)
  let M : TauCeti.AlgebraicGeometry.InvertibleSheaf C' :=
    ⟨(Scheme.Modules.pullback c).obj ω, inferInstance⟩
  have hcompat : ∀ (A B : LCICurveChart π') (r : B.W ⟶ A.W) [Etale r]
      (hr : r ≫ A.e = B.e),
      (Scheme.Modules.pullback r).mapIso
          ((Scheme.Modules.pullbackComp A.e c).app ω ≪≫
            schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso A)) ≪≫
          (local_orientation_comparison_exists π' A B r hr).exists.choose =
        (Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
          (Scheme.Modules.pullbackCongr hr).app M.obj ≪≫
            ((Scheme.Modules.pullbackComp B.e c).app ω ≪≫
              schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso B)) := by
    intro A B r _ hr
    have hr' : r ≫ (overIso A).e = (overIso B).e := by
      show r ≫ (A.e ≫ c) = B.e ≫ c
      rw [← Category.assoc, hr]
    have hnorm' : IsNormalizedLCIChartComparison (f := π) (A := overIso A) (B := overIso B) r hr'
        (local_orientation_comparison_exists π' A B r hr).exists.choose := by
      have hθ := (local_orientation_comparison_exists π' A B r hr).exists.choose_spec
      rw [IsNormalizedLCIChartComparison_eq] at hθ ⊢
      intro R K L _ _ _ _ _ _ _ _ base _ U V D T s _ hs hv hrtest liftU liftV
      have hs' : s ≫ B.e = D.e ≫ inv c := by
        apply (cancel_mono c).mp
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        exact hs
      have hres := hθ
        { extension := U.extension
          smooth := U.smooth
          ambient := U.ambient
          ambientOpen := U.ambientOpen
          source := U.source
          sourceOpen := U.sourceOpen
          overBase := U.overBase
          cartesian := U.cartesian }
        { extension := V.extension
          smooth := V.smooth
          ambient := V.ambient
          ambientOpen := V.ambientOpen
          source := V.source
          sourceOpen := V.sourceOpen
          overBase := V.overBase
          cartesian := V.cartesian }
        { D with
          e := D.e ≫ inv c
          etale := by
            letI := D.etale
            infer_instance
          comm := by simp [← hc, Category.assoc, D.comm] }
        { extension := T.extension
          smooth := T.smooth
          ambient := T.ambient
          ambientOpen := T.ambientOpen
          source := T.source
          sourceOpen := T.sourceOpen
          overBase := T.overBase
          cartesian := T.cartesian }
        s hs' hv hrtest liftU liftV
      convert hres using 2
    have hcomp : (local_orientation_comparison_exists π' A B r hr).exists.choose =
        (local_orientation_comparison_exists π (overIso A) (overIso B) r hr').exists.choose :=
      ((local_orientation_comparison_exists π (overIso A) (overIso B) r hr').unique
        (local_orientation_comparison_exists π (overIso A) (overIso B) r hr').exists.choose_spec
        hnorm').symm
    have hnat := schemeNodalDualizingLine_chartIso_natural (𝟙 S) π π (Category.comp_id π)
      (overIso A) (overIso B) r hr'
    have hquad : (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp A.e c).hom.app ω) ≫
        (Scheme.Modules.pullbackComp r (overIso A).e).hom.app ω ≫
          (Scheme.Modules.pullbackCongr hr').hom.app ω ≫
            (schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso B)).hom =
      (Scheme.Modules.pullbackComp r A.e).hom.app M.obj ≫
        (Scheme.Modules.pullbackCongr hr).hom.app M.obj ≫
          (Scheme.Modules.pullbackComp B.e c).hom.app ω ≫
            (schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso B)).hom := by
      have h := AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
        r A.e c hr ω
      have h2 := congrArg (fun t => (Scheme.Modules.pullback r).map
        ((Scheme.Modules.pullbackComp A.e c).hom.app ω) ≫ t ≫
          (Scheme.Modules.pullbackComp B.e c).hom.app ω ≫
            (schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso B)).hom) h
      simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app] at h2
      simpa using h2
    rw [hcomp]
    apply Iso.ext
    have hnat_hom := congrArg Iso.hom hnat
    simp only [Iso.trans_hom, Functor.mapIso_hom] at hnat_hom
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc] at ⊢
    rw [hnat_hom]
    exact hquad
  obtain ⟨e, heprop, heuniq⟩ :=
    schemeNodalDualizingLine_unique (𝟙 S) π' π' (Category.comp_id π') M
      (fun A => (Scheme.Modules.pullbackComp A.e c).app ω ≪≫
        schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso A)) hcompat
  refine ⟨e.symm, ?_, ?_⟩
  · intro A
    apply Iso.ext
    have h := congrArg Iso.hom (heprop A)
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h ⊢
    rw [← h, ← Category.assoc, ← Functor.map_comp]
    simp
  · intro β hβ
    have hβsymm : ∀ A : LCICurveChart π',
        (Scheme.Modules.pullback A.e).mapIso β.symm ≪≫
            ((Scheme.Modules.pullbackComp A.e c).app ω ≪≫
              schemeNodalDualizingLine_chartIso (𝟙 S) π π (Category.comp_id π) (overIso A)) =
          schemeNodalDualizingLine_chartIso (𝟙 S) π' π' (Category.comp_id π') A := by
      intro A
      apply Iso.ext
      have h := congrArg Iso.hom (hβ A)
      simp only [Iso.trans_hom, Functor.mapIso_hom] at h
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
      rw [← h, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
      simp
    have hβe : β.symm = e := heuniq β.symm hβsymm
    simpa using congrArg Iso.symm hβe

end HodgeAtoms
