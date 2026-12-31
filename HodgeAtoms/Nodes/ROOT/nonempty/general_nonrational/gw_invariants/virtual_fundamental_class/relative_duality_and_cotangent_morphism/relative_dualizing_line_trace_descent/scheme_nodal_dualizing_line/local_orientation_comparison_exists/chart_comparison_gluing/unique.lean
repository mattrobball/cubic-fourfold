module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_uniqueness

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- The normalization on affine presentations determines at most one global comparison. -/
@[blueprint "chart_comparison_gluing.unique"]
theorem chartComparisonGluingUnique
    {S C : Scheme.{u}} (f : C ⟶ S)
    (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e)
    (θ θ' : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B])
    (hθ : IsNormalizedLCIChartComparison r hr θ)
    (hθ' : IsNormalizedLCIChartComparison r hr θ') : θ = θ' := by
  have h : θ.hom = θ'.hom := by
    classical
    let d : ∀ x : B.W, ChartComparisonAffineLocalData A B r hr x := fun x =>
      Classical.choice (chartComparisonAffineLocalData_cover f A B r hr x)
    let O : B.W → B.W.Opens := fun x => by
      letI := (d x).commRingR
      letI := (d x).commRingK
      letI := (d x).commRingL
      letI := (d x).algebraRK
      letI := (d x).algebraRL
      letI := (d x).algebraKL
      letI := (d x).scalarTower
      letI := (d x).etaleKL
      letI := (d x).V_sourceOpen
      exact (d x).V.source.opensRange
    have hO : iSup O = ⊤ := by
      ext x
      rw [TopologicalSpace.Opens.coe_iSup]
      simp only [Set.mem_iUnion, Set.mem_univ]
      constructor
      · intro _
        trivial
      · intro _
        let z := d x
        letI := z.commRingR
        letI := z.commRingK
        letI := z.commRingL
        letI := z.algebraRK
        letI := z.algebraRL
        letI := z.algebraKL
        letI := z.scalarTower
        letI := z.etaleKL
        letI := z.V_sourceOpen
        exact ⟨x, z.point_mem_source⟩
    apply Scheme.Modules.hom_ext_of_iSup_eq_top O hO
    intro x
    let z := d x
    letI := z.commRingR
    letI := z.commRingK
    letI := z.commRingL
    letI := z.algebraRK
    letI := z.algebraRL
    letI := z.algebraKL
    letI := z.scalarTower
    letI := z.etaleKL
    letI := z.baseOpen
    letI := z.V_sourceOpen
    letI := z.etaleS
    have hpull := chartComparisonGluingUnique_on_affine
      f A B r hr θ θ' hθ hθ' z.U z.V z.D z.T z.s z.hs z.hv z.hr_source z.liftU z.liftV
    have hpullHom : (Scheme.Modules.pullback z.V.source).map θ.hom =
        (Scheme.Modules.pullback z.V.source).map θ'.hom := by
      simpa only [Functor.mapIso_hom] using congrArg Iso.hom hpull
    let η := Scheme.Modules.restrictFunctorIsoPullback z.V.source
    have hη := η.hom.naturality θ.hom
    have hη' := η.hom.naturality θ'.hom
    have hDom : (Scheme.Modules.restrictFunctor z.V.source).map θ.hom =
        (Scheme.Modules.restrictFunctor z.V.source).map θ'.hom := by
      apply (cancel_mono (η.app Line[B]).hom).1
      calc
        (Scheme.Modules.restrictFunctor z.V.source).map θ.hom ≫ (η.app Line[B]).hom =
            (η.app ((Scheme.Modules.pullback r).obj Line[A])).hom ≫
              (Scheme.Modules.pullback z.V.source).map θ.hom := hη
        _ = (η.app ((Scheme.Modules.pullback r).obj Line[A])).hom ≫
              (Scheme.Modules.pullback z.V.source).map θ'.hom := by rw [hpullHom]
        _ = (Scheme.Modules.restrictFunctor z.V.source).map θ'.hom ≫
              (η.app Line[B]).hom := hη'.symm
    let e := z.V.source.isoOpensRange
    let η₂ := Scheme.Modules.restrictFunctorComp e.inv z.V.source
    have hAfter : ((Scheme.Modules.restrictFunctor z.V.source ⋙
        Scheme.Modules.restrictFunctor e.inv).map θ.hom) =
        ((Scheme.Modules.restrictFunctor z.V.source ⋙
          Scheme.Modules.restrictFunctor e.inv).map θ'.hom) := by
      simpa only [Functor.comp_map] using
        congrArg ((Scheme.Modules.restrictFunctor e.inv).map) hDom
    have hη₂ := η₂.hom.naturality θ.hom
    have hη₂' := η₂.hom.naturality θ'.hom
    have hComp : (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ.hom =
        (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ'.hom := by
      apply (cancel_mono (η₂.app Line[B]).hom).1
      calc
        (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ.hom ≫
            (η₂.app Line[B]).hom =
              (η₂.app ((Scheme.Modules.pullback r).obj Line[A])).hom ≫
                ((Scheme.Modules.restrictFunctor z.V.source ⋙
                  Scheme.Modules.restrictFunctor e.inv).map θ.hom) := hη₂
        _ = (η₂.app ((Scheme.Modules.pullback r).obj Line[A])).hom ≫
              ((Scheme.Modules.restrictFunctor z.V.source ⋙
                Scheme.Modules.restrictFunctor e.inv).map θ'.hom) :=
                  congrArg (fun g => (η₂.app ((Scheme.Modules.pullback r).obj Line[A])).hom ≫ g)
                    hAfter
        _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ'.hom ≫
              (η₂.app Line[B]).hom := hη₂'.symm
    let κ := Scheme.Modules.restrictFunctorCongr
      (Scheme.Hom.isoOpensRange_inv_comp z.V.source)
    have hκ := κ.hom.naturality θ.hom
    have hκ' := κ.hom.naturality θ'.hom
    let m := (Scheme.Modules.pullback r).obj Line[A]
    have hprefix : (κ.app m).hom ≫
          (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map θ.hom =
        (κ.app m).hom ≫
          (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map θ'.hom := by
      calc
        _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ.hom ≫
              (κ.app Line[B]).hom := hκ.symm
        _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map θ'.hom ≫
              (κ.app Line[B]).hom := by rw [hComp]
        _ = _ := hκ'
    have hRange : (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map θ.hom =
        (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map θ'.hom := by
      calc
        _ = (κ.app m).inv ≫ ((κ.app m).hom ≫
              (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map θ.hom) := by simp
        _ = _ := congrArg (fun g => (κ.app m).inv ≫ g) hprefix
        _ = _ := by simp
    change (Scheme.Modules.restrictFunctor (O x).ι).map θ.hom =
      (Scheme.Modules.restrictFunctor (O x).ι).map θ'.hom
    exact hRange

  exact Iso.ext h

end HodgeAtoms
