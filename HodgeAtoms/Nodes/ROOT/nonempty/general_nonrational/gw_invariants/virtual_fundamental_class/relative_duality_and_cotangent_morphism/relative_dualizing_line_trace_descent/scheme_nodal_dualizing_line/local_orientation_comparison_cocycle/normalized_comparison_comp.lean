module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.local_agreement

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Normalized chart comparisons compose: if `θ` is normalized for `r` and `φ` is normalized
for `s`, then the composite `(s ≫ r)^* L_A ≅ s^* r^* L_A ≅ s^* L_B ≅ L_D` is normalized for
`s ≫ r`. -/
@[blueprint "normalized_chart_comparison_comp"]
theorem normalizedLCIChartComparison_comp
    {S C : Scheme.{u}} {f : C ⟶ S} {A B D : LCICurveChart f}
    (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
    (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e)
    (θ : (Scheme.Modules.pullback r).obj Line[A] ≅ Line[B])
    (φ : (Scheme.Modules.pullback s).obj Line[B] ≅ Line[D])
    (hθ : IsNormalizedLCIChartComparison r hr θ)
    (hφ : IsNormalizedLCIChartComparison s hs φ) :
    IsNormalizedLCIChartComparison (s ≫ r) (by rw [Category.assoc, hr, hs])
      (((Scheme.Modules.pullbackComp s r).app Line[A]).symm ≪≫
        (Scheme.Modules.pullback s).mapIso θ ≪≫ φ) := by
  classical
  have hsr : (s ≫ r) ≫ A.e = D.e := by rw [Category.assoc, hr, hs]
  obtain ⟨ψ, hψ, -⟩ := chart_comparison_gluing f A D (s ≫ r) hsr
  have key : ((Scheme.Modules.pullbackComp s r).app Line[A]).symm ≪≫
      (Scheme.Modules.pullback s).mapIso θ ≪≫ φ = ψ := ?_
  · subst key
    exact @hψ
  apply Iso.ext
  let d : ∀ x : D.W, NormalizedCompositeLocalData A B D r s x := fun x =>
    Classical.choice (normalizedCompositeLocalData_cover f A B D r s hr hs x)
  let O : D.W → D.W.Opens := fun x =>
    haveI := (d x).V.sourceOpen
    (d x).V.source.opensRange
  have hO : iSup O = ⊤ := by
    refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, ?_⟩
    have := (d x).V.sourceOpen
    obtain ⟨y, hy⟩ := (d x).point_mem
    exact ⟨y, hy⟩
  apply Scheme.Modules.hom_ext_of_iSup_eq_top O hO
  intro x
  let z := d x
  have := z.V.sourceOpen
  have hpullHom := normalizedCompositeLocalData_agree r s hr hs θ φ hθ hφ ψ hψ z
  set g := ((Scheme.Modules.pullbackComp s r).app Line[A]).inv ≫
    (Scheme.Modules.pullback s).map θ.hom ≫ φ.hom with hg
  have hcomp : (((Scheme.Modules.pullbackComp s r).app Line[A]).symm ≪≫
      (Scheme.Modules.pullback s).mapIso θ ≪≫ φ).hom = g := by
    simp [hg]
  rw [hcomp]
  -- Pass from the pullback along the open immersion to the restriction to its range.
  let m := (Scheme.Modules.pullback (s ≫ r)).obj Line[A]
  let η := Scheme.Modules.restrictFunctorIsoPullback z.V.source
  have hη := η.hom.naturality g
  have hη' := η.hom.naturality ψ.hom
  have hDom : (Scheme.Modules.restrictFunctor z.V.source).map g =
      (Scheme.Modules.restrictFunctor z.V.source).map ψ.hom := by
    apply (cancel_mono (η.app Line[D]).hom).1
    calc
      (Scheme.Modules.restrictFunctor z.V.source).map g ≫ (η.app Line[D]).hom =
          (η.app m).hom ≫ (Scheme.Modules.pullback z.V.source).map g := hη
      _ = (η.app m).hom ≫ (Scheme.Modules.pullback z.V.source).map ψ.hom := by rw [hpullHom]
      _ = (Scheme.Modules.restrictFunctor z.V.source).map ψ.hom ≫ (η.app Line[D]).hom :=
        hη'.symm
  let e := z.V.source.isoOpensRange
  let η₂ := Scheme.Modules.restrictFunctorComp e.inv z.V.source
  have hAfter : ((Scheme.Modules.restrictFunctor z.V.source ⋙
      Scheme.Modules.restrictFunctor e.inv).map g) =
      ((Scheme.Modules.restrictFunctor z.V.source ⋙
        Scheme.Modules.restrictFunctor e.inv).map ψ.hom) := by
    simpa only [Functor.comp_map] using
      congrArg ((Scheme.Modules.restrictFunctor e.inv).map) hDom
  have hη₂ := η₂.hom.naturality g
  have hη₂' := η₂.hom.naturality ψ.hom
  have hComp : (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map g =
      (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map ψ.hom := by
    apply (cancel_mono (η₂.app Line[D]).hom).1
    calc
      (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map g ≫ (η₂.app Line[D]).hom =
          (η₂.app m).hom ≫ ((Scheme.Modules.restrictFunctor z.V.source ⋙
            Scheme.Modules.restrictFunctor e.inv).map g) := hη₂
      _ = (η₂.app m).hom ≫ ((Scheme.Modules.restrictFunctor z.V.source ⋙
            Scheme.Modules.restrictFunctor e.inv).map ψ.hom) := by rw [hAfter]
      _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map ψ.hom ≫
            (η₂.app Line[D]).hom := hη₂'.symm
  let κ := Scheme.Modules.restrictFunctorCongr (Scheme.Hom.isoOpensRange_inv_comp z.V.source)
  have hκ := κ.hom.naturality g
  have hκ' := κ.hom.naturality ψ.hom
  have hprefix : (κ.app m).hom ≫
        (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map g =
      (κ.app m).hom ≫
        (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map ψ.hom := by
    calc
      _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map g ≫
            (κ.app Line[D]).hom := hκ.symm
      _ = (Scheme.Modules.restrictFunctor (e.inv ≫ z.V.source)).map ψ.hom ≫
            (κ.app Line[D]).hom := by rw [hComp]
      _ = _ := hκ'
  have hRange : (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map g =
      (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map ψ.hom := by
    calc
      _ = (κ.app m).inv ≫ ((κ.app m).hom ≫
            (Scheme.Modules.restrictFunctor z.V.source.opensRange.ι).map g) := by simp
      _ = _ := congrArg (fun k => (κ.app m).inv ≫ k) hprefix
      _ = _ := by simp
  exact hRange

end HodgeAtoms
