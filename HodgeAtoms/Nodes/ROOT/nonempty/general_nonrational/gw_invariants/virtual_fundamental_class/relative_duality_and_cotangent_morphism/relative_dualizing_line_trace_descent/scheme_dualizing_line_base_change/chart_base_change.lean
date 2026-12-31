module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_regular_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_conormal_rank_base_change

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Every étale lci chart of a flat morphism of schemes base-changes, along any Cartesian
square of schemes, to an étale lci chart of the base-changed morphism of the same ambient
relative dimension: its source, ambient and closed embedding are the base changes of those of
the original chart. -/
@[blueprint "dualizing_chart_base_change"]
theorem lciCurveChart_exists_baseChange
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} [Flat f] {f' : C' ⟶ S'} {g : S' ⟶ S} {gC : C' ⟶ C}
    (_ : IsPullback gC f' f g) (A : LCICurveChart f) :
    ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P),
      A.d = A'.d ∧ IsPullback k A'.e A.e gC ∧ IsPullback l A'.p A.p g ∧
        IsPullback k A'.i A.i l := by
  have h_chart :
      ∃ (A' : LCICurveChart f') (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P),
        A.d = A'.d ∧ IsPullback k A'.e A.e gC ∧ IsPullback l A'.p A.p g ∧
          IsPullback k A'.i A.i l := by
    classical
    let W' : Scheme.{u} := pullback A.e gC
    let P' : Scheme.{u} := pullback A.p g
    let k : W' ⟶ A.W := pullback.fst A.e gC
    let e' : W' ⟶ C' := pullback.snd A.e gC
    let l : P' ⟶ A.P := pullback.fst A.p g
    let p' : P' ⟶ S' := pullback.snd A.p g
    have hW : IsPullback k e' A.e gC := IsPullback.of_hasPullback A.e gC
    have hP : IsPullback l p' A.p g := IsPullback.of_hasPullback A.p g
    let hbase : IsPullback gC f' f g := ‹IsPullback gC f' f g›
    have hcompat : k ≫ A.i ≫ A.p = (e' ≫ f') ≫ g := by
      calc
        k ≫ A.i ≫ A.p = k ≫ (A.i ≫ A.p) := by simp
        _ = k ≫ (A.e ≫ f) := by rw [A.comm]
        _ = (k ≫ A.e) ≫ f := by rw [← Category.assoc]
        _ = (e' ≫ gC) ≫ f := by rw [hW.w]
        _ = e' ≫ (gC ≫ f) := by rw [Category.assoc]
        _ = e' ≫ (f' ≫ g) := by rw [hbase.w]
        _ = (e' ≫ f') ≫ g := by rw [← Category.assoc]
    let i' : W' ⟶ P' := pullback.lift (k ≫ A.i) (e' ≫ f') hcompat
    have hi_fst : i' ≫ l = k ≫ A.i := by
      dsimp [i', l]
      exact pullback.lift_fst (k ≫ A.i) (e' ≫ f') hcompat
    have hi_snd : i' ≫ p' = e' ≫ f' := by
      dsimp [i', p']
      exact pullback.lift_snd (k ≫ A.i) (e' ≫ f') hcompat
    have hWS : IsPullback k (i' ≫ p') (A.i ≫ A.p) g := by
      simpa only [hi_snd, A.comm] using IsPullback.paste_vert hW hbase
    have hcomm : k ≫ A.i = i' ≫ l := by
      exact hi_fst.symm
    have hfinal : IsPullback k i' A.i l :=
      (IsPullback.paste_vert_iff hP hcomm).mp hWS
    have hreg : IsRegularClosedImmersion i' :=
      lciCurveChart_baseChange_regular hbase A hW hP hfinal
    have hrank := lciCurveChart_baseChange_conormalRank hbase A hW hP hfinal hreg
    let A' : LCICurveChart f' :=
      { W := W'
        e := e'
        etale := MorphismProperty.IsStableUnderBaseChange.of_isPullback hW A.etale
        P := P'
        p := p'
        d := A.d
        positive := A.positive
        smooth := MorphismProperty.IsStableUnderBaseChange.of_isPullback hP A.smooth
        i := i'
        regular := hreg
        comm := by
          simpa [i', p', e'] using (pullback.lift_snd (k ≫ A.i) (e' ≫ f') hcompat)
        conormalRank := hrank }
    exact ⟨A', k, l, rfl,
      hW,
      hP,
      hfinal⟩
  exact h_chart

end HodgeAtoms
