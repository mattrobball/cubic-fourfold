module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_curve_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On the actual fixed-degree slices, a comparison of the original families
over a target monomorphism induces a unique comparison of the stabilized
families commuting with their chosen contractions. -/
theorem mixedForgetVertical_sliceIso
    (Y Z : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (δ : IntegralSingularHomology 2 (ComplexPoint Z.over))
    (hy : β ≠ 0 ∨ 3 ≤ n) (hz : δ ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    letI := degreeStableMapProperty_isClosed Z n δ
    letI := degreeStableMapProperty_isClosed Z (n+1) δ
    let d := (actualStabilizationStableRange Y n β hy).2.val
    let d' := (actualStabilizationStableRange Z n δ hz).2.val
    ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (n+1) β).fullsubcategory.obj ⟨op S⟩)
      (ζ : (degreeStableMapProperty Z (n+1) δ).fullsubcategory.obj ⟨op S⟩)
      (h : pullback Y.structureMap S.hom ⟶ pullback Z.structureMap S.hom) [Mono h]
      (hh : h ≫ pullback.snd Z.structureMap S.hom = pullback.snd Y.structureMap S.hom),
    let F := η.obj.of.obj
    let F' := ζ.obj.of.obj
    let G := ((d.1.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
    let G' := ((d'.1.app ⟨op S⟩).toFunctor.obj ζ).obj.of.obj
    ∀ (e : F'.curve.total ≅ F.curve.total),
      e.hom ≫ F.curve.toBase = F'.curve.toBase →
      (∀ i, F'.curve.marking i ≫ e.hom = F.curve.marking i) →
      e.hom ≫ F.map ≫ h = F'.map →
      ∃! i : G' ≅ G.postcomp h hh,
        d'.2.2.2 S ζ ≫ i.hom.curve.hom = e.hom ≫ d.2.2.2 S η := by
  intro d d' S η ζ h hm hh F F' G G' e eb em ev
  obtain ⟨b,v,m,a⟩ :=
    (actualStabilizationStableRange_curve_and_fibers Y n β hy).2.2.2 S η
  obtain ⟨b',v',m',a'⟩ :=
    (actualStabilizationStableRange_curve_and_fibers Z n δ hz).2.2.2 S ζ
  let y := (d.1.app ⟨op S⟩).toFunctor.obj η
  let z := (d'.1.app ⟨op S⟩).toFunctor.obj ζ
  have hs : G.IsStableMap := degreeStableMapProperty_stable y.property
  have hs' : G'.IsStableMap := degreeStableMapProperty_stable z.property
  exact mixedForgetVertical_curveIso h hh F G F' G' η.obj.of.property y.obj.of.property hs
    ζ.obj.of.property z.obj.of.property hs' e eb em ev (d.2.2.2 S η) (d'.2.2.2 S ζ)
    b b' v v' m m' a a'

end HodgeAtoms.Stack
