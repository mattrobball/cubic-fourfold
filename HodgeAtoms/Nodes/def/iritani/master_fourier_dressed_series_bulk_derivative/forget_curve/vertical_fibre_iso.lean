module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- First-marking stabilization on the stack fibre agrees with the given
lower vertical family if that family is obtained by the same target
monomorphism as the upper one. -/
theorem mixedForgetVertical_fibreIso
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
    ∀ (e : F'.curve.total ≅ F.curve.total),
      e.hom ≫ F.curve.toBase = F'.curve.toBase →
      (∀ i, F'.curve.marking i ≫ e.hom = F.curve.marking i) →
      e.hom ≫ F.map ≫ h = F'.map →
      ∀ (ξ : (degreeStableMapProperty Z n δ).fullsubcategory.obj ⟨op S⟩),
      (ξ.obj.of.obj ≅ G.postcomp h hh) →
      Nonempty (((d'.2.1.left.app ⟨op S.left⟩).toFunctor.obj
        ((inclFibre (F := (degreeStableMapProperty Z (n+1) δ).fullsubcategory)
          S.left S.hom).obj ζ)) ≅
        (inclFibre (F := (degreeStableMapProperty Z n δ).fullsubcategory)
          S.left S.hom).obj ξ) := by
  intro d d' S η ζ h hm hh F F' G e eb em ev ξ hk
  let := degreeStableMapProperty_isClosed Z n δ
  obtain ⟨i, _, _⟩ := mixedForgetVertical_sliceIso Y Z n β δ hy hz S η ζ h hh e eb em ev
  let z := (d'.1.app ⟨op S⟩).toFunctor.obj ζ
  let j : z.obj.of ≅ ξ.obj.of := ObjectProperty.isoMk _ (i ≪≫ hk.symm)
  let l : z ≅ ξ := ObjectProperty.isoMk _ (Core.isoMk j)
  obtain ⟨c⟩ := firstMarkingStabilization_sliceAppIso Z n δ hz S.left S.hom
  exact ⟨c.app ζ ≪≫ (inclFibre (F := (degreeStableMapProperty Z n δ).fullsubcategory)
    S.left S.hom).mapIso l⟩

end HodgeAtoms.Stack
