module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_component
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Keep all normalized component degrees of the moving cotangent line,
before summing them to obtain the dilaton coefficient. -/
theorem qrrFlowGRRMovingDegree
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (T : Over (Spec (.of ℂ)))
    (A : PrestableMap (pullback.snd Y.structureMap T.hom) n) (hA : GenusZero A.curve.toBase)
    (F : PrestableMap (pullback.snd Y.structureMap (A.curve.toBase ≫ T.hom)) (n + 1))
    (hF : GenusZero F.curve.toBase) :
    let G := A.pullback A.curve.toBase
    ∀ (e : pullback (pullback.snd Y.structureMap T.hom) A.curve.toBase ≅
            pullback Y.structureMap (A.curve.toBase ≫ T.hom))
          (r : F.curve.total ⟶ G.curve.total)
          (hb : r ≫ G.curve.toBase = F.curve.toBase)
          (hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
          (_ : F.curve.marking 0 ≫ r ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _)
          (_ : extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs),
    let P := F.curve
    let N : InvertibleSheaf A.curve.total := ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine P.toBase (P.marking 0),
          gwMarkedSectionCotangentLine_isInvertible_ofPointed P 0⟩
    ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      let D := (A.pullback t).curve
      let L := (InvertibleSheaf.pullback (pullback.fst A.curve.toBase t)).obj N
      ∀ (v : Set D.total) (hv : v ∈ irreducibleComponents D.total),
        let g := D.total.fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ D.toBase⟩
        InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) =
          -2 + (HodgeAtoms.specialPointCount D hv.1.genericPoint : ℤ) := by
  classical
  intro G e r hb hs h0 hd P N t ht D L v hv
  let G₀ := A.pullback t
  have hD : GenusZero D.toBase := GenusZero.of_isPullback (IsPullback.of_hasPullback _ t) hA
  obtain ⟨B, u, hu, hδ, hB, hu0, hdesc, ⟨iso⟩⟩ :=
    diagonalExpansionOnComponent Y n T A hA F hF e r hb hs h0 hd t ht v hv
  let : (D.total.fromSpecResidueField hv.1.genericPoint).normalization.Over (Spec (.of ℂ)) :=
    ⟨(D.total.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ D.toBase⟩
  have hlocal := contraction_special_point_factor _ n G₀ hD v hv B hB u hu hδ hu0 hdesc
  have hcomp := newMarkingLine_component_degree _ n G₀ hD v hv B hB u hu hδ hu0 hdesc hlocal
  exact (InvertibleSheaf.eulerDegree_congr ℂ iso).trans hcomp

end HodgeAtoms.Stack
