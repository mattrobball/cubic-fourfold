module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.moving_degree
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.log_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.multidegree_trivial
import HodgeAtoms.Nodes.«def».qrr_flow.grr.line_descent
import HodgeAtoms.Nodes.«def».qrr_flow.grr.log_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.log_pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_comparison
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
namespace HodgeAtoms
open Stack

/-- On a complex genus-zero fibre the normalized degrees characterize the log line. -/
theorem qrrFlowGRRLogFibre {n : ℕ} (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (h : GenusZero P.toBase) (L : InvertibleSheaf P.total)
    (hd : ∀ (v : Set P.total) (hv : v ∈ irreducibleComponents P.total),
      let g := P.total.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ P.toBase⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) =
        -2 + (HodgeAtoms.specialPointCount P hv.1.genericPoint : ℤ)) :
    let ω := (schemeNodalDualizingDescent (𝟙 _) P.toBase P.toBase (Category.comp_id _)).1
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    Nonempty (L ≅ InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)) := by
  exact qrrFlowGRRMultidegreeTrivial P.toBase h L _ fun v hv =>
    (hd v hv).trans (qrrFlowGRRLogDegree P h v hv).symm

/-- A single section fixes the ambiguity from the base in fibrewise comparison. -/
theorem qrrFlowGRRPointedComparison {k : Type} [Field k] [IsAlgClosed k] {S X : Scheme.{0}} (b : S ⟶ Spec (.of k))
    [LocallyOfFiniteType b] (π : X ⟶ S) [PrestableFamily π] (hg : GenusZero π)
    (σ : S ⟶ X) (hs : σ ≫ π = 𝟙 _) (L M : InvertibleSheaf X)
    (h : ∀ t : Spec (.of k) ⟶ S, t ≫ b = 𝟙 _ →
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj L ≅
        (InvertibleSheaf.pullback (pullback.fst π t)).obj M))
    (hsL : Nonempty ((InvertibleSheaf.pullback σ).obj L ≅ InvertibleSheaf.trivial S))
    (hsM : Nonempty ((InvertibleSheaf.pullback σ).obj M ≅ InvertibleSheaf.trivial S)) :
    Nonempty (L ≅ M) := by
  obtain ⟨e⟩ := qrrFlowGRRLineDescent b π hg σ hs L M h
  apply HilbertGraph.nonempty_iso_of_tensor_dual_trivial
  exact ⟨e ≪≫ (InvertibleSheaf.pullback π).mapIso
    (InvertibleSheaf.tensorProductCongrLeft (hsL.some ≪≫ hsM.some.symm) ≪≫
      InvertibleSheaf.tensorDualIso _) ≪≫ InvertibleSheaf.pullbackTrivialIso π⟩

/-- Identify the moving cotangent line on the family from its normalization at a marking. -/
theorem qrrFlowGRRMovingComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (T : Over (Spec (.of ℂ)))
    [LocallyOfFiniteType T.hom] (i : Fin n) (A : PrestableMap (pullback.snd Y.structureMap T.hom) n) (hA : GenusZero A.curve.toBase)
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
    let ω := (schemeNodalDualizingDescent (𝟙 _) A.curve.toBase A.curve.toBase (Category.comp_id _)).1
    let I := A.curve.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    Nonempty ((InvertibleSheaf.pullback (A.curve.marking i)).obj N ≅ InvertibleSheaf.trivial T.left) →
    Nonempty (N ≅ InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)) := by
  intro G e r hb hs h0 hd P N ω I ht
  refine qrrFlowGRRPointedComparison T.hom A.curve.toBase hA (A.curve.marking i)
    (A.curve.marking_comp_toBase i) N _ ?_ ht (qrrFlowGRRLogSection A.curve i)
  intro t h
  have hD : GenusZero (A.pullback t).curve.toBase :=
    GenusZero.of_isPullback (IsPullback.of_hasPullback _ t) hA
  obtain ⟨u⟩ := qrrFlowGRRLogFibre (A.pullback t).curve hD
    ((InvertibleSheaf.pullback (pullback.fst A.curve.toBase t)).obj N)
    (qrrFlowGRRMovingDegree Y n T A hA F hF e r hb hs h0 hd t h)
  obtain ⟨v⟩ := qrrFlowGRRLogPullback A.curve (A.pullback t).curve
    (IsPullback.of_hasPullback _ t) (A.curve.pullback_marking_fst t)
  exact ⟨u ≪≫ v.symm⟩

end HodgeAtoms
