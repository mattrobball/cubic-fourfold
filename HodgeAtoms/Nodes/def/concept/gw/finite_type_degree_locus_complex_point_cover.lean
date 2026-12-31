module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_map_comp
import HodgeAtoms.Nodes.«def».concept.gw.smooth_curve_fiber_class_constant_arbitrary_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

@[blueprint "finite_type_degree_locus_complex_point_cover"]
theorem finiteTypeDegreeLocusComplexPointCover
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    (ξ : (Stack.markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S))) :
    ∀ s : ComplexPoint S,
      ∃ γ : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint (Over.mk sY)),
        s.underlying ∈ finiteTypeHomologicalDegreeOpen Y sY n S ξ γ := by
  intro s
  let γ := markedMapFibreDegree Y sY n
    (((Stack.markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj ξ)
  have hconst : ∀ s' : ComplexPoint S,
      s'.underlying ∈ connectedComponent s.underlying →
      markedMapFibreDegree Y sY n
        (((Stack.markedMapSlicePseudofunctor sY n).map s'.op.toLoc).toFunctor.obj ξ) = γ := by
    intro s' hs'
    have hclosed : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
      Subsingleton.elim _ _
    have hunderlying (x : ComplexPoint S) :
        x.underlying = x.left (⊥ : PrimeSpectrum ℂ) := by
      change x.left (IsLocalRing.closedPoint ℂ) = x.left (⊥ : PrimeSpectrum ℂ)
      exact congrArg x.left hclosed
    have hcc :
        connectedComponent (s.left (⊥ : PrimeSpectrum ℂ)) =
          connectedComponent (s'.left (⊥ : PrimeSpectrum ℂ)) := by
      calc
        _ = connectedComponent s.underlying := by rw [← hunderlying s]
        _ = connectedComponent s'.underlying := connectedComponent_eq hs'
        _ = _ := by rw [hunderlying s']
    obtain ⟨r, B, hB, h, a, b, hstart, hlast, hmatch⟩ :=
      HodgeAtoms.ConnectedCurveChain.curve_chain_connectedness S s s' |>.mp hcc
    let pointDegree :
        (Over.mk (𝟙 (Spec (.of ℂ))) ⟶ S) →
          AlgebraicTopology.Singular.IntegralSingularHomology 2
            (ComplexPoint (Over.mk sY)) :=
      fun p => markedMapFibreDegree Y sY n
        (((Stack.markedMapSlicePseudofunctor sY n).map p.op.toLoc).toFunctor.obj ξ)
    let d : Fin (r + 1) →
        AlgebraicTopology.Singular.IntegralSingularHomology 2
          (ComplexPoint (Over.mk sY)) :=
      fun i => pointDegree (a i ≫ h i)
    have hcurve (j : Fin (r + 1)) :
        d j = pointDegree (b j ≫ h j) := by
      rcases hB j with ⟨_, hqc, hint, hsmooth⟩
      let : QuasiCompact (B j).hom := hqc
      let : IsIntegral (B j).left := hint
      let : SmoothOfRelativeDimension 1 (B j).hom := hsmooth
      let ηj : Stack.MarkedMapObject sY (B j).hom n :=
        ((Stack.markedMapSlicePseudofunctor sY n).map (h j).op.toLoc).toFunctor.obj ξ
      calc
        d j = markedMapFibreDegree Y sY n
            (((Stack.markedMapSlicePseudofunctor sY n).map
              ((a j ≫ h j).op.toLoc)).toFunctor.obj ξ) := rfl
        _ = markedMapFibreDegree Y sY n
            (((Stack.markedMapSlicePseudofunctor sY n).map (a j).op.toLoc).toFunctor.obj ηj) := by
          simpa [ηj] using markedMapFibreDegree_map_comp Y sY n (h j) (a j) ξ
        _ = complexFiberClass (Over.mk sY) (B j) n ηj (a j) := by
          exact (complexFiberClass_eq_markedMapFibreDegree Y sY (B j) n ηj (a j)).symm
        _ = complexFiberClass (Over.mk sY) (B j) n ηj (b j) := by
          exact smoothCurveFiberClassConstantArbitraryTarget
            (Over.mk sY) (B j) n ηj (a j) (b j)
        _ = markedMapFibreDegree Y sY n
            (((Stack.markedMapSlicePseudofunctor sY n).map (b j).op.toLoc).toFunctor.obj ηj) := by
          exact complexFiberClass_eq_markedMapFibreDegree Y sY (B j) n ηj (b j)
        _ = pointDegree (b j ≫ h j) := by
          simpa [pointDegree, ηj] using
            (markedMapFibreDegree_map_comp Y sY n (h j) (b j) ξ).symm
    have hedge (i : Fin r) : d (Fin.castSucc i) = d (Fin.succ i) := by
      calc
        d (Fin.castSucc i) = pointDegree (b (Fin.castSucc i) ≫ h (Fin.castSucc i)) :=
          hcurve (Fin.castSucc i)
        _ = pointDegree (a (Fin.succ i) ≫ h (Fin.succ i)) :=
          congrArg pointDegree (hmatch i)
        _ = d (Fin.succ i) := rfl
    have hfirst : ∀ i : Fin (r + 1),
        d (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = d i := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i hi => exact hi.trans (hedge i)
    have hstartClass : d (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = γ := by
      change pointDegree (a ⟨0, Nat.zero_lt_succ r⟩ ≫ h ⟨0, Nat.zero_lt_succ r⟩) =
        pointDegree s
      exact congrArg pointDegree hstart
    have hlastClass : d (Fin.last r) = pointDegree s' := by
      calc
        d (Fin.last r) = pointDegree (b (Fin.last r) ≫ h (Fin.last r)) :=
          hcurve (Fin.last r)
        _ = pointDegree s' := congrArg pointDegree hlast
    exact (hstartClass.symm.trans ((hfirst (Fin.last r)).trans hlastClass)).symm
  refine ⟨γ, ?_⟩
  change s.underlying ∈ Stack.markedMapDegreeLocus Y sY n S inferInstance ξ γ
  exact ⟨connectedComponent s.underlying, ⟨s.underlying, rfl⟩,
    mem_connectedComponent, fun s' hs' => hconst s' hs'⟩

end HodgeAtoms
