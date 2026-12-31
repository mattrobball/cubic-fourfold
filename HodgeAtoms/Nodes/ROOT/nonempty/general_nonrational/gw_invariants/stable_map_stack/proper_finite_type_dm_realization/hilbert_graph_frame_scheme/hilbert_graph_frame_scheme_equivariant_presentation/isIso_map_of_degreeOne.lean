module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.degree_one_fiber_map_is_iso
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.IsomorphismOnFibre
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- A genus-zero unmarked stable prestable map of fibrewise `O(1)`-degree `1` into a scheme
over `C` isomorphic to the projective line has isomorphism as its map: every geometric fibre
map is an isomorphism by `degreeOneFiberMapIsIso`, the isomorphism descends to each residue-field
fibre, and a map of proper `S`-schemes with flat source that is an isomorphism on every fibre is
an isomorphism. -/
@[blueprint "isIso_map_of_degreeOne"]
theorem isIso_map_of_degreeOne (N : ℕ) (V : Over (Spec (CommRingCat.of ℂ)))
    (i : V ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] (hi : IsIso i) (hN : N = 1)
    (S : Over (Spec (CommRingCat.of ℂ))) [IsNoetherian S.left]
    (f : TauCeti.AlgebraicGeometry.PrestableMap (pullback.snd V.hom S.hom) 0)
    (hGenusZero : Stack.GenusZero f.curve.toBase)
    (hStab : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap f)
    (hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S.left),
      HilbertGraph.fiberEulerDegree f.curve.toBase (f.map ≫ pullback.fst V.hom S.hom)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 N).2) K s = 1) :
    IsIso f.map := by
  have : IsIso i.left := Functor.map_isIso (Over.forget _) i
  have : IsProper V.hom := by
    have h : IsProper (i.left ≫ (standardProjectiveO1 N).1.hom) := by
      subst hN
      have hP1 : IsProper (standardProjectiveO1 1).1.hom := by
        let : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ) :=
          MvPolynomial.gradedAlgebra
        change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ))
        rw [Proj.toSpecCoeff_def]
        exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 1 ℂ))
      infer_instance
    rwa [Over.w i] at h
  have := f.curve.prestableFamily
  have : IsProper (pullback.snd V.hom S.hom) := inferInstance
  have : IsProper f.curve.toBase := inferInstance
  have : Flat f.curve.toBase := inferInstance
  let X : Over S.left := Over.mk f.curve.toBase
  let Y : Over S.left := Over.mk (pullback.snd V.hom S.hom)
  let p : X ⟶ Y := Over.homMk f.map f.w
  have : IsProper X.hom := inferInstanceAs (IsProper f.curve.toBase)
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd V.hom S.hom))
  have : Flat X.hom := inferInstanceAs (Flat f.curve.toBase)
  have hfib : ∀ s : S.left, ∃ U : S.left.Opens, s ∈ U ∧ IsIso ((Over.pullback U.ι).map p).left := by
    intro s
    have : IsIso ((Over.pullback (S.left.fromSpecResidueField s)).map p).left := by
      let κ := S.left.residueField s
      let Ω := AlgebraicClosure κ
      let e : Spec (CommRingCat.of Ω) ⟶ Spec κ :=
        Spec.map (CommRingCat.ofHom (algebraMap κ Ω))
      let j := S.left.fromSpecResidueField s
      have hiso := degreeOneFiberMapIsIso N V i hi hN S f hGenusZero hStab Ω (e ≫ j)
        (hdeg Ω (e ≫ j))
      let πY : pullback (pullback.snd V.hom S.hom) (e ≫ j) ⟶
          pullback (pullback.snd V.hom S.hom) j :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e)
          (by rw [Category.assoc, pullback.condition])
      let πX : pullback f.curve.toBase (e ≫ j) ⟶ pullback f.curve.toBase j :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e)
          (by rw [Category.assoc, pullback.condition])
      have hY : IsPullback πY (pullback.snd (pullback.snd V.hom S.hom) (e ≫ j))
          (pullback.snd (pullback.snd V.hom S.hom) j) e := by
        refine IsPullback.of_right (h₁₂ := pullback.fst (pullback.snd V.hom S.hom) j)
          (v₁₃ := pullback.snd V.hom S.hom) (h₂₂ := j) ?_ (pullback.lift_snd _ _ _)
          (IsPullback.of_hasPullback _ _)
        rw [show πY ≫ pullback.fst (pullback.snd V.hom S.hom) j =
          pullback.fst (pullback.snd V.hom S.hom) (e ≫ j) from pullback.lift_fst _ _ _]
        exact IsPullback.of_hasPullback _ _
      have hX : IsPullback πX (pullback.snd f.curve.toBase (e ≫ j))
          (pullback.snd f.curve.toBase j) e := by
        refine IsPullback.of_right (h₁₂ := pullback.fst f.curve.toBase j)
          (v₁₃ := f.curve.toBase) (h₂₂ := j) ?_ (pullback.lift_snd _ _ _)
          (IsPullback.of_hasPullback _ _)
        rw [show πX ≫ pullback.fst f.curve.toBase j =
          pullback.fst f.curve.toBase (e ≫ j) from pullback.lift_fst _ _ _]
        exact IsPullback.of_hasPullback _ _
      have hmapsnd : (f.pullback (e ≫ j)).map ≫ pullback.snd (pullback.snd V.hom S.hom) (e ≫ j) =
          pullback.snd f.curve.toBase (e ≫ j) :=
        (f.pullback (e ≫ j)).w
      have hm1 : ((Over.pullback j).map p).left ≫ pullback.fst (pullback.snd V.hom S.hom) j =
          pullback.fst f.curve.toBase j ≫ f.map := pullback.lift_fst _ _ _
      have hsnd : ((Over.pullback j).map p).left ≫ pullback.snd (pullback.snd V.hom S.hom) j =
          pullback.snd f.curve.toBase j := pullback.lift_snd _ _ _
      have hcomm : (f.pullback (e ≫ j)).map ≫ πY = πX ≫ ((Over.pullback j).map p).left := by
        apply pullback.hom_ext
        · refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (πX ≫ ·) hm1).symm
          exact (congrArg ((f.pullback (e ≫ j)).map ≫ ·) (pullback.lift_fst _ _ _)).trans
            ((TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst f (e ≫ j)).trans
              (pullback.lift_fst_assoc _ _ _ f.map).symm)
        · refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine Eq.trans ?_ (congrArg (πX ≫ ·) hsnd).symm
          exact (congrArg ((f.pullback (e ≫ j)).map ≫ ·) (pullback.lift_snd _ _ _)).trans
            (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) hmapsnd)).trans
              (pullback.lift_snd _ _ _).symm)
      have hsq : IsPullback (f.pullback (e ≫ j)).map πX πY ((Over.pullback j).map p).left := by
        refine IsPullback.of_right (h₁₂ := pullback.snd (pullback.snd V.hom S.hom) (e ≫ j))
          (v₁₃ := e) (h₂₂ := pullback.snd (pullback.snd V.hom S.hom) j) ?_ hcomm hY.flip
        rw [hmapsnd, hsnd]
        exact hX.flip
      have he1 : Surjective e := by
        refine ⟨fun x => ?_⟩
        have : Subsingleton (Spec κ) := inferInstanceAs (Subsingleton (PrimeSpectrum κ))
        have : Nonempty (Spec (CommRingCat.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
        exact ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩
      have he2 : Flat e :=
        (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
          (RingHom.flat_algebraMap_iff.mpr inferInstance)
      have he3 : QuasiCompact e := inferInstance
      have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) πY :=
        ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) hY.flip he1,
          MorphismProperty.of_isPullback (P := @Flat) hY.flip he2⟩,
          MorphismProperty.of_isPullback (P := @QuasiCompact) hY.flip he3⟩
      have := AlgebraicGeometry.descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact
      exact MorphismProperty.of_isPullback_of_descendsAlong
        (P := MorphismProperty.isomorphisms Scheme)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq hπ hiso
    exact Stacks.AlgebraicGeometry.exists_isIso_baseChange_of_isIso_fiber p s
  choose U hsU hU using hfib
  have hsq : ∀ s : S.left, IsPullback (pullback.fst X.hom (U s).ι) ((Over.pullback (U s).ι).map p).left
      f.map (pullback.fst Y.hom (U s).ι) := by
    intro s
    have h1 : ((Over.pullback (U s).ι).map p).left ≫ pullback.snd Y.hom (U s).ι =
        pullback.snd X.hom (U s).ι := by
      simp [p, X, Y]
    refine IsPullback.of_bot (h₂₁ := pullback.fst Y.hom (U s).ι) (v₂₁ := pullback.snd Y.hom (U s).ι)
      (v₂₂ := Y.hom) ?_ ?_ (IsPullback.of_hasPullback _ _)
    · rw [h1, show f.map ≫ Y.hom = X.hom from f.w]
      exact IsPullback.of_hasPullback _ _
    · simp [p, X]
  refine Stacks.AlgebraicGeometry.ProjBaseChange.isIso_of_isPullback_cover f.map
    (fun s : S.left => (pullback.snd V.hom S.hom) ⁻¹ᵁ U s) ?_
    (fun s => pullback Y.hom (U s).ι) (fun s => pullback.fst Y.hom (U s).ι)
    (fun s => inferInstance) (fun s => ?_) (fun s => pullback X.hom (U s).ι)
    (fun s => pullback.fst X.hom (U s).ι) (fun s => ((Over.pullback (U s).ι).map p).left)
    hsq hU
  · refine top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨(pullback.snd V.hom S.hom) y, ?_⟩
    exact hsU _
  · rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    rfl

end HodgeAtoms
