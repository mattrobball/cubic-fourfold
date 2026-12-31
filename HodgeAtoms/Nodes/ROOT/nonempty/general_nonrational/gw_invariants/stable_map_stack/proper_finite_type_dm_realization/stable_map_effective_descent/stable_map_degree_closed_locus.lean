module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.Comma.Over

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- The degree condition is cut out by a closed subset of the base. -/
@[blueprint "stable_map_degree_closed_locus"]
theorem stableMapDegreeClosedLocus (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n : ℕ) (d : ℤ) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let F := stableMapSlicePseudofunctor Y.over.hom n
    let deg := stableMapPolarizationDegreeProperty Y.over H n d
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj ⟨op S⟩),
      ∃ V : S.left.Opens, IsClosed (V : Set S.left) ∧
        ∀ (T : Over (Spec (.of ℂ))) (a : T ⟶ S),
          deg.prop ⟨op T⟩ ((F.map a.op.toLoc).toFunctor.obj ξ) ↔ Set.range a.left ⊆ V := by
  classical
  intro H F deg S ξ
  let C := ξ.obj.of.obj.curve
  let g := ξ.obj.of.obj.map ≫ Limits.pullback.fst Y.over.hom S.hom
  have hδ : ∃ δ : S.left → ℤ, IsLocallyConstant δ ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left)
        (x : Spec (.of K)),
        HilbertGraph.fiberEulerDegree C.toBase g H K s = δ (s x) := by
    exact HilbertGraph.fiberEulerDegree_locallyConstant C g H
  obtain ⟨δ, hδloc, hδ⟩ := hδ
  have hlevel_open : IsOpen {s : S.left | δ s = d} := by
    exact hδloc.isOpen_fiber d
  have hlevel_closed : IsClosed {s : S.left | δ s = d} := by
    exact isClosed_singleton.preimage hδloc.continuous
  let V : S.left.Opens := ⟨{s : S.left | δ s = d}, hlevel_open⟩
  refine ⟨V, hlevel_closed, ?_⟩
  intro T a
  let v := ((F.map a.op.toLoc).toFunctor.obj ξ).obj.of.obj
  have hbase (K : Type) [Field K] (s : Spec (.of K) ⟶ T.left) :
      fiberEulerDegree v.curve.toBase
        (v.map ≫ pullback.fst Y.over.hom T.hom) H K s =
        fiberEulerDegree C.toBase g H K (s ≫ a.left) := by
    have hg : v.map ≫ pullback.fst Y.over.hom T.hom =
        pullback.fst C.toBase a.left ≫ g := by
      let u : PrestableMap (pullback.snd Y.over.hom S.hom) n := ξ.obj.of.obj
      let m := pullback.map (pullback.snd Y.over.hom S.hom) a.left Y.over.hom T.hom
        (pullback.fst Y.over.hom S.hom) (𝟙 _) S.hom (by simp [pullback.condition]) (by simp)
      have hm : m ≫ pullback.fst Y.over.hom T.hom =
          pullback.fst (pullback.snd Y.over.hom S.hom) a.left ≫
            pullback.fst Y.over.hom S.hom :=
        pullback.lift_fst _ _ _
      change ((u.pullback a.left).map ≫ m) ≫ pullback.fst Y.over.hom T.hom =
        pullback.fst u.curve.toBase a.left ≫ u.map ≫ pullback.fst Y.over.hom S.hom
      simp only [Category.assoc, hm, PrestableMap.pullback_map_fst_assoc]
      exact Category.assoc _ _ _
    have hfiber :
        fiberEulerDegree (pullback.snd C.toBase a.left) (pullback.fst C.toBase a.left ≫ g) H K s =
          fiberEulerDegree C.toBase g H K (s ≫ a.left) := by
      let p := C.toBase
      let q := pullback.snd p a.left
      let e := pullbackLeftPullbackSndIso p a.left s
      let f₁ := pullback.fst q s ≫ pullback.fst p a.left ≫ g
      let f₂ := pullback.fst p (s ≫ a.left) ≫ g
      have hcomp : e.hom ≫ f₂ = f₁ := by
        simp only [e, f₁, f₂, q, pullbackLeftPullbackSndIso_hom_fst_assoc]
      let : (pullback q s).Over (Spec (.of K)) := ⟨pullback.snd q s⟩
      let : (pullback p (s ≫ a.left)).Over (Spec (.of K)) :=
        ⟨pullback.snd p (s ≫ a.left)⟩
      have he : e.hom ≫ pullback.snd p (s ≫ a.left) = pullback.snd q s :=
        pullbackLeftPullbackSndIso_hom_snd p a.left s
      have hdegree :
          LineBundleClass.eulerDegree K (LineBundleClass.pullback f₁ (LineBundleClass.mk H)) =
            LineBundleClass.eulerDegree K (LineBundleClass.pullback f₂ (LineBundleClass.mk H)) := by
        rw [← hcomp, ← LineBundleClass.pullback_comp]
        exact LineBundleClass.eulerDegree_pullback_of_isIso (k := K) e.hom he _
      change ((InvertibleSheaf.pullback f₁).obj H).eulerDegree K =
        ((InvertibleSheaf.pullback f₂).obj H).eulerDegree K
      simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] using hdegree
    calc
      _ = fiberEulerDegree v.curve.toBase (pullback.fst C.toBase a.left ≫ g) H K s :=
        congrArg (fun f => fiberEulerDegree v.curve.toBase f H K s) hg
      _ = _ := hfiber
  change (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
    fiberEulerDegree v.curve.toBase (v.map ≫ pullback.fst Y.over.hom T.hom) H K s = d) ↔
      Set.range a.left ⊆ V
  constructor
  · intro h y hy
    rcases hy with ⟨t, rfl⟩
    let K := AlgebraicClosure (T.left.residueField t)
    let s := T.left.fromSpecAlgebraicClosure t
    let x : Spec (.of K) := Classical.choice (inferInstance : Nonempty (Spec (.of K)))
    have ht := (hbase K s).symm.trans (h K s)
    change δ (a.left t) = d
    rw [← Scheme.fromSpecAlgebraicClosure_apply T.left t x]
    exact (hδ K (s ≫ a.left) x).symm.trans ht
  · intro h K _ _ s
    let x : Spec (.of K) := Classical.choice (inferInstance : Nonempty (Spec (.of K)))
    rw [hbase K s, hδ K (s ≫ a.left) x]
    exact h ⟨s x, rfl⟩

end HodgeAtoms.HilbertGraph
