module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_degree_object_property
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.AlexandrovDiscrete
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Comma.Over

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- The degree-d full substack of stable maps is an fppf stack. -/
@[blueprint "stable_map_degree_substack_is_stack"]
theorem stableMapDegreeSubstackIsStack (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n : ℕ) (d : ℤ) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let deg := stableMapPolarizationDegreeProperty Y.over H n d
    let J := Scheme.fppfTopology.over (Spec (.of ℂ))
    ∃ hPull : deg.IsClosedUnderMapObj, letI := hPull; deg.fullsubcategory.IsStack J := by
  intro H deg J
  let F := stableMapSlicePseudofunctor Y.over.hom n
  -- The two fibres over the same field are isomorphic over that field.
  have degreeEq {C' C T' T : Scheme.{0}} {p' : C' ⟶ T'} {p : C ⟶ T}
      {f : C' ⟶ C} {a : T' ⟶ T} (sq : IsPullback f p' p a)
      {g' : C' ⟶ Y.over.left} {g : C ⟶ Y.over.left} (hg : f ≫ g = g')
      (K : Type) [Field K] (s : Spec (.of K) ⟶ T') :
      fiberEulerDegree p' g' H K s = fiberEulerDegree p g H K (s ≫ a) := by
    have hs := (IsPullback.of_hasPullback p' s).paste_horiz sq
    let _ : (pullback p' s).Over (Spec (.of K)) := ⟨pullback.snd p' s⟩
    let _ : (pullback p (s ≫ a)).Over (Spec (.of K)) := ⟨pullback.snd p (s ≫ a)⟩
    have he : hs.isoPullback.hom ≫ pullback.snd p (s ≫ a) = pullback.snd p' s :=
      hs.isoPullback_hom_snd
    have hcomp : hs.isoPullback.hom ≫ pullback.fst p (s ≫ a) ≫ g =
        pullback.fst p' s ≫ g' := by
      rw [hs.isoPullback_hom_fst_assoc, Category.assoc, hg]
    simp only [fiberEulerDegree, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
    rw [← hcomp, ← LineBundleClass.pullback_comp]
    exact LineBundleClass.eulerDegree_pullback_of_isIso (k := K) hs.isoPullback.hom he _
  have restrictDegree (T T' : Over (Spec (.of ℂ))) (a : T' ⟶ T)
      (ξ : F.obj ⟨op T⟩) (K : Type) [Field K] (s : Spec (.of K) ⟶ T'.left) :
      let v := ξ.obj.of.obj
      let v' := ((F.map a.op.toLoc).toFunctor.obj ξ).obj.of.obj
      fiberEulerDegree v'.curve.toBase (v'.map ≫ pullback.fst Y.over.hom T'.hom) H K s =
        fiberEulerDegree v.curve.toBase (v.map ≫ pullback.fst Y.over.hom T.hom) H K
          (s ≫ a.left) := by
    intro v v'
    refine degreeEq (IsPullback.of_hasPullback v.curve.toBase a.left) ?_ K s
    change _ = (((v.pullback a.left).map ≫ pullback.map
      (pullback.snd Y.over.hom T.hom) a.left Y.over.hom T'.hom
      (pullback.fst Y.over.hom T.hom) (𝟙 _) T.hom
      (by simp [pullback.condition]) (by simp)) ≫ pullback.fst Y.over.hom T'.hom)
    simp [Category.assoc]
    exact (Category.assoc _ _ _).symm
  have hPull : deg.IsClosedUnderMapObj := by
    constructor
    intro T T' ξ hξ a K _ _ s
    exact (restrictDegree T.as.unop T'.as.unop a.as.unop ξ K s).trans
      (hξ K (s ≫ a.as.unop.left))
  have : deg.IsClosedUnderIsomorphisms := by
    constructor
    intro T
    constructor
    intro ξ η e hξ K _ _ s
    let v := ξ.obj.of.obj
    let w := η.obj.of.obj
    let e' : w ≅ v := (ObjectProperty.ι _).mapIso e.inv.hom.iso
    have hcurve : IsPullback e'.hom.curve.hom w.curve.toBase v.curve.toBase (𝟙 _) :=
      IsPullback.of_horiz_isIso
        ⟨by simpa only [Category.comp_id] using e'.hom.curve.hom_comp_toBase⟩
    have hg : e'.hom.curve.hom ≫ v.map ≫ pullback.fst Y.over.hom T.as.unop.hom =
        w.map ≫ pullback.fst Y.over.hom T.as.unop.hom := by
      exact e'.hom.hom_comp_map_assoc _
    simpa only [Category.comp_id] using (degreeEq hcurve hg K s).trans (by
      simpa only [Category.comp_id] using hξ K s)
  have : F.IsStack J := stableMapSliceIsStack Y n
  have hGroupoid (T : (Over (Spec (.of ℂ)))ᵒᵖ) : IsGroupoid (F.obj ⟨T⟩) := by
    let P : ObjectProperty (MarkedMapObject Y.over.hom T.unop.hom n) :=
      (stableMapObjectProperty Y.over.hom n).prop ⟨T⟩
    change IsGroupoid P.FullSubcategory
    exact isGroupoid_of_reflects_iso P.ι
  refine ⟨hPull, ?_⟩
  apply (SmoothArtin.fullsubcategory_isStack_iff J hGroupoid deg).2
  intro T ξ R hR hξ K _ _ s
  -- Pull back the covering sieve to the geometric point, where it is maximal.
  let a : Over.mk (s ≫ T.hom) ⟶ T := Over.homMk s
  have hRa : R.pullback a ∈ J (Over.mk (s ≫ T.hom)) := J.pullback_stable a hR
  have hTop : Sieve.overEquiv _ (R.pullback a) = ⊤ :=
    Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed K _
      ((Scheme.fppfTopology.mem_over_iff _).1 hRa)
  have hTop' : R.pullback a = ⊤ := (Sieve.overEquiv _).injective (by simpa using hTop)
  have ha : R a := by
    have hId := Sieve.id_mem_iff_eq_top.mpr hTop'
    simpa using hId
  simpa only [a, Over.homMk_left, Category.id_comp] using
    (restrictDegree T _ a ξ K (𝟙 _)).symm.trans (hξ a ha K (𝟙 _))

end HodgeAtoms.HilbertGraph
