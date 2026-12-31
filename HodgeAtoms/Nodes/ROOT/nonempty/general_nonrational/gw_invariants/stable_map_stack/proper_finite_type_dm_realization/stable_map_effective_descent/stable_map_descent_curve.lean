module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.polarized_family_fppf_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_relatively_ample
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible

/-!
# The descended curve of a descent datum of stable maps
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

private lemma stableMapPolarizationPullbackIso_congr {S T Y : Scheme.{0}} {n : ℕ}
    (C : PointedPrestableFamily S n) (C' : PointedPrestableFamily T n) {g : T ⟶ S}
    {k k' : C'.total ⟶ C.total} (e : k = k') (sq : IsPullback k C'.toBase C.toBase g)
    (sq' : IsPullback k' C'.toBase C.toBase g)
    (hmark : ∀ i, C'.marking i ≫ k = g ≫ C.marking i)
    (hmark' : ∀ i, C'.marking i ≫ k' = g ≫ C.marking i)
    {f : C.total ⟶ Y} {f' : C'.total ⟶ Y} (hf : k ≫ f = f') (hf' : k' ≫ f = f')
    (H : InvertibleSheaf Y) :
    stableMapPolarizationPullbackIso C C' sq hmark hf H =
      eqToIso (by rw [e]) ≪≫ stableMapPolarizationPullbackIso C C' sq' hmark' hf' H := by
  subst e
  simp

/-- The curves of a descent datum of stable maps over an fppf covering sieve descend to a scheme
over the base, when the target carries an invertible sheaf that is very ample on geometric
fibres. -/
@[blueprint "stable_map_descent_curve"]
theorem stableMapDescentCurve {B0 Y1 : Scheme.{0}} (sY : Y1 ⟶ B0) (n : ℕ)
    (H : InvertibleSheaf Y1)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B0),
      @HodgeAtoms.IsVeryAmple K _ (pullback sY s) ⟨pullback.snd sY s⟩
        ((InvertibleSheaf.pullback (pullback.fst sY s)).obj H))
    {S : Over B0} (R : Sieve S) (hR : R ∈ Scheme.fppfTopology.over B0 S)
    (D : (stableMapSlicePseudofunctor sY n).DescentData
      (fun i : R.arrows.category => i.obj.hom)) :
    ∃ (C : Scheme.{0}) (π : C ⟶ S.left)
      (A : ∀ i : R.arrows.category, (D.obj i).obj.of.obj.curve.total ⟶ C),
      (∀ i, IsPullback (A i) (D.obj i).obj.of.obj.curve.toBase π i.obj.hom.left) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j),
          stableMapDescentCurveMap sY n D u ≫ A j = A i := by
  have hR₀ : Sieve.overEquiv S R ∈ Scheme.fppfTopology S.left := by
    rwa [GrothendieckTopology.mem_over_iff] at hR
  set idx : (Sieve.overEquiv S R).arrows.category → R.arrows.category :=
    fun a => ⟨Over.mk (Over.homMk a.obj.hom rfl :
      Over.mk (a.obj.hom ≫ S.hom) ⟶ S),
      (Sieve.overEquiv_iff R a.obj.hom).mp a.property⟩ with idx_def
  have h₁ : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      w.hom.left ≫ b.obj.hom ≫ S.hom = a.obj.hom ≫ S.hom := by
    intro a b w
    rw [← Category.assoc, Over.w w.hom]
  let idxMap : ∀ {a b : (Sieve.overEquiv S R).arrows.category}, (a ⟶ b) → (idx a ⟶ idx b) :=
    fun {a b} w => ObjectProperty.homMk (X := idx a) (Y := idx b)
      (Over.homMk (Over.homMk w.hom.left (h₁ w) : (idx a).obj.left ⟶ (idx b).obj.left)
        (Over.OverMorphism.ext (Over.w w.hom)))
  have idxMap_left : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      (idxMap w).hom.left.left = w.hom.left := fun _ => rfl
  have idxMap_comp : ∀ {a b d : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b)
      (w' : b ⟶ d), idxMap (w ≫ w') = idxMap w ≫ idxMap w' := by
    intro a b d w w'
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply Over.OverMorphism.ext
    rfl
  have hinv : ∀ a : (Sieve.overEquiv S R).arrows.category,
      Stacks.Ample.IsInvertibleModule (D.obj (idx a)).obj.of.obj.curve.total
        (stableMapPolarization (D.obj (idx a)).obj.of.obj.curve
          ((D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom) H).obj :=
    fun a => HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  have hpol := fun a : (Sieve.overEquiv S R).arrows.category =>
    haveI := hinv a
    stableMapPolarizationRelativelyAmple sY (idx a).obj.left.hom (D.obj (idx a)).obj.of.obj H
      hH (D.obj (idx a)).obj.of.property (D.obj (idx a)).property
  let c : ∀ {a b : (Sieve.overEquiv S R).arrows.category}, (a ⟶ b) →
      ((D.obj (idx a)).obj.of.obj.curve.total ⟶ (D.obj (idx b)).obj.of.obj.curve.total) :=
    fun w => stableMapDescentCurveMap sY n D (idxMap w)
  have sq : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      IsPullback (c w) (D.obj (idx a)).obj.of.obj.curve.toBase
        (D.obj (idx b)).obj.of.obj.curve.toBase w.hom.left :=
    fun w => stableMapDescentCurveMap_isPullback sY n D (idxMap w)
  have hmark : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b) (k : Fin n),
      (D.obj (idx a)).obj.of.obj.curve.marking k ≫ c w =
        w.hom.left ≫ (D.obj (idx b)).obj.of.obj.curve.marking k :=
    fun w k => stableMapDescentCurveMap_marking sY n D (idxMap w) k
  have hmap : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      c w ≫ ((D.obj (idx b)).obj.of.obj.map ≫ pullback.fst sY (idx b).obj.left.hom) =
        (D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom :=
    fun w => stableMapDescentCurveMap_map sY n D (idxMap w)
  have c_comp : ∀ {a b d : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b) (w' : b ⟶ d),
      c (w ≫ w') = c w ≫ c w' := by
    intro a b d w w'
    simp only [c, idxMap_comp, stableMapDescentCurveMap_comp]
  let epsIso : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      (InvertibleSheaf.pullback (c w)).obj
          (stableMapPolarization (D.obj (idx b)).obj.of.obj.curve
            ((D.obj (idx b)).obj.of.obj.map ≫ pullback.fst sY (idx b).obj.left.hom) H) ≅
        stableMapPolarization (D.obj (idx a)).obj.of.obj.curve
          ((D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom) H :=
    fun w => stableMapPolarizationPullbackIso _ _ (sq w) (hmark w) (hmap w) H
  obtain ⟨C, π, a, hsq, ha⟩ := polarizedFamilyFppfDescent (Sieve.overEquiv S R) hR₀
    (fun a => (D.obj (idx a)).obj.of.obj.curve.total)
    (fun a => (D.obj (idx a)).obj.of.obj.curve.toBase)
    (fun a => stableMapPolarization (D.obj (idx a)).obj.of.obj.curve
      ((D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom) H)
    (hL := fun a => (hpol a).1) (hvan := fun a => (hpol a).2) c sq c_comp epsIso
    (fun {a b d} w w' => by
      have hm : ∀ k, (D.obj (idx a)).obj.of.obj.curve.marking k ≫ (c w ≫ c w') =
          (w.hom.left ≫ w'.hom.left) ≫ (D.obj (idx d)).obj.of.obj.curve.marking k := by
        intro k
        rw [← Category.assoc, hmark, Category.assoc, hmark, Category.assoc]
      have hf : (c w ≫ c w') ≫
            ((D.obj (idx d)).obj.of.obj.map ≫ pullback.fst sY (idx d).obj.left.hom) =
          (D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom := by
        rw [Category.assoc, hmap, hmap]
      exact (stableMapPolarizationPullbackIso_congr _ _ (c_comp w w') (sq (w ≫ w'))
        ((sq w).paste_horiz (sq w')) (hmark (w ≫ w')) hm (hmap (w ≫ w')) hf H).trans
        (congrArg _ (stableMapPolarizationPullbackIso_comp _ _ _ (sq w') (hmark w') (hmap w')
          (sq w) (hmark w) (hmap w) H)))
  have hmem : ∀ i : R.arrows.category, (Sieve.overEquiv S R).arrows i.obj.hom.left := by
    intro i
    have h₀ : 𝟙 i.obj.left.left ≫ i.obj.left.hom = i.obj.hom.left ≫ S.hom := by
      rw [Category.id_comp, Over.w i.obj.hom]
    set e₀ : Over.mk (i.obj.hom.left ≫ S.hom) ⟶ i.obj.left :=
      Over.homMk (𝟙 _) h₀ with e₀_def
    rw [Sieve.overEquiv_iff]
    have h := R.downward_closed i.property e₀
    have e : e₀ ≫ i.obj.hom = (Over.homMk i.obj.hom.left rfl :
        Over.mk (i.obj.hom.left ≫ S.hom) ⟶ S) :=
      Over.OverMorphism.ext (Category.id_comp _)
    rwa [e] at h
  let jdx : R.arrows.category → (Sieve.overEquiv S R).arrows.category :=
    fun i => ⟨Over.mk i.obj.hom.left, hmem i⟩
  have h₂ : ∀ i : R.arrows.category,
      𝟙 i.obj.left.left ≫ i.obj.hom.left ≫ S.hom = i.obj.left.hom := by
    intro i
    rw [Category.id_comp, Over.w i.obj.hom]
  let e : ∀ i : R.arrows.category, i ⟶ idx (jdx i) := fun i =>
    ObjectProperty.homMk (X := i) (Y := idx (jdx i))
      (Over.homMk (Over.homMk (𝟙 _) (h₂ i) : i.obj.left ⟶ (idx (jdx i)).obj.left)
        (Over.OverMorphism.ext (Category.id_comp _)))
  refine ⟨C, π, fun i => stableMapDescentCurveMap sY n D (e i) ≫ a (jdx i),
    fun i => ?_, fun {i j} u => ?_⟩
  · have h := (stableMapDescentCurveMap_isPullback sY n D (e i)).paste_horiz (hsq (jdx i))
    have h' : (e i).hom.left.left ≫ (jdx i).obj.hom = i.obj.hom.left := Category.id_comp _
    rwa [h'] at h
  · have h₃ : u.hom.left.left ≫ j.obj.hom.left = i.obj.hom.left := by
      rw [← Over.comp_left, Over.w u.hom]
    let w : jdx i ⟶ jdx j := ObjectProperty.homMk (X := jdx i) (Y := jdx j)
      (Over.homMk u.hom.left.left h₃)
    have hn : u ≫ e j = e i ≫ idxMap w := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      apply Over.OverMorphism.ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    rw [← Category.assoc, ← stableMapDescentCurveMap_comp, hn, stableMapDescentCurveMap_comp,
      Category.assoc]
    exact congrArg _ (ha w)

end HodgeAtoms.HilbertGraph
