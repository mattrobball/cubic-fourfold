module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.glue_map_to_scheme_along_sieve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.glue_section_along_sieve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.pointed_prestable_family_of_sieve_pullbacks
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

/-!
# Gluing a stable map from a descended curve
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

variable {B0 Y1 : Scheme.{0}} (sY : Y1 ⟶ B0) (n : ℕ)

/-- The curve map of a restricted morphism lies over the curve map of the morphism. -/
private lemma stableMapPullMap_curve_fst {A B : Over B0} (a : B ⟶ A)
    {X X' : (stableMapSlicePseudofunctor sY n).obj ⟨op A⟩} (φ : X ⟶ X') :
    (((stableMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.map
          φ).hom.iso.hom.hom.curve.hom ≫
        pullback.fst X'.obj.of.obj.curve.toBase a.left =
      pullback.fst X.obj.of.obj.curve.toBase a.left ≫ φ.hom.iso.hom.hom.curve.hom := by
  change ((markedMapPull sY n a).map φ.hom).iso.hom.hom.curve.hom ≫ _ = _
  exact (congrArg (· ≫ pullback.fst X'.obj.of.obj.curve.toBase a.left)
    (MarkedMapPrestack.pull_map_curve a φ.hom)).trans (pullback.lift_fst _ _ _)

private lemma stableMapMapComp'_hom_curve {A B C : Over B0} (f : B ⟶ A) (g : C ⟶ B)
    (fg : C ⟶ A) (h : g ≫ f = fg) (X : (stableMapSlicePseudofunctor sY n).obj ⟨op A⟩) :
    (((stableMapSlicePseudofunctor sY n).mapComp' f.op.toLoc g.op.toLoc fg.op.toLoc
          (by rw [← h]; rfl)).hom.toNatTrans.app X).hom.iso.hom.hom.curve.hom ≫
        pullback.fst (pullback.snd X.obj.of.obj.curve.toBase f.left) g.left ≫
          pullback.fst X.obj.of.obj.curve.toBase f.left =
      pullback.fst X.obj.of.obj.curve.toBase fg.left := by
  subst h
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  change ((markedMapPullComp sY n f g).hom.app X.obj).iso.hom.hom.curve.hom ≫ _ = _
  exact (congrArg (· ≫ pullback.fst (pullback.snd X.obj.of.obj.curve.toBase f.left) g.left ≫
      pullback.fst X.obj.of.obj.curve.toBase f.left)
    (MarkedMapPrestack.pullComp_hom_curve f g X.obj)).trans
    (pullbackLeftPullbackSndIso_inv_fst _ _ _)

private lemma stableMapMapComp'_inv_curve {A B C : Over B0} (f : B ⟶ A) (g : C ⟶ B)
    (fg : C ⟶ A) (h : g ≫ f = fg) (X : (stableMapSlicePseudofunctor sY n).obj ⟨op A⟩) :
    (((stableMapSlicePseudofunctor sY n).mapComp' f.op.toLoc g.op.toLoc fg.op.toLoc
          (by rw [← h]; rfl)).inv.toNatTrans.app X).hom.iso.hom.hom.curve.hom ≫
        pullback.fst X.obj.of.obj.curve.toBase fg.left =
      pullback.fst (pullback.snd X.obj.of.obj.curve.toBase f.left) g.left ≫
        pullback.fst X.obj.of.obj.curve.toBase f.left := by
  subst h
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  change ((markedMapPullComp sY n f g).inv.app X.obj).iso.hom.hom.curve.hom ≫ _ = _
  exact (congrArg (· ≫ pullback.fst X.obj.of.obj.curve.toBase (g.left ≫ f.left))
    (MarkedMapPrestack.pullComp_inv_curve f g X.obj)).trans
    (pullbackLeftPullbackSndIso_hom_fst _ _ _)

/-- The curve maps of the descent isomorphisms of a restricted stable map lie over its curve. -/
private lemma stableMapToDescentData_hom_curve {S : Over B0} {ι : Type*} {X : ι → Over B0}
    (f : ∀ i, X i ⟶ S) (ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op S⟩)
    {V : Over B0} (q : V ⟶ S) (i₁ i₂ : ι) (g : V ⟶ X i₁) (h : V ⟶ X i₂)
    (hg : g ≫ f i₁ = q) (hh : h ≫ f i₂ = q) :
    ((((stableMapSlicePseudofunctor sY n).toDescentData f).obj ξ).hom q g h hg
          hh).hom.iso.hom.hom.curve.hom ≫
        pullback.fst (pullback.snd ξ.obj.of.obj.curve.toBase (f i₂).left) h.left ≫
          pullback.fst ξ.obj.of.obj.curve.toBase (f i₂).left =
      pullback.fst (pullback.snd ξ.obj.of.obj.curve.toBase (f i₁).left) g.left ≫
        pullback.fst ξ.obj.of.obj.curve.toBase (f i₁).left := by
  change ((((stableMapSlicePseudofunctor sY n).mapComp' (f i₁).op.toLoc g.op.toLoc q.op.toLoc
        (by rw [← hg]; rfl)).inv.toNatTrans.app ξ).hom.iso.hom.hom.curve.hom ≫
      (((stableMapSlicePseudofunctor sY n).mapComp' (f i₂).op.toLoc h.op.toLoc q.op.toLoc
        (by rw [← hh]; rfl)).hom.toNatTrans.app ξ).hom.iso.hom.hom.curve.hom) ≫ _ = _
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (stableMapMapComp'_hom_curve sY n (f i₂) h q hh ξ)).trans
    (stableMapMapComp'_inv_curve sY n (f i₁) g q hg ξ))

/-- A scheme over the base whose pullbacks along a covering sieve are the curves of a descent
datum of stable maps, compatibly with the transition maps, is the curve of a stable map over the
base which restricts to the descent datum. -/
@[blueprint "stable_map_descent_glue"]
theorem stableMapDescentGlue {S : Over B0} (R : Sieve S)
    (hR : R ∈ Scheme.fppfTopology.over B0 S)
    (D : (stableMapSlicePseudofunctor sY n).DescentData
      (fun i : R.arrows.category => i.obj.hom))
    {C : Scheme.{0}} (π : C ⟶ S.left)
    (A : ∀ i : R.arrows.category, (D.obj i).obj.of.obj.curve.total ⟶ C)
    (hsq : ∀ i, IsPullback (A i) (D.obj i).obj.of.obj.curve.toBase π i.obj.hom.left)
    (hA : ∀ {i j : R.arrows.category} (u : i ⟶ j),
      stableMapDescentCurveMap sY n D u ≫ A j = A i) :
    ∃ ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op S⟩,
      Nonempty (((stableMapSlicePseudofunctor sY n).toDescentData
          (fun i : R.arrows.category => i.obj.hom)).obj ξ ≅ D) ∧
        ∀ i : R.arrows.category, Nonempty
          (((stableMapSlicePseudofunctor sY n).map i.obj.hom.op.toLoc).toFunctor.obj ξ ≅
            D.obj i) := by
  have hR₀ : Sieve.overEquiv S R ∈ Scheme.fppfTopology S.left := by
    rwa [GrothendieckTopology.mem_over_iff] at hR
  set idx : (Sieve.overEquiv S R).arrows.category → R.arrows.category :=
    fun a => ⟨Over.mk (Over.homMk a.obj.hom rfl :
      Over.mk (a.obj.hom ≫ S.hom) ⟶ S),
      (Sieve.overEquiv_iff R a.obj.hom).mp a.property⟩ with idx_def
  have idxMap : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      ∃ u : idx a ⟶ idx b, u.hom.left.left = w.hom.left := by
    intro a b w
    have h₁ : w.hom.left ≫ b.obj.hom ≫ S.hom = a.obj.hom ≫ S.hom := by
      rw [← Category.assoc, Over.w w.hom]
    refine ⟨ObjectProperty.homMk (X := idx a) (Y := idx b)
      (Over.homMk (Over.homMk w.hom.left h₁ : (idx a).obj.left ⟶ (idx b).obj.left)
        (Over.OverMorphism.ext (Over.w w.hom))), rfl⟩
  have hcov : ∀ i : R.arrows.category, ∃ a : (Sieve.overEquiv S R).arrows.category,
      a.obj.hom = eqToHom rfl ≫ a.obj.hom ∧
        ∃ u : i ⟶ idx a, u.hom.left.left ≫ a.obj.hom = i.obj.hom.left := by
    intro i
    have h₀ : 𝟙 i.obj.left.left ≫ i.obj.left.hom = i.obj.hom.left ≫ S.hom := by
      rw [Category.id_comp, Over.w i.obj.hom]
    set e₀ : Over.mk (i.obj.hom.left ≫ S.hom) ⟶ i.obj.left :=
      Over.homMk (𝟙 _) h₀ with e₀_def
    have hmem : (Sieve.overEquiv S R).arrows i.obj.hom.left := by
      rw [Sieve.overEquiv_iff]
      have h := R.downward_closed i.property e₀
      have e : e₀ ≫ i.obj.hom = (Over.homMk i.obj.hom.left rfl :
          Over.mk (i.obj.hom.left ≫ S.hom) ⟶ S) :=
        Over.OverMorphism.ext (Category.id_comp _)
      rwa [e] at h
    set a : (Sieve.overEquiv S R).arrows.category := ⟨Over.mk i.obj.hom.left, hmem⟩ with a_def
    have h₁ : 𝟙 i.obj.left.left ≫ i.obj.hom.left ≫ S.hom = i.obj.left.hom := by
      rw [Category.id_comp, Over.w i.obj.hom]
    refine ⟨a, (Category.id_comp _).symm,
      ObjectProperty.homMk (X := i) (Y := idx a)
        (Over.homMk (Over.homMk (𝟙 _) h₁ : i.obj.left ⟶ (idx a).obj.left)
          (Over.OverMorphism.ext (Category.id_comp _))), Category.id_comp _⟩
  set ψ : ∀ a : (Sieve.overEquiv S R).arrows.category, pullback π a.obj.hom ⟶ Y1 :=
    fun a => (hsq (idx a)).isoPullback.inv ≫ (D.obj (idx a)).obj.of.obj.map ≫
      pullback.fst sY (idx a).obj.left.hom with ψ_def
  have hψ : ∀ {a b : (Sieve.overEquiv S R).arrows.category} (w : a ⟶ b),
      pullback.map π a.obj.hom π b.obj.hom (𝟙 C) w.hom.left (𝟙 S.left)
          (by simp) (by simp only [Category.comp_id, Over.w w.hom]) ≫ ψ b = ψ a := by
    intro a b w
    obtain ⟨u, hu⟩ := idxMap w
    have e : pullback.map π a.obj.hom π b.obj.hom (𝟙 C) w.hom.left (𝟙 S.left)
          (by simp) (by simp only [Category.comp_id, Over.w w.hom]) ≫
        (hsq (idx b)).isoPullback.inv =
        (hsq (idx a)).isoPullback.inv ≫ stableMapDescentCurveMap sY n D u := by
      apply (hsq (idx b)).hom_ext
      · rw [Category.assoc, Category.assoc, hA u]
        erw [(hsq (idx b)).isoPullback_inv_fst, (hsq (idx a)).isoPullback_inv_fst]
        exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      · rw [Category.assoc, Category.assoc,
          (stableMapDescentCurveMap_isPullback sY n D u).w, hu]
        erw [(hsq (idx b)).isoPullback_inv_snd, ← Category.assoc,
          (hsq (idx a)).isoPullback_inv_snd]
        exact pullback.lift_snd _ _ _
    simp only [ψ_def]
    rw [← Category.assoc, e, Category.assoc, stableMapDescentCurveMap_map]
  obtain ⟨ψ₀, hψ₀⟩ := glueMapToSchemeAlongSieve π (Sieve.overEquiv S R) hR₀ ψ hψ
  obtain ⟨σ, hσπ, hσ₀⟩ := glueSectionAlongSieve π (Sieve.overEquiv S R) hR₀
    (fun a k => (D.obj (idx a)).obj.of.obj.curve.marking k ≫ A (idx a))
    (fun {a b} w k => by
      obtain ⟨u, hu⟩ := idxMap w
      rw [← hA u, ← Category.assoc ((D.obj (idx a)).obj.of.obj.curve.marking k),
        stableMapDescentCurveMap_marking, hu, Category.assoc])
    (fun a k => by
      rw [Category.assoc, (hsq (idx a)).w,
        PointedPrestableFamily.marking_comp_toBase_assoc]
      rfl)
  have hAψ₀ : ∀ i : R.arrows.category,
      A i ≫ ψ₀ = (D.obj i).obj.of.obj.map ≫ pullback.fst sY i.obj.left.hom := by
    intro i
    obtain ⟨a, _, u, hu⟩ := hcov i
    have h₁ : A (idx a) ≫ ψ₀ =
        (D.obj (idx a)).obj.of.obj.map ≫ pullback.fst sY (idx a).obj.left.hom := by
      have h₂ : (hsq (idx a)).isoPullback.hom ≫ pullback.fst π a.obj.hom = A (idx a) :=
        (hsq (idx a)).isoPullback_hom_fst
      rw [← h₂, Category.assoc, hψ₀ a]
      exact Iso.hom_inv_id_assoc _ _
    rw [← hA u, Category.assoc, h₁, stableMapDescentCurveMap_map]
  have hσ : ∀ (i : R.arrows.category) (k : Fin n),
      (D.obj i).obj.of.obj.curve.marking k ≫ A i = i.obj.hom.left ≫ σ k := by
    intro i k
    obtain ⟨a, _, u, hu⟩ := hcov i
    rw [← hA u, ← Category.assoc, stableMapDescentCurveMap_marking, Category.assoc,
      ← hσ₀ a k, ← Category.assoc, hu]
  obtain ⟨hpre, hdisj, hsm, hgenus₀⟩ := pointedPrestableFamilyOfSievePullbacks R hR
    (fun i => (D.obj i).obj.of.obj.curve) A hsq σ hσ hσπ
    (fun i => (D.obj i).obj.of.property)
  haveI : PrestableFamily π := hpre
  have hψ₀Y : ψ₀ ≫ sY = π ≫ S.hom := by
    have hsS : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj B0) :=
      CategoryTheory.GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    have hR₁ : (Sieve.overEquiv S R).pullback π ∈ Scheme.fppfTopology C :=
      Scheme.fppfTopology.pullback_stable _ hR₀
    have hfY : ∀ a : (Sieve.overEquiv S R).arrows.category,
        ψ a ≫ sY = pullback.snd π a.obj.hom ≫ a.obj.hom ≫ S.hom := by
      intro a
      have h₁ : (D.obj (idx a)).obj.of.obj.map ≫
          pullback.snd sY (idx a).obj.left.hom = (D.obj (idx a)).obj.of.obj.curve.toBase :=
        (D.obj (idx a)).obj.of.obj.w
      have h₂ : (hsq (idx a)).isoPullback.inv ≫ (D.obj (idx a)).obj.of.obj.curve.toBase =
          pullback.snd π a.obj.hom := (hsq (idx a)).isoPullback_inv_snd
      simp only [ψ_def, Category.assoc, pullback.condition]
      rw [reassoc_of% h₁, reassoc_of% h₂]
      rfl
    apply (hsS _ hR₁).isSeparatedFor.ext
    intro W w hw
    change w ≫ (ψ₀ ≫ sY) = w ≫ (π ≫ S.hom)
    set a : (Sieve.overEquiv S R).arrows.category := ⟨Over.mk (w ≫ π), hw⟩ with a_def
    have hl : w ≫ π = 𝟙 W ≫ a.obj.hom := (Category.id_comp _).symm
    have h₁ : pullback.lift w (𝟙 W) hl ≫ pullback.fst π a.obj.hom = w :=
      pullback.lift_fst _ _ _
    have h₂ : pullback.lift w (𝟙 W) hl ≫ pullback.snd π a.obj.hom = 𝟙 W :=
      pullback.lift_snd _ _ _
    calc w ≫ (ψ₀ ≫ sY) = (pullback.lift w (𝟙 W) hl ≫ pullback.fst π a.obj.hom) ≫ ψ₀ ≫ sY := by
          rw [h₁]
      _ = pullback.lift w (𝟙 W) hl ≫ ψ a ≫ sY := by
          rw [Category.assoc, reassoc_of% (hψ₀ a)]
      _ = (pullback.lift w (𝟙 W) hl ≫ pullback.snd π a.obj.hom) ≫ a.obj.hom ≫ S.hom := by
          rw [hfY a, Category.assoc]
      _ = w ≫ (π ≫ S.hom) := by
          rw [h₂, Category.id_comp]
          exact Category.assoc _ _ _
  set ξcurve : PointedPrestableFamily S.left n :=
    { total := C, toBase := π,
      marking := σ, marking_comp_toBase := hσπ,
      pairwise_disjoint_range := hdisj,
      range_marking_subset_smoothLocus := hsm } with ξcurve_def
  set ξprest : PrestableMap (pullback.snd sY S.hom) n :=
    { curve := ξcurve,
      map := pullback.lift ψ₀ π hψ₀Y,
      w := pullback.lift_snd _ _ _ } with ξprest_def
  have hφprest : ∀ i : R.arrows.category,
      ∃ e : ((ξprest.pullback i.obj.hom.left).postcomp
        (pullback.map (pullback.snd sY S.hom) i.obj.hom.left sY
          (i.obj.left).hom (pullback.fst sY S.hom) (𝟙 _) S.hom
          pullback.condition.symm (by simp)) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))) ≅ (D.obj i).obj.of.obj,
        e.hom.curve.hom = (hsq i).isoPullback.inv := by
    intro i
    have ecurve : ∃ e : ((ξprest.pullback i.obj.hom.left).postcomp
        (pullback.map (pullback.snd sY S.hom) i.obj.hom.left sY
          (i.obj.left).hom (pullback.fst sY S.hom) (𝟙 _) S.hom
          pullback.condition.symm (by simp)) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).curve ≅ (D.obj i).obj.of.obj.curve,
        e.hom.hom = (hsq i).isoPullback.inv := by
      refine ⟨PointedPrestableFamily.isoMk (hsq i).isoPullback.symm
        (hsq i).isoPullback_inv_snd (fun k => ?_),
        PointedPrestableFamily.isoMk_hom_hom _ _ _⟩
      change (ξcurve.pullback i.obj.hom.left).marking k ≫ (hsq i).isoPullback.inv =
        (D.obj i).obj.of.obj.curve.marking k
      refine (Iso.comp_inv_eq (hsq i).isoPullback).mpr ?_
      apply pullback.hom_ext
      · rw [Category.assoc, (hsq i).isoPullback_hom_fst, hσ i k]
        exact ξcurve.pullback_marking_fst _ _
      · rw [Category.assoc, (hsq i).isoPullback_hom_snd,
          PointedPrestableFamily.marking_comp_toBase]
        exact (ξcurve.pullback i.obj.hom.left).marking_comp_toBase k
    obtain ⟨ecurve, he⟩ := ecurve
    have emap : ecurve.hom.hom ≫ (D.obj i).obj.of.obj.map =
        ((ξprest.pullback i.obj.hom.left).postcomp
          (pullback.map (pullback.snd sY S.hom) i.obj.hom.left sY
            (i.obj.left).hom (pullback.fst sY S.hom) (𝟙 _) S.hom
            pullback.condition.symm (by simp)) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).map := by
      refine (congrArg (fun t => t ≫ (D.obj i).obj.of.obj.map) he).trans ?_
      have hw : (D.obj i).obj.of.obj.map ≫ pullback.snd sY i.obj.left.hom =
          (D.obj i).obj.of.obj.curve.toBase := (D.obj i).obj.of.obj.w
      apply pullback.hom_ext
      · have h1 : pullback.map (pullback.snd sY S.hom) i.obj.hom.left sY (i.obj.left).hom
              (pullback.fst sY S.hom) (𝟙 _) S.hom pullback.condition.symm (by simp) ≫
              pullback.fst sY (i.obj.left).hom =
            pullback.fst (pullback.snd sY S.hom) i.obj.hom.left ≫ pullback.fst sY S.hom :=
          pullback.lift_fst _ _ _
        have h2 := ξprest.pullback_map_fst i.obj.hom.left
        have h3 : ξprest.map ≫ pullback.fst sY S.hom = ψ₀ := pullback.lift_fst _ _ _
        have hR := (Category.assoc (ξprest.pullback i.obj.hom.left).map _
            (pullback.fst sY (i.obj.left).hom)).trans ((congrArg (_ ≫ ·) h1).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ pullback.fst sY S.hom) h2).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h3)))))
        have hL := (Category.assoc (hsq i).isoPullback.inv (D.obj i).obj.of.obj.map
            (pullback.fst sY i.obj.left.hom)).trans
          ((congrArg (_ ≫ ·) (hAψ₀ i).symm).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ψ₀) (hsq i).isoPullback_inv_fst)))
        exact hL.trans hR.symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
          ((hsq i).isoPullback_inv_snd.trans ?_))
        exact (((ξprest.pullback i.obj.hom.left).postcomp
          (pullback.map (pullback.snd sY S.hom) i.obj.hom.left sY
            (i.obj.left).hom (pullback.fst sY S.hom) (𝟙 _) S.hom
            pullback.condition.symm (by simp))
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).w).symm
    exact ⟨PrestableMap.isoMk ecurve emap, by
      rw [PrestableMap.isoMk_hom_curve]
      exact he⟩
  choose eφ heφ using hφprest
  have hstable : ξprest.IsStableMap := by
    rw [PrestableMap.isStableMap_iff]
    intro K _ _ s
    have htop : (Sieve.overEquiv S R).pullback s = ⊤ :=
      Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed K _
        (Scheme.fppfTopology.pullback_stable s hR₀)
    have hs_mem : (Sieve.overEquiv S R).arrows s := by
      have h1 := (Sieve.id_mem_iff_eq_top).mpr htop
      simpa using h1
    set a₀ : (Sieve.overEquiv S R).arrows.category := ⟨Over.mk s, hs_mem⟩ with a₀_def
    set i₀ := idx a₀ with i₀_def
    have : UniversallyInjective
        (pullback.fst (pullback.snd sY (i₀.obj.left).hom) (𝟙 (Spec (.of K)))) := inferInstance
    have hm : pullback.map (pullback.snd sY S.hom) s sY (s ≫ S.hom) (pullback.fst sY S.hom)
          (𝟙 _) S.hom pullback.condition.symm (by simp) =
        (pullbackLeftPullbackSndIso sY S.hom s).hom := by
      apply pullback.hom_ext <;> simp [pullback.map]
    have : IsIso (pullback.map (pullback.snd sY S.hom) s sY (s ≫ S.hom) (pullback.fst sY S.hom)
        (𝟙 _) S.hom pullback.condition.symm (by simp)) := by
      rw [hm]
      infer_instance
    have hD : (D.obj i₀).obj.of.obj.IsStableFiber :=
      PrestableMap.IsStableFiber.of_iso ((D.obj i₀).obj.of.obj.pullbackIdIso)
        ((PrestableMap.isStableFiber_postcomp_iff _ _ _).mpr
          ((PrestableMap.isStableMap_iff _).mp (D.obj i₀).property K (𝟙 (Spec (.of K)))))
    have hpost : ((ξprest.pullback s).postcomp
        (pullback.map (pullback.snd sY S.hom) s sY (s ≫ S.hom)
          (pullback.fst sY S.hom) (𝟙 _) S.hom pullback.condition.symm (by simp))
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).IsStableFiber :=
      PrestableMap.IsStableFiber.of_iso (eφ i₀).symm hD
    exact (PrestableMap.isStableFiber_postcomp_iff _ _ ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).mp hpost
  set ξ : (stableMapSlicePseudofunctor sY n).obj ⟨op S⟩ :=
    ⟨⟨⟨ξprest, hgenus₀⟩⟩, hstable⟩ with ξ_def
  let hφ : ∀ i : R.arrows.category,
      ((stableMapSlicePseudofunctor sY n).map
        (i.obj.hom).op.toLoc).toFunctor.obj ξ ≅ D.obj i :=
    fun i => ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _ (eφ i)))
  have hφA : ∀ i : R.arrows.category,
      (hφ i).hom.hom.iso.hom.hom.curve.hom ≫ A i =
        pullback.fst π i.obj.hom.left := by
    intro i
    have h : (hφ i).hom.hom.iso.hom.hom.curve.hom = (hsq i).isoPullback.inv := heφ i
    rw [h]
    exact (hsq i).isoPullback_inv_fst
  refine ⟨ξ, ⟨Pseudofunctor.DescentData.isoMk hφ (fun V q i₁ i₂ g h hg hh => ?_)⟩,
    fun i => ⟨hφ i⟩⟩
  set lhs := ((stableMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.map (hφ i₁).hom ≫
    D.hom q g h hg hh with lhs_def
  set rhs := (((stableMapSlicePseudofunctor sY n).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).obj ξ).hom q g h hg hh ≫
    ((stableMapSlicePseudofunctor sY n).map h.op.toLoc).toFunctor.map (hφ i₂).hom with rhs_def
  change lhs = rhs
  have hsnd : lhs.hom.iso.hom.hom.curve.hom ≫
        pullback.snd (D.obj i₂).obj.of.obj.curve.toBase h.left =
      rhs.hom.iso.hom.hom.curve.hom ≫
        pullback.snd (D.obj i₂).obj.of.obj.curve.toBase h.left :=
    lhs.hom.iso.hom.hom.curve.hom_comp_toBase.trans
      rhs.hom.iso.hom.hom.curve.hom_comp_toBase.symm
  have hfst : lhs.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (D.obj i₂).obj.of.obj.curve.toBase h.left ≫ A i₂ =
      rhs.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (D.obj i₂).obj.of.obj.curve.toBase h.left ≫ A i₂ := by
    change ((((stableMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.map
            (hφ i₁).hom).hom.iso.hom.hom.curve.hom ≫
          (D.hom q g h hg hh).hom.iso.hom.hom.curve.hom) ≫ _ =
      (((((stableMapSlicePseudofunctor sY n).toDescentData
            (fun i : R.arrows.category => i.obj.hom)).obj ξ).hom q g h hg
              hh).hom.iso.hom.hom.curve.hom ≫
          (((stableMapSlicePseudofunctor sY n).map h.op.toLoc).toFunctor.map
            (hφ i₂).hom).hom.iso.hom.hom.curve.hom) ≫ _
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (stableMapDescentData_hom_cocone sY n D A hA q i₁ i₂ g h hg hh)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A i₁)
          (stableMapPullMap_curve_fst sY n g (hφ i₁).hom)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hφA i₁))))))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ A i₂) (stableMapPullMap_curve_fst sY n h (hφ i₂).hom)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hφA i₂)))))).trans
        (stableMapToDescentData_hom_curve sY n (fun i : R.arrows.category => i.obj.hom) ξ q
          i₁ i₂ g h hg hh))).symm
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  apply pullback.hom_ext
  · apply (hsq i₂).hom_ext
    · exact (Category.assoc _ _ _).trans (hfst.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.left) hsnd).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans
            (Category.assoc _ _ _).symm)))))
  · exact hsnd

end HodgeAtoms.HilbertGraph
