module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.CommonRefinement
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
import StacksFrontier.AlgebraicGeometry.Quot.ContractionUniquenessLocal
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

/-!
# The common refinement of two stable extensions of one generic marked map

Let `R` be a discrete valuation ring with fraction field `K`, and let `X`, `X'` be marked maps
over `Spec R` with an isomorphism `ι` of their restrictions to `Spec K`. The source curve of `X`
is a proper model (`TauCeti.Model`) of its generic fibre `C = X_K`; through the generic curve map
of `ι`, so is the source curve of `X'`, with the same generic curve `C`. Their common refinement
(`TauCeti.Model.commonRefinement`, the closure of the generic diagonal in `X ×_R X'`) carries:

* for each marking `i`, the extension over `R` of the `i`th generic marking, which maps to the
  `i`th marking of `X` and of `X'` under the two projections;
* a single map to `Y`: the two projections followed by the maps of `X` and `X'` to `Y` agree.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

noncomputable section

/-- A proper total space makes the model given by a pullback square proper. -/
instance isProper_modelOfIsPullback {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
    [Flat toBase] [LocallyOfFinitePresentation toBase] [QuasiCompact toBase] [QuasiSeparated toBase]
    [IsProper toBase] {j : C ⟶ X}
    (h : IsPullback j toK toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    (TauCeti.Model.ofIsPullback toBase h).IsProper := by
  rw [TauCeti.Model.IsProper, TauCeti.Model.ofIsPullback_toBase]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper _ toBase).mpr inferInstance

/-- The generic curve map of an isomorphism `ι` of the restrictions of two marked maps `X`, `X'`
to `Spec K`, followed by the projection to the source curve of `X'`, exhibits the generic fibre of
the source curve of `X` as the generic fibre of the source curve of `X'`. -/
theorem valuative_genericCurve_isPullback {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S) (X X' : MarkedMapObject sY sR n)
    (ι : (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj X ≅
        (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj X') :
    IsPullback
      (P := pullback X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (ι.hom.iso.hom.hom.curve.hom ≫
        pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (pullback.snd X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  let c : pullback X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶
      pullback X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    ι.hom.iso.hom.hom.curve.hom
  have hc : c ≫
      pullback.snd X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.snd X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    ι.hom.iso.hom.hom.curve.hom_comp_toBase
  let e : pullback X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅
      pullback X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    { hom := c
      inv := ι.hom.iso.inv.hom.curve.hom
      hom_inv_id := MarkedMapPrestack.curve_hom_inv ι.hom
      inv_hom_id := MarkedMapPrestack.curve_inv_hom ι.hom }
  change IsPullback
    (c ≫ pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (pullback.snd X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl hc
  rw [Category.assoc, pullback.condition, ← Category.assoc, hc]

/-- **The common refinement of two extensions of one generic marked map.** Let `X`, `X'` be
marked maps over `Spec R` and `ι` an isomorphism of their restrictions to `Spec K`. View the source
curve of `X` as a model of its generic fibre `C` through the generic-fibre square, and the source
curve of `X'` as a model of the same `C` through the generic curve map of `ι`. On their common
refinement, the extension of each generic marking maps to the corresponding markings of `X` and
`X'`, and the two projections followed by the maps of `X` and `X'` to `Y` agree. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.common_refinement"]
theorem valuative_commonRefinement_compat {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    [IsSeparated sY]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S) (X X' : MarkedMapObject sY sR n)
    (ι : (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj X ≅
        (markedMapPull sY n (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj X') :
    let M := TauCeti.Model.ofIsPullback (R := R) (K := K) X.of.obj.curve.toBase
      (IsPullback.of_hasPullback X.of.obj.curve.toBase
        (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    let N := TauCeti.Model.ofIsPullback (R := R) (K := K) X'.of.obj.curve.toBase
      (valuative_genericCurve_isPullback sY n R K sR X X' ι)
    let XK := (markedMapPull sY n
      (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj X
    (∀ i : Fin n,
      (M.commonRefinement N).extendSection (XK.of.obj.curve.marking i)
          (XK.of.obj.curve.marking_comp_toBase i) ≫
          (TauCeti.Model.commonRefinementFst M N).hom = X.of.obj.curve.marking i ∧
      (M.commonRefinement N).extendSection (XK.of.obj.curve.marking i)
          (XK.of.obj.curve.marking_comp_toBase i) ≫
          (TauCeti.Model.commonRefinementSnd M N).hom = X'.of.obj.curve.marking i) ∧
    (TauCeti.Model.commonRefinementFst M N).hom ≫ X.of.obj.map ≫ pullback.fst sY sR =
      (TauCeti.Model.commonRefinementSnd M N).hom ≫ X'.of.obj.map ≫ pullback.fst sY sR := by
  intro M N XK
  -- The generic curve map of `ι` and the generic markings, typed on the chosen fibre products.
  let c : pullback X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶
      pullback X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    ι.hom.iso.hom.hom.curve.hom
  let p : Fin n → (Spec (.of K) ⟶
      pullback X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    fun i => XK.of.obj.curve.marking i
  let p' : Fin n → (Spec (.of K) ⟶
      pullback X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
    fun i => ((markedMapPull sY n
      (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)).obj
          X').of.obj.curve.marking i
  have hpc : ∀ i, p i ≫ c = p' i := fun i => ι.hom.iso.hom.hom.curve.marking_comp_hom i
  have hpfst : ∀ i, p i ≫
      pullback.fst X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ X.of.obj.curve.marking i :=
    fun i => X.of.obj.curve.pullback_marking_fst _ i
  have hpfst' : ∀ i, p' i ≫
      pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ X'.of.obj.curve.marking i :=
    fun i => X'.of.obj.curve.pullback_marking_fst _ i
  have hpsec : ∀ i, p i ≫
      pullback.snd X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      𝟙 _ := fun i => XK.of.obj.curve.marking_comp_toBase i
  -- The generic-fibre inclusions of the two models.
  have hM : M.genericι =
      pullback.fst X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [TauCeti.Model.genericι_ofIsPullback]
    erw [eqToHom_refl, Category.comp_id]
  have hN : N.genericι = c ≫
      pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [TauCeti.Model.genericι_ofIsPullback]
    erw [eqToHom_refl, Category.comp_id]
  -- Each generic marking extends to the marking of `X`, resp. `X'`.
  have hmarkM : ∀ i : Fin n,
      M.extendSection (p i) (hpsec i) = X.of.obj.curve.marking i := by
    intro i
    refine (M.eq_extendSection _ _ _ (X.of.obj.curve.marking_comp_toBase i) ?_).symm
    rw [hM]
    exact (hpfst i).symm
  have hmarkN : ∀ i : Fin n,
      N.extendSection (p i) (hpsec i) = X'.of.obj.curve.marking i := by
    intro i
    refine (N.eq_extendSection _ _ _ (X'.of.obj.curve.marking_comp_toBase i) ?_).symm
    rw [hN]
    exact (hpfst' i).symm.trans
      ((congrArg (· ≫ pullback.fst X'.of.obj.curve.toBase
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (hpc i)).symm.trans
        (Category.assoc _ _ _))
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (TauCeti.Model.extendSection_hom (TauCeti.Model.commonRefinementFst M N)
      (p i) (hpsec i)).trans (hmarkM i)
  · exact (TauCeti.Model.extendSection_hom (TauCeti.Model.commonRefinementSnd M N)
      (p i) (hpsec i)).trans (hmarkN i)
  · -- The two maps to `Y` agree on the scheme-theoretically dense generic fibre.
    let f : (M.commonRefinement N).total ⟶ X.of.obj.curve.total :=
      (TauCeti.Model.commonRefinementFst M N).hom
    let g : (M.commonRefinement N).total ⟶ X'.of.obj.curve.total :=
      (TauCeti.Model.commonRefinementSnd M N).hom
    have hf : f ≫ X.of.obj.curve.toBase = (M.commonRefinement N).toBase :=
      (TauCeti.Model.commonRefinementFst M N).overBase
    have hg : g ≫ X'.of.obj.curve.toBase = (M.commonRefinement N).toBase :=
      (TauCeti.Model.commonRefinementSnd M N).overBase
    have hfK : (M.commonRefinement N).genericι ≫ f =
        pullback.fst X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      (TauCeti.Model.genericι_hom (TauCeti.Model.commonRefinementFst M N)).trans hM
    have hgK : (M.commonRefinement N).genericι ≫ g = c ≫
        pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      (TauCeti.Model.genericι_hom (TauCeti.Model.commonRefinementSnd M N)).trans hN
    -- The generic compatibility of `ι` with the maps to `Y`.
    have hYc : c ≫
        pullback.fst X'.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫
          X'.of.obj.map ≫ pullback.fst sY sR =
        pullback.fst X.of.obj.curve.toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫
          X.of.obj.map ≫ pullback.fst sY sR := by
      have h1 := MarkedMapPrestack.pull_map_fst
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR) X
      have h2 := MarkedMapPrestack.pull_map_fst
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR) X'
      have hH := congrArg (· ≫ pullback.fst sY
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)).hom)
        ι.hom.iso.hom.hom.hom_comp_map
      exact (congrArg (c ≫ ·) h2.symm).trans
        ((Category.assoc _ _ _).symm.trans (hH.trans h1))
    change f ≫ X.of.obj.map ≫ pullback.fst sY sR = g ≫ X'.of.obj.map ≫ pullback.fst sY sR
    refine Stacks.AlgebraicGeometry.eq_of_comp_eq_of_isSchemeTheoreticallyDominant sY ?_
      (M.commonRefinement N).genericι ?_
    · have hw : X.of.obj.map ≫ pullback.snd sY sR ≫ sR = X.of.obj.curve.toBase ≫ sR := by
        rw [← Category.assoc, X.of.obj.w]
      have hw' : X'.of.obj.map ≫ pullback.snd sY sR ≫ sR = X'.of.obj.curve.toBase ≫ sR := by
        rw [← Category.assoc, X'.of.obj.w]
      simp only [Category.assoc, pullback.condition, hw, hw']
      rw [← Category.assoc, hf, ← Category.assoc, hg]
    · rw [reassoc_of% hfK, reassoc_of% hgK]
      exact hYc.symm

end

end HodgeAtoms.Stack
