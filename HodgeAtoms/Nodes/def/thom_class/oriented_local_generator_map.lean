module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDimChart
import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_map_ulift
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_map_orientation

@[expose] public section

noncomputable section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

/-! ### Private helpers for the naturality proof of `orientedLocalGenerator_map` -/

section Helpers

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- Naturality of the dual local cohomology class, in the finrank degree of the model
space: a map of pairs carrying one local orientation to the other pulls the dual class of
the target orientation back to the dual class of the source orientation. -/
private theorem cohomologyClass_map_gen
    {V W : Type} [TopologicalSpace V] [T1Space V] [Zero V]
    [TopologicalSpace W] [T1Space W] [Zero W]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (o : LocalOrientation V 0 (finrank ℝ E)) (o' : LocalOrientation W 0 (finrank ℝ E))
    (χ : OpenPartialHomeomorph V E) (ψ : OpenPartialHomeomorph W E)
    (hx : (0 : V) ∈ χ.source) (hy : (0 : W) ∈ ψ.source)
    (f : TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V)) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of W)))
    (hf : (TopPair.singularHomologyMap f BU (finrank ℝ E)).hom o.val = o'.val) :
    o.cohomologyClass χ hx =
      @TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ BU ℤ _
        Linear.preadditiveIntLinear BU _ _ f (finrank ℝ E) (o'.cohomologyClass ψ hy) :=
  (TauCeti.LocalOrientation.singularCohomologyMap_cohomologyClass o χ hx o' ψ hy f hf).symm

/-- The key Eq.rec-form naturality step: after casting along
`finrank ℝ (EuclideanSpace ℝ (Fin d)) = n`, the generator in degree `n` read through
`φ.trans L` is the pull-back of the generator read through `L`, whenever `o` is the
transport of `o'` along `φ.complZeroPairIso.symm`. -/
private theorem orientedLocalGenerator_map_key
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (n : ℕ) (hn : finrank ℝ (EuclideanSpace ℝ (Fin d)) = n)
    (o : LocalOrientation V 0 n) (o' : LocalOrientation W 0 n)
    (hoo : o = o'.map φ.complZeroPairIso.symm) :
    (Eq.rec (motive := fun m _ => LocalOrientation V 0 m →
        (TopPair.ofSubset (X := TopCat.of V) (({0}ᶜ : Set V))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m)
      (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
        (o.cohomologyClass (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
          (Set.mem_univ 0)))
      hn) o =
    TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ) φ.complZeroPairIso.hom n
      ((Eq.rec (motive := fun m _ => LocalOrientation W 0 m →
          (TopPair.ofSubset (X := TopCat.of W) (({0}ᶜ : Set W))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m)
        (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
          (o.cohomologyClass L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
        hn) o') := by
  cases hn
  -- now `n = finrank ℝ (EuclideanSpace ℝ (Fin d))`
  -- the homology condition for the cohomology-class naturality
  have hf : (TopPair.singularHomologyMap φ.complZeroPairIso.hom BU
      (finrank ℝ (EuclideanSpace ℝ (Fin d)))).hom o.val = o'.val := by
    have hcomp : φ.complZeroPairIso.symm.hom ≫ φ.complZeroPairIso.hom = 𝟙 _ := by
      rw [Iso.symm_hom]
      exact Iso.inv_hom_id _
    have h1 : o.val = (TopPair.singularHomologyMap φ.complZeroPairIso.symm.hom BU
        (finrank ℝ (EuclideanSpace ℝ (Fin d)))).hom o'.val := by
      rw [hoo]
      exact LocalOrientation.coe_map _ _
    calc (TopPair.singularHomologyMap φ.complZeroPairIso.hom BU
            (finrank ℝ (EuclideanSpace ℝ (Fin d)))).hom o.val
        = ((TopPair.singularHomologyMap φ.complZeroPairIso.symm.hom BU
              (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≫
            TopPair.singularHomologyMap φ.complZeroPairIso.hom BU
              (finrank ℝ (EuclideanSpace ℝ (Fin d)))).hom) o'.val := by
          rw [h1]
          rfl
      _ = o'.val := by
          rw [← TopPair.singularHomologyMap_comp, hcomp, TopPair.singularHomologyMap_id]
          rfl
  -- naturality of the local cohomology class, composed with the `ULift ℤ`/`ℤ` comparison
  have hcl := cohomologyClass_map_gen o o'
    (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
    L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0) (Set.mem_univ 0)
    φ.complZeroPairIso.hom hf
  exact (congrArg (fun z => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom z) hcl).trans
    (ulift_naturality φ.complZeroPairIso.hom _
      (o'.cohomologyClass L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))

/-- `orientedLocalGenerator` unfolded: the `Eq.rec` applied to the oriented local
orientation. -/
private theorem orientedLocalGenerator_eq_eqRec
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    (d : ℕ) (ov : Orientation ℝ V (Fin d)) (L : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalGenerator V d ov L =
      (Eq.rec (motive := fun n _ => LocalOrientation V 0 n →
          (TopPair.ofSubset (X := TopCat.of V) (({0}ᶜ : Set V))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
        (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
          (o.cohomologyClass L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
        finrank_euclideanSpace_fin) (orientedLocalOrientation V d ov L) := rfl

/-- First step for the auxiliary statement: unfold the generator on `V` and transport the
oriented local orientation along `φ.complZeroPairIso.symm`. -/
private theorem orientedLocalGenerator_map_eqRec_step
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalGenerator V d ov (φ.trans L) =
      (Eq.rec (motive := fun n _ => LocalOrientation V 0 n →
          (TopPair.ofSubset (X := TopCat.of V) (({0}ᶜ : Set V))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
        (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
          (o.cohomologyClass
            (φ.trans L).toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
        finrank_euclideanSpace_fin)
        ((orientedLocalOrientation W d (ov.map (Fin d) φ.toLinearEquiv) L).map
          φ.complZeroPairIso.symm) :=
  (orientedLocalGenerator_eq_eqRec d ov (φ.trans L)).trans
    (congrArg (fun o : LocalOrientation V 0 d =>
      (Eq.rec (motive := fun n _ => LocalOrientation V 0 n →
          (TopPair.ofSubset (X := TopCat.of V) (({0}ᶜ : Set V))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
        (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
          (o.cohomologyClass
            (φ.trans L).toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
        finrank_euclideanSpace_fin) o)
      (orientedLocalOrientation_map_all φ d ov L))

/-- Second step for the auxiliary statement: the key Eq.rec naturality at the transported
orientation. -/
private theorem orientedLocalGenerator_map_key_step
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Eq.rec (motive := fun n _ => LocalOrientation V 0 n →
        (TopPair.ofSubset (X := TopCat.of V) (({0}ᶜ : Set V))).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
      (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
        (o.cohomologyClass
          (φ.trans L).toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
      finrank_euclideanSpace_fin)
      ((orientedLocalOrientation W d (ov.map (Fin d) φ.toLinearEquiv) L).map
        φ.complZeroPairIso.symm) =
    TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ) φ.complZeroPairIso.hom d
      ((Eq.rec (motive := fun n _ => LocalOrientation W 0 n →
          (TopPair.ofSubset (X := TopCat.of W) (({0}ᶜ : Set W))).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
        (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
          (o.cohomologyClass L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
        finrank_euclideanSpace_fin)
        (orientedLocalOrientation W d (ov.map (Fin d) φ.toLinearEquiv) L)) :=
  orientedLocalGenerator_map_key φ d L d finrank_euclideanSpace_fin _ _ rfl

/-- Third step for the auxiliary statement: fold the Eq.rec form on `W` back into
`orientedLocalGenerator`. -/
private theorem orientedLocalGenerator_map_pullback_eqRec
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ) φ.complZeroPairIso.hom d
        ((Eq.rec (motive := fun n _ => LocalOrientation W 0 n →
            (TopPair.ofSubset (X := TopCat.of W) (({0}ᶜ : Set W))).singularCohomology
              (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
          (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
            (o.cohomologyClass L.toHomeomorph.toOpenPartialHomeomorph (Set.mem_univ 0)))
          finrank_euclideanSpace_fin)
          (orientedLocalOrientation W d (ov.map (Fin d) φ.toLinearEquiv) L)) =
      TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ) φ.complZeroPairIso.hom d
        (orientedLocalGenerator W d (ov.map (Fin d) φ.toLinearEquiv) L) :=
  congrArg (TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ)
      φ.complZeroPairIso.hom d)
    (orientedLocalGenerator_eq_eqRec d (ov.map (Fin d) φ.toLinearEquiv) L).symm

/-- The main statement, in the `ModuleCat.instLinear` structure (the structure in which the
`ULift ℤ`/`ℤ` comparison lemmas hold). -/
private theorem orientedLocalGenerator_map_aux
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalGenerator V d ov (φ.trans L) =
      TopPair.singularCohomologyMap (R := BZ) (k := ℤ) (M := BZ) φ.complZeroPairIso.hom d
        (orientedLocalGenerator W d (ov.map (Fin d) φ.toLinearEquiv) L) :=
  (orientedLocalGenerator_map_eqRec_step φ d ov L).trans
    ((orientedLocalGenerator_map_key_step φ d ov L).trans
      (orientedLocalGenerator_map_pullback_eqRec φ d ov L))

end Helpers

/-- **Naturality of the positive generator.** For a continuous linear equivalence `φ : V ≃L[ℝ] W`
and a chart `L : W ≃L[ℝ] ℝᵈ`, the positive generator of `Hᵈ(V, V ∖ {0}; ℤ)` selected by `ov`, read
through the chart `φ ≫ L`, is the pull-back along `φ` of the positive generator of
`Hᵈ(W, W ∖ {0}; ℤ)` selected by the transported orientation `ov.map φ`, read through `L`. -/
@[blueprint "oriented_local_generator_map"]
theorem orientedLocalGenerator_map {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T1Space V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalGenerator V d ov (φ.trans L) =
      TopPair.singularCohomologyMap φ.complZeroPairIso.hom d
        (orientedLocalGenerator W d (ov.map (Fin d) φ.toLinearEquiv) L) :=
  orientedLocalGenerator_map_aux φ d ov L

end HodgeAtoms
