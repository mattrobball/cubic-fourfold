module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import StacksFrontier.AlgebraicGeometry.Quot.ContractionUniquenessLocal

/-!
# Injectivity of restriction of stable marked maps to the generic fibre of a DVR

Two isomorphisms of stable marked maps over `Spec R` whose restrictions to `Spec K` agree
already agree over `Spec R`: on source curves they agree after precomposition with the
projection `C ×_R Spec K ⟶ C`, which is scheme-theoretically dominant because `C ⟶ Spec R`
is flat and `Spec K ⟶ Spec R` is scheme-theoretically dominant, and the target curve is
separated over `Spec R`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

noncomputable section

/-- Two morphisms into a separated scheme over a base `B` that agree over `B` and whose
base changes along a scheme-theoretically dominant `k : CK ⟶ B` agree are equal, provided
the source is flat over `B` (so the first projection `C ×_B CK ⟶ C` is
scheme-theoretically dominant). -/
theorem eq_of_pullbackMap_eq {B CK C C' : Scheme.{u}} {π : C ⟶ B} {π' : C' ⟶ B}
    {k : CK ⟶ B} (hπflat : Flat π) (hπsep : IsSeparated π')
    (hkdom : IsSchemeTheoreticallyDominant k) (hkqc : QuasiCompact k)
    {σ τ : C ⟶ C'} (hσ : σ ≫ π' = π) (hτ : τ ≫ π' = π)
    (h : pullback.map π k π' k σ (𝟙 CK) (𝟙 B) (by simp [hσ]) (by simp) =
      pullback.map π k π' k τ (𝟙 CK) (𝟙 B) (by simp [hτ]) (by simp)) :
    σ = τ := by
  haveI := hπflat
  haveI := hπsep
  haveI := hkdom
  haveI := hkqc
  have hpre : pullback.fst π k ≫ σ = pullback.fst π k ≫ τ := by
    have hh := congrArg (· ≫ pullback.fst π' k) h
    simpa using hh
  exact Stacks.AlgebraicGeometry.eq_of_comp_eq_of_isSchemeTheoreticallyDominant π' (hσ.trans hτ.symm)
    (pullback.fst π k) hpre

/-- Injectivity of restriction of stable marked maps along `Spec K ⟶ Spec R`: two
isomorphisms in `St_(Y,n)(Spec R)` with the same restriction to the generic fibre are
equal, and hence an automorphism restricting to the identity is the identity. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.uniqueness"]
theorem stableMap_valuative_uniqueness_injective {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S) :
    let j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl
    let res := markedMapPull sY n j
    let StR := ObjectProperty.FullSubcategory
      (fun ξ : MarkedMapObject sY sR n => TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj)
    (∀ (ξ ξ' : StR) (φ ψ : ξ ≅ ξ'),
        res.mapIso ((ObjectProperty.ι _).mapIso φ) =
          res.mapIso ((ObjectProperty.ι _).mapIso ψ) → φ = ψ) ∧
    (∀ (ξ : StR) (φ : ξ ≅ ξ),
        res.mapIso ((ObjectProperty.ι _).mapIso φ) = Iso.refl (res.obj ξ.obj) →
          φ = Iso.refl ξ) := by
  set j0 : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl with hj0
  have hkleft : j0.left = Spec.map (CommRingCat.ofHom (algebraMap R K)) := rfl
  have hkdom : IsSchemeTheoreticallyDominant j0.left := by
    rw [hkleft]
    exact (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R K)
  have hkqc : QuasiCompact j0.left := by
    rw [hkleft]
    exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  have hm : ∀ {X X' : MarkedMapObject sY sR n} (θ : X ⟶ X'),
      (((markedMapPull sY n j0).map θ).iso.hom.hom.curve.hom) =
        pullback.map X.of.obj.curve.toBase j0.left X'.of.obj.curve.toBase j0.left
          θ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    intro X X' θ
    simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
      ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
      PrestableMap.pullbackFunctor_map]
    dsimp only [PrestableMap.postcompFunctor]
    simp only [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
    rfl
  have hinj : ∀ (ξ ξ' : ObjectProperty.FullSubcategory
        (fun ξ : MarkedMapObject sY sR n =>
          TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj))
      (φ ψ : ξ ≅ ξ'),
      (markedMapPull sY n j0).mapIso ((ObjectProperty.ι _).mapIso φ) =
        (markedMapPull sY n j0).mapIso ((ObjectProperty.ι _).mapIso ψ) → φ = ψ := by
    intro ξ ξ' φ ψ h
    have hcurve := congrArg
      (fun e : (markedMapPull sY n j0).obj ξ.obj ≅ (markedMapPull sY n j0).obj ξ'.obj =>
        e.hom.iso.hom.hom.curve.hom) h
    simp only [Functor.mapIso_hom] at hcurve
    rw [hm, hm] at hcurve
    have hσ := eq_of_pullbackMap_eq (π := ξ.obj.of.obj.curve.toBase)
      (π' := ξ'.obj.of.obj.curve.toBase) (k := j0.left) inferInstance inferInstance
      hkdom hkqc
      ((ObjectProperty.ι _).mapIso φ).hom.iso.hom.hom.curve.hom_comp_toBase
      ((ObjectProperty.ι _).mapIso ψ).hom.iso.hom.hom.curve.hom_comp_toBase hcurve
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    exact hσ
  have haut : ∀ (ξ : ObjectProperty.FullSubcategory
        (fun ξ : MarkedMapObject sY sR n =>
          TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj)) (φ : ξ ≅ ξ),
      (markedMapPull sY n j0).mapIso ((ObjectProperty.ι _).mapIso φ) =
        Iso.refl ((markedMapPull sY n j0).obj ξ.obj) → φ = Iso.refl ξ :=
    fun ξ φ hφ => hinj ξ ξ φ (Iso.refl ξ) (by rw [hφ]; simp)
  exact ⟨hinj, haut⟩

end

end HodgeAtoms.Stack
