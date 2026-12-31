module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension

import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The residue-field fiber at a rational point over an algebraically closed field is
geometrically integral of dimension `d` exactly when the pullback is integral of dimension `d`. -/
@[blueprint "rational_point_integral_fiber_dimension"]
theorem rationalPoint_integralFiberDimension_iff {K : Type u} [Field K] [IsAlgClosed K]
    {S X : Scheme.{u}} (b : S ⟶ Spec (.of K)) (f : X ⟶ S)
    (t : Spec (.of K) ⟶ S) (ht : t ≫ b = 𝟙 _) (d : ℕ) :
    let s := t (IsLocalRing.closedPoint K)
    (GeometricallyIntegral (f.fiberToSpecResidueField s) ∧
        topologicalKrullDim ↥(f.fiber s) = d) ↔
      IsIntegral (pullback f t) ∧ topologicalKrullDim ↥(pullback f t) = d := by
  let s : S := t (IsLocalRing.closedPoint K)
  let φ := S.descResidueField (Scheme.stalkClosedPointTo t)
  have hfactor : Spec.map φ ≫ S.fromSpecResidueField s = t :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S t
  let ψ := Spec.preimage (S.fromSpecResidueField s ≫ b)
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, Spec.map_preimage, ← Category.assoc, hfactor, ht]
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    have : Mono φ := ConcreteCategory.mono_of_injective _ φ.hom.injective
    apply (cancel_mono φ).mp
    simp [Category.assoc, hψφ]
  let e : Spec (.of K) ≅ Spec (S.residueField s) :=
    Scheme.Spec.mapIso (⟨φ, ψ, hφψ, hψφ⟩ : S.residueField s ≅ CommRingCat.of K).op
  have hSquare : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s ≫ e.inv) f t := by
    have hCanonical : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f
        (S.fromSpecResidueField s) := IsPullback.of_hasPullback _ _
    refine hCanonical.of_iso
      (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp) ?_
    change S.fromSpecResidueField s = e.inv ≫ t
    rw [← hfactor]
    change _ = e.inv ≫ e.hom ≫ _
    simp
  let a : f.fiber s ≅ pullback f t := hSquare.isoPullback
  have hArrow : Arrow.mk (f.fiberToSpecResidueField s) ≅ Arrow.mk (pullback.snd f t) :=
    Arrow.isoMk a e.symm hSquare.isoPullback_hom_snd
  have hIntegral {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) :
      GeometricallyIntegral p ↔ IsIntegral Y := by
    constructor
    · intro h
      exact GeometricallyIntegral.isIntegral_of_subsingleton (f := p)
    · intro h
      have : GeometricallyReduced p :=
        TauCeti.AlgebraicGeometry.geometricallyReduced_of_perfectField p
      have : GeometricallyIrreducible p := by
        let x : Y := Classical.choice inferInstance
        obtain ⟨y, hy⟩ := Y.affineOpenCover.covers x
        let j := Y.affineOpenCover.f (Y.affineOpenCover.idx x)
        have : Nonempty (Spec (Y.affineOpenCover.X (Y.affineOpenCover.idx x))) := ⟨y⟩
        have hirr : IrreducibleSpace (Spec (Y.affineOpenCover.X (Y.affineOpenCover.idx x))) :=
          j.isOpenEmbedding.irreducibleSpace
        have : IsDominant j := ⟨j.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
        have : GeometricallyIrreducible (j ≫ p) :=
          @TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed
            K (Y.affineOpenCover.X (Y.affineOpenCover.idx x)) _ _ _ hirr (j ≫ p)
        exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant j p
      exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  change (GeometricallyIntegral (f.fiberToSpecResidueField s) ∧
      topologicalKrullDim ↥(f.fiber s) = d) ↔ _
  rw [GeometricallyIntegral.eq_geometrically]
  rw [(geometrically IsIntegral).arrow_mk_iso_iff hArrow, ← GeometricallyIntegral.eq_geometrically,
    hIntegral, a.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]

end HodgeAtoms
