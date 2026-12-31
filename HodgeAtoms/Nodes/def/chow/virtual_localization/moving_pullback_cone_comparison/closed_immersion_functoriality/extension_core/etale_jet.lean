module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_open
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_jet
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.centre_square
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.AffineColimitReflexivePower

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- An infinitesimal comparison matching both ideals and étale on the centre gives a common
integral affine chart étale over both ambients, preserving the marked field point and the jet. -/
theorem coneSpecialization_etaleJet {k R A L : Type} [Field k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R] [IsNoetherianRing A] [Field L]
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k R)))]
    [SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R)
    (u : R →ₐ[k] (A ⧸ I ^ 2)) (a : R ⧸ U →+* A ⧸ I)
    [Etale (Spec.map (CommRingCat.ofHom a))]
    (ha : ∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (u x) =
      a (Ideal.Quotient.mk U x))
    (hi : U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)))
    (hj : V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)))
    (y : A →+* L) (hy : I ≤ RingHom.ker y) :
    ∃ (T : CommRingCat.{0}) (_ : IsDomain T) (f : A →+* T) (g : R →+* T) (z : T →+* L),
      Etale (Spec.map (CommRingCat.ofHom f)) ∧ Etale (Spec.map (CommRingCat.ofHom g)) ∧
      z.comp f = y ∧ I.map f = U.map g ∧ J.map f = V.map g ∧
      ∀ (x : R) (c : A), u x = Ideal.Quotient.mk (I ^ 2) c → g x - f c ∈ (I ^ 2).map f := by
  obtain ⟨S, cs, alg, et, g, z, ez, eg, ei, ej, lift⟩ :=
    coneSpecialization_affineJet I J le U V u hi hj y hy
  let f := algebraMap A S
  have ef : Etale (Spec.map (CommRingCat.ofHom f)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr et)
  have hl (x : R) (c : A) (hc : a (Ideal.Quotient.mk U x) = Ideal.Quotient.mk I c) :
      g x - f c ∈ I.map f := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u x)
    have h := ha x
    rw [← hb, hc] at h
    have hbc : b - c ∈ I := Ideal.Quotient.eq.mp h
    have h₁ := Ideal.map_mono (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (f := f) (lift x b hb.symm)
    have h₂ := Ideal.mem_map_of_mem f hbc
    rw [map_sub] at h₂
    exact sub_add_sub_cancel (g x) (f b) (f c) ▸ (I.map f).add_mem h₁ h₂
  obtain ⟨q, eq, sq⟩ := coneSpecialization_centreSquare I U f g a ei hl
  have hz : I.map f ≤ RingHom.ker z := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (DFunLike.congr_fun ez x).trans (hy hx)
  have : Stacks.AlgebraicGeometry.IsNormal (Spec (.of k)) := Stacks.AlgebraicGeometry.isNormal_spec _
  have hd : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [← Spec.map_comp, show CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom g =
        CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom f from CommRingCat.hom_ext eg,
      Spec.map_comp]
    exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp d _ _
  obtain ⟨T, dom, p, w, ew, op, ep⟩ := coneSpecialization_markedOpen (I.map f) U g z hz
    (Spec.map (CommRingCat.ofHom (algebraMap k R))) d q sq
  refine ⟨T, dom, p.comp f, p.comp g, w, ?_, ep, ?_, ?_, ?_, ?_⟩
  · change Etale (Spec.map (CommRingCat.ofHom f ≫ CommRingCat.ofHom p))
    rw [Spec.map_comp]
    infer_instance
  · rw [← RingHom.comp_assoc, ew, ez]
  · rw [← Ideal.map_map, ← Ideal.map_map, ei]
  · rw [← Ideal.map_map, ← Ideal.map_map, ej]
  · intro x c hc
    have h := Ideal.mem_map_of_mem p (lift x c hc)
    rw [Ideal.map_map, map_sub] at h
    exact h

end HodgeAtoms.Stack
