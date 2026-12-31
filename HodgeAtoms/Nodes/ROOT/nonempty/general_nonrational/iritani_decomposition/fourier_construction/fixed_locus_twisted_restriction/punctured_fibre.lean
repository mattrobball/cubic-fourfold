module
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_puncture
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The image in a glued curve of each fibre of a pointed family is
connected, also after removing the image of one marking. -/
theorem bigJFixed_punctured_fibre {S Q : Scheme.{0}} {m : ℕ}
    (C : PointedPrestableFamily S m) (a : Fin m) (π : Q ⟶ S)
    (j : C.total ⟶ Q) (hj : j ≫ π = C.toBase)
    (R : Set Q) (hr : j ⁻¹' R = Set.range (C.marking a)) (u : S) :
    IsPreconnected (Set.range j ∩ π ⁻¹' {u}) ∧
    IsPreconnected ((Set.range j ∩ π ⁻¹' {u}) \ R) := by
  let K := AlgebraicClosure ↥(S.residueField u)
  let s : Spec (.of K) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField u) K)) ≫ S.fromSpecResidueField u
  have hs : Set.range s = {u} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact S.fromSpecResidueField_apply u _
    · intro h
      change y = u at h
      subst y
      exact ⟨default,S.fromSpecResidueField_apply u _⟩
  let p := pullback.fst C.toBase s
  let f : (C.pullback s).total ⟶ Q := p ≫ j
  have hf : Set.range f = Set.range j ∩ π ⁻¹' {u} := by
    change Set.range (j.base ∘ p.base) = _
    rw [Set.range_comp,show Set.range p = _ from Scheme.Pullback.range_fst C.toBase s,hs,← hj]
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨⟨x,rfl⟩,h⟩
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨x,h,rfl⟩
  have he : f ⁻¹' R = Set.range ((C.pullback s).marking a) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (C.isPullback_pullback_marking s a),← hr]
    rfl
  obtain ⟨h,d⟩ := qrrPuncturedConnected (C.pullback s) a
  have hc := h.closure
  rw [d] at hc
  rw [← hf]
  constructor
  · simpa only [Set.image_univ] using hc.image f f.continuous.continuousOn
  · rw [← he] at h
    have e : f '' (f ⁻¹' R)ᶜ = Set.range f \ R := by
      ext z
      exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨⟨_,rfl⟩,hx⟩, by rintro ⟨⟨x,rfl⟩,hx⟩; exact ⟨_,hx,rfl⟩⟩
    rw [← e]
    exact h.image f f.continuous.continuousOn
end HodgeAtoms
