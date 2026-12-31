module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- The projective point defined by homogeneous coordinates lies over the structure map. -/
theorem projectiveCoordinatePoint_toBase
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) :
    projectiveCoordinatePoint (R := R) x hx ≫
      ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  simp [projectiveCoordinatePoint, ProjectiveSpace, ProjectiveSpace.toBase]

/-- Coordinate-defined projective points commute with base change of their coefficient ring. -/
theorem projectiveCoordinatePoint_map
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hfx : Ideal.span (Set.range fun i => f (x i)) = ⊤) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        projectiveCoordinatePoint (R := R) x hx =
      projectiveCoordinatePoint (R := R) (fun i => f (x i)) hfx := by
  dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    exact f.commutes r
  · simp only [Category.assoc, pullback.lift_snd]
    rw [Proj.fromOfGlobalSections_naturality]
    congr 1
    apply RingHom.ext
    intro p
    have hΓ :
        (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom =
          (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp f.toRingHom := by
      have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
        congrArg CommRingCat.Hom.hom h.symm
    have hcoeff :
        f.toRingHom.comp ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) =
          (Int.castRingHom B).comp ULift.ringEquiv.toRingHom := by
      ext z
      simp
    change
      ((Spec.map (CommRingCat.ofHom f.toRingHom)).appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)
        (MvPolynomial.eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x p) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
        (MvPolynomial.eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
          (fun i => f.toRingHom (x i)) p)
    rw [hΓ, RingHom.comp_apply, MvPolynomial.map_eval₂Hom, hcoeff]

/-- The second component of a coordinate point lies in the basic open at a coordinate
that is a unit: the preimage of that basic open under the coordinate point followed by
the projection to `Proj` is the whole spectrum. -/
theorem projectiveCoordinatePoint_snd_preimage_basicOpen_eq_top
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) (s : ι) (hs : IsUnit (x s)) :
    (projectiveCoordinatePoint (R := R) x hx ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from
          (Proj (MvPolynomial.homogeneousSubmodule ι (ULift.{u} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι (ULift.{u} ℤ))
          (MvPolynomial.X s) = ⊤ := by
  dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
  rw [pullback.lift_snd,
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X (ULift.{u} ℤ) s))]
  apply Scheme.basicOpen_of_isUnit
  simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
  exact hs.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toMonoidHom

open MvPolynomial in
/-- Projection of the homogeneous coordinate point to the absolute projective spectrum. -/
theorem projectiveCoordinatePoint_snd
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (x : ι → A) (hx : Ideal.span (Set.range x) = ⊤) :
    let 𝒜 := homogeneousSubmodule ι (ULift.{u} ℤ)
    let f := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
      (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x)
    ∃ hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤,
      projectiveCoordinatePoint (R := R) x hx ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of R))) (terminal.from (Proj 𝒜)) =
          Proj.fromOfGlobalSections 𝒜 f hf := by
  let 𝒜 := homogeneousSubmodule ι (ULift.{u} ℤ)
  let eB := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev : MvPolynomial ι (ULift.{u} ℤ) →+* A :=
    eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x
  let f_x : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eB.inv.hom.comp ev
  have hfx : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x = ⊤ := by
    rw [eq_top_iff, ← Ideal.map_top eB.inv.hom, ← hx, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hX := Ideal.mem_map_of_mem f_x
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one
        (isHomogeneous_X (ULift.{u} ℤ) k))
    simpa [f_x, ev] using hX
  refine ⟨hfx, ?_⟩
  dsimp only [projectiveCoordinatePoint, ProjectiveSpace]
  rw [pullback.lift_snd]

end HodgeAtoms
