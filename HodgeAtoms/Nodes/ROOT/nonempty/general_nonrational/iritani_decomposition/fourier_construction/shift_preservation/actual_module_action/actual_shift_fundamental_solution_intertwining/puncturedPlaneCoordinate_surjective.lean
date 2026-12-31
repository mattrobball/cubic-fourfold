module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Every Seidel vector is the pair of coordinates of a complex point of the punctured affine
plane. -/
@[blueprint "HodgeAtoms.puncturedPlaneCoordinate_surjective"]
theorem puncturedPlaneCoordinate_surjective (v : SeidelVector) :
    ∃ u : ComplexPoint puncturedPlane, ∀ i, v.val i = puncturedPlaneCoordinate u i := by
  let w : Fin 2 → ℂ := v.val
  have hvne : ∃ i : Fin 2, w i ≠ 0 := by
    by_contra h
    apply v.property
    funext i
    change w i = 0
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hvne
  let a : S ⟶ 𝔸(ULift.{0} (Fin 2); S) :=
    AffineSpace.homOfVector (𝟙 S)
      (fun i : ULift.{0} (Fin 2) =>
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (w i.down))
  have ha_coord : ∀ k : ULift.{0} (Fin 2),
      a.appTop (AffineSpace.coord S k) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (w k.down) := by
    intro k
    dsimp only [a]
    rw [AffineSpace.homOfVector_appTop_coord]
  have hpull : a ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); S)).basicOpen
      (AffineSpace.coord S (ULift.up i0)) = ⊤ := by
    rw [Scheme.preimage_basicOpen_top, ha_coord]
    exact Scheme.basicOpen_of_isUnit (Spec (CommRingCat.of ℂ))
      (RingHom.isUnit_map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
        (isUnit_iff_ne_zero.mpr hi0))
  have hrange : Set.range a ⊆ Set.range puncturedPlaneOpen.ι := by
    rw [Scheme.Opens.range_ι]
    rintro x ⟨y, rfl⟩
    have hmem : a y ∈ (𝔸(ULift.{0} (Fin 2); S)).basicOpen
        (AffineSpace.coord S (ULift.up i0)) := by
      have hpre : y ∈ (a ⁻¹ᵁ ((𝔸(ULift.{0} (Fin 2); S)).basicOpen
          (AffineSpace.coord S (ULift.up i0))) : Set S) := by
        rw [hpull]
        simp
      exact hpre
    exact le_iSup (fun k : ULift.{0} (Fin 2) =>
      (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S k))
      (ULift.up i0) hmem
  let b : S ⟶ puncturedPlaneOpen.toScheme :=
    IsOpenImmersion.lift puncturedPlaneOpen.ι a hrange
  have hfac : b ≫ puncturedPlaneOpen.ι = a := by
    dsimp only [b]
    exact IsOpenImmersion.lift_fac puncturedPlaneOpen.ι a hrange
  have hb : b ≫ puncturedPlane.hom = 𝟙 S := by
    change b ≫ (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); S) ↘ S)) = 𝟙 S
    rw [← Category.assoc, hfac, AffineSpace.homOfVector_over]
  let u : ComplexPoint puncturedPlane := Over.homMk b hb
  have hleft : u.left = b := by
    change (Over.homMk (U := Over.mk (𝟙 S)) (V := puncturedPlane) b hb).left = b
    exact Over.homMk_left (U := Over.mk (𝟙 S)) (V := puncturedPlane) b hb
  have hcomp : u.left ≫ puncturedPlaneOpen.ι = a :=
    (congrArg (fun f => f ≫ puncturedPlaneOpen.ι) hleft).trans hfac
  refine ⟨u, ?_⟩
  intro i
  have happ : (u.left ≫ puncturedPlaneOpen.ι).appTop
      (AffineSpace.coord S ⟨i⟩) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (w i) :=
    (congrArg (fun f => f.appTop (AffineSpace.coord S ⟨i⟩)) hcomp).trans
      (ha_coord ⟨i⟩)
  have hhom : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((u.left ≫ puncturedPlaneOpen.ι).appTop
        (AffineSpace.coord S ⟨i⟩)) = w i :=
    (congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom x) happ).trans
      (CategoryTheory.Iso.inv_hom_id_apply
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)) (w i))
  exact hhom.symm.trans (puncturedPlaneCoordinate_def u i).symm

end HodgeAtoms
