module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_gysin
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import StacksFrontier.AlgebraicGeometry.Curves.RegularSectionGeneration.Dimension
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSections
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Regular.SMul

/-! # The coordinate of a flat map to the affine line is a regular function -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The coordinate of a flat map to the affine line over an affine scheme has regular germs. -/
theorem isSMulRegular_germ_coord_of_flat {R : CommRingCat.{u}} {A : Scheme.{u}}
    (τ : A ⟶ 𝔸(PUnit.{u + 1}; Spec R)) [Flat τ] (x : A) :
    IsSMulRegular (A.presheaf.stalk x) (A.presheaf.germ ⊤ x trivial
      (τ.appTop (AffineSpace.coord (Spec R) PUnit.unit))) := by
  have h₀ : IsSMulRegular (MvPolynomial PUnit.{u + 1} R)
      (MvPolynomial.X PUnit.unit : MvPolynomial PUnit.{u + 1} R) :=
    (MvPolynomial.isRegular_X (R := R) (n := PUnit.unit)).left
  have h₁ := isSMulRegular_germ_of_flat (AffineSpace.SpecIso.{u} PUnit.{u + 1} R).hom _
    (isSMulRegular_germ_Spec (A := CommRingCat.of (MvPolynomial PUnit.{u + 1} R)) _ h₀)
  have h₂ : (AffineSpace.SpecIso.{u} PUnit.{u + 1} R).hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} R))).inv
        (MvPolynomial.X PUnit.unit)) = AffineSpace.coord (Spec R) PUnit.unit := by
    rw [← AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    simp
  rw [h₂] at h₁
  exact isSMulRegular_germ_of_flat τ _ h₁ x

/-- The coordinate of a flat map to the affine line, as a section of the structure sheaf, is
regular. -/
theorem isRegularSection_coord_of_flat {R : CommRingCat.{u}} {A : Scheme.{u}}
    (τ : A ⟶ 𝔸(PUnit.{u + 1}; Spec R)) [Flat τ] :
    Stacks.AlgebraicGeometry.IsRegularSection A.sheaf.obj A.ringCatSheaf.property
      (Stacks.PresheafOfModules.sectionOfTop
        (Stacks.AlgebraicGeometry.Scheme.unitModule A).val
          (τ.appTop (AffineSpace.coord (Spec R) PUnit.unit))) := by
  refine (Stacks.AlgebraicGeometry.isRegularSection_iff_stalk A.toLocallyRingedSpace _).mpr
    fun x => ?_
  have h := isSMulRegular_germ_coord_of_flat τ x
  have h₀ := Stacks.PresheafOfModules.sectionOfTop_val_top
    (Stacks.AlgebraicGeometry.Scheme.unitModule A).val
    (τ.appTop (AffineSpace.coord (Spec R) PUnit.unit))
  exact Eq.mp (congrArg (fun s : A.presheaf.obj (op ⊤) => IsSMulRegular (A.presheaf.stalk x)
    (A.presheaf.germ ⊤ x trivial s)) h₀.symm) h

/-- A scheme on which a function with a regular germ at `a` vanishes maps to no generic point `a`
of a locally Noetherian scheme. -/
theorem notMem_range_of_regular_germ {A I : Scheme.{u}} [IsLocallyNoetherian A] (i : I ⟶ A)
    (s : Γ(A, ⊤)) (hi : i.appTop s = 0) (η : A) (hη : η ∈ genericPoints A)
    (hs : IsSMulRegular (A.presheaf.stalk η) (A.presheaf.germ ⊤ η trivial s)) :
    η ∉ Set.range i.base := by
  rintro ⟨x, rfl⟩
  have := Stacks.RegularSectionGeneration.isArtinianRing_stalk_of_mem_genericPoints hη
  have hu : IsUnit (A.presheaf.germ ⊤ (i.base x) trivial s) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors _).mp hs)
  have h₁ := hu.map (i.stalkMap x).hom
  have h₂ : (i.stalkMap x).hom (A.presheaf.germ ⊤ (i.base x) trivial s) = 0 :=
    (Scheme.Hom.germ_stalkMap_apply i ⊤ x trivial s).trans
      ((congrArg (I.presheaf.germ ⊤ x trivial) hi).trans (map_zero _))
  rw [h₂] at h₁
  exact not_isUnit_zero h₁

/-- A morphism whose composite with a map to the affine line factors through the zero section
pulls the coordinate back to zero. -/
theorem appTop_coord_eq_zero_of_factor {S A I : Scheme.{u}} (i : I ⟶ A)
    (τ : A ⟶ 𝔸(PUnit.{u + 1}; S)) (v : I ⟶ S)
    (h : i ≫ τ = v ≫ AffineSpace.homOfVector (𝟙 S) fun _ => 0) :
    i.appTop (τ.appTop (AffineSpace.coord S PUnit.unit)) = 0 := by
  have he := congrArg (fun φ : I ⟶ 𝔸(PUnit.{u + 1}; S) =>
    φ.appTop (AffineSpace.coord S PUnit.unit)) h
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    AffineSpace.homOfVector_appTop_coord, map_zero] at he
  exact he

/-- The zero fibre of a flat map from a locally Noetherian scheme to the affine line contains no
generic point. -/
theorem notMem_range_zeroFibre_of_flat {R : CommRingCat.{u}} {A I : Scheme.{u}}
    [IsLocallyNoetherian A] (i : I ⟶ A) (τ : A ⟶ 𝔸(PUnit.{u + 1}; Spec R)) [Flat τ]
    (v : I ⟶ Spec R) (h : i ≫ τ = v ≫ AffineSpace.homOfVector (𝟙 (Spec R)) fun _ => 0)
    (η : A) (hη : η ∈ genericPoints A) : η ∉ Set.range i.base :=
  notMem_range_of_regular_germ i _ (appTop_coord_eq_zero_of_factor i τ v h) η hη
    (isSMulRegular_germ_coord_of_flat τ η)

end HodgeAtoms.Stack
