module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.affine_points
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.Data.Matrix.Mul

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- A faithful matrix representation of the vertical loops of a restriction diagram on affine
test schemes: a matrix for every loop, multiplicative, natural for restriction, and determining a
loop with given label. -/
structure LoopMatrices {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) {A₀ : Type u} [CommRing A₀]
    (Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck) (n : ℕ) where
  /-- The matrix of a loop. -/
  mat : ∀ (R : Type u) [CommRing R] (f : A₀ →+* R),
    (Z.obj (op (Over.mk (Spec.map (CommRingCat.ofHom f)))) ⟶
      Z.obj (op (Over.mk (Spec.map (CommRingCat.ofHom f))))) → Matrix (Fin n) (Fin n) R
  /-- The matrix of the identity. -/
  one : ∀ (R : Type u) [CommRing R] (f : A₀ →+* R), mat R f (𝟙 _) = 1
  /-- The matrix of a composite. -/
  mul : ∀ (R : Type u) [CommRing R] (f : A₀ →+* R) (m m'), m.base.base = 𝟙 _ →
    m'.base.base = 𝟙 _ → mat R f (m ≫ m') = mat R f m * mat R f m'
  /-- The matrix of a restriction. -/
  nat : ∀ (R : Type u) [CommRing R] (f : A₀ →+* R) (R' : Type u) [CommRing R'] (f' : A₀ →+* R')
    (k : R →+* R') (hk : k.comp f = f') (m m'), m.base.base = 𝟙 _ → m'.base.base = 𝟙 _ →
    m ≫ Z.map (affineTestMap f f' k hk).op = Z.map (affineTestMap f f' k hk).op ≫ m' →
    mat R' f' m' = (mat R f m).map k
  /-- A loop is determined by its label and its matrix. -/
  inj : ∀ (R : Type u) [CommRing R] (f : A₀ →+* R) (m m'), m.base.base = 𝟙 _ →
    m.base = m'.base → mat R f m = mat R f m' → m = m'

end HodgeAtoms
