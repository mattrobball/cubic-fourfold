module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_matrices

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

/-- An object over an affine scheme whose loops have faithful matrix representations, after every
change of the affine base and for every restriction diagram. -/
def HasLoopMatrices {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) {A₀ : Type u} [CommRing A₀]
    (b : Spec (CommRingCat.of A₀) ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩) : Prop :=
  ∀ (A₁ : Type u) [CommRing A₁] (h : A₀ →+* A₁)
    (Z : (Over (Spec (CommRingCat.of A₁)))ᵒᵖ ⥤ A.action.Grothendieck),
    (∀ D : Over (Spec (CommRingCat.of A₁)), Z.obj (op D) =
      (actionFiberInclusion A ((Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).obj D)).obj
        ((X.val.map (Over.homMk D.hom rfl :
          (Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).obj D ⟶
            Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b)).op.toLoc).toFunctor.obj
          ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
            Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj
              x))) →
    Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).op ⋙
        (yonedaGrp.obj T).singleObjSection.toFunctor →
    ∃ n, Nonempty (LoopMatrices A Z n)

/-- An object has loop matrices exactly when every restriction diagram over every change of the
base has a faithful matrix representation of its loops. -/
theorem hasLoopMatrices_iff {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} {A₀ : Type u} [CommRing A₀]
    {b : Spec (CommRingCat.of A₀) ⟶ S} {x : X.val.obj ⟨op (Over.mk b)⟩} :
    HasLoopMatrices X A b x ↔ ∀ (A₁ : Type u) [CommRing A₁] (h : A₀ →+* A₁)
      (Z : (Over (Spec (CommRingCat.of A₁)))ᵒᵖ ⥤ A.action.Grothendieck),
      (∀ D : Over (Spec (CommRingCat.of A₁)), Z.obj (op D) =
        (actionFiberInclusion A ((Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).obj D)).obj
          ((X.val.map (Over.homMk D.hom rfl :
            (Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).obj D ⟶
              Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b)).op.toLoc).toFunctor.obj
            ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
              Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj
                x))) →
      Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map (Spec.map (CommRingCat.ofHom h) ≫ b)).op ⋙
          (yonedaGrp.obj T).singleObjSection.toFunctor →
      ∃ n, Nonempty (LoopMatrices A Z n) :=
  Iff.rfl

end HodgeAtoms
