module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import HodgeAtoms.Nodes.«def».chow.deformation_space.local_comparison

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite

/-- Let `s` and `t` be morphisms from `V` to the affine lines over `T'` and `T` with the same
coordinate, and let `s` be flat. If a scheme `E` is flat over the base change along `s` of the
deformation space of an ideal of `T'`, then there is at most one morphism over `V` from `E` to the
base change along `t` of the deformation space of an ideal of `T`. -/
theorem Scheme.IdealSheafData.deformationSpace_flat_hom_ext {T T' V E : Scheme.{u}}
    (I' : T'.IdealSheafData) (I : T.IdealSheafData)
    (s : V ⟶ 𝔸(PUnit.{u + 1}; T')) (t : V ⟶ 𝔸(PUnit.{u + 1}; T)) [Flat s]
    (hp : ∀ i, s.appTop (AffineSpace.coord T' i) = t.appTop (AffineSpace.coord T i))
    (r : E ⟶ pullback (Scheme.IdealSheafData.deformationSpace I').hom s) [Flat r]
    (e e' : E ⟶ pullback (Scheme.IdealSheafData.deformationSpace I).hom t)
    (h : e ≫ pullback.snd _ _ = r ≫ pullback.snd _ _)
    (h' : e' ≫ pullback.snd _ _ = r ≫ pullback.snd _ _) : e = e' := by
  have h1 : ∀ f : E ⟶ pullback (Scheme.IdealSheafData.deformationSpace I).hom t,
      f ≫ pullback.snd _ _ = r ≫ pullback.snd _ _ →
      (f ≫ pullback.fst _ _) ≫ (Scheme.IdealSheafData.deformationSpace I).hom =
        (r ≫ pullback.snd (Scheme.IdealSheafData.deformationSpace I').hom s) ≫ t := by
    intro f hf
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf]
  have h2 : ∀ i, ((r ≫ pullback.snd (Scheme.IdealSheafData.deformationSpace I').hom s) ≫ t).appTop
      (AffineSpace.coord T i) =
      (r ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace I').hom s).appTop
        ((Scheme.IdealSheafData.deformationSpace I').hom.appTop (AffineSpace.coord T' i)) := by
    intro i
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc r (pullback.fst _ _),
      pullback.condition, ← Category.assoc r, Scheme.Hom.comp_appTop _ t, Scheme.Hom.comp_appTop _ s,
      CommRingCat.comp_apply, CommRingCat.comp_apply, hp]
  apply pullback.hom_ext
  · apply Scheme.IdealSheafData.deformationSpace_hom_ext I
    · rw [h1 e h, h1 e' h']
    · intro x
      rw [h1 e h, h2]
      exact isSMulRegular_germ_of_flat _ _
        (Scheme.IdealSheafData.isSMulRegular_deformationSpace_parameter I') x
  · rw [h, h']

end HodgeAtoms
