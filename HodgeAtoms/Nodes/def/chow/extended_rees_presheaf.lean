module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# The extended Rees algebra of an ideal sheaf, on affine opens

For a quasi-coherent ideal sheaf `I` on a scheme `X`, the presheaf of rings
`W ↦ 𝒪_X(W)[t, I(W) t⁻¹]` on the affine opens of `X`, with its structure map from `𝒪_X`.
Its relative spectrum is the deformation to the normal cone (Fulton, Intersection Theory, 5.1).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/ExtendedRees.lean and
DeformationSpace.lean, Apache-2.0. Modified: built on Mathlib's small affine Zariski site and
relative gluing instead of a sheaf of graded algebras.
-/

@[expose] public section

universe u

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Opposite

variable {X : Scheme.{u}}

/-- The presheaf of rings `W ↦ 𝒪_X(W)[t, I(W) t⁻¹]` on the affine opens of `X`: on each affine
open `W` the extended Rees algebra of the ideal `I(W)` of `Γ(X, W)`; the restriction maps restrict
coefficients. -/
@[blueprint "def.chow.extended_rees_presheaf"]
noncomputable def Scheme.IdealSheafData.extReesPresheaf (I : X.IdealSheafData) :
    X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj W := CommRingCat.of (extendedReesAlgebra (I.ideal ⟨W.unop.1, W.unop.2⟩))
  map {W V} f := CommRingCat.ofHom (extendedReesAlgebra.map
    (X.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono f.unop.le)).op).hom
    (le_of_eq (I.map_ideal (U := ⟨V.unop.1, V.unop.2⟩) (V := ⟨W.unop.1, W.unop.2⟩) _)))
  map_id W := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
    change AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map _).hom x.1 = x.1
    rw [Subsingleton.elim (homOfLE _).op (𝟙 (op W.unop.1)), X.presheaf.map_id]
    change AddMonoidAlgebra.mapRingHom ℤ (RingHom.id _) x.1 = x.1
    rw [AddMonoidAlgebra.mapRingHom_id]
    rfl
  map_comp {W V U} f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
    change AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map _).hom x.1 =
      AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map _).hom
        (AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map _).hom x.1)
    rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapRingHom_comp, ← CommRingCat.hom_comp,
      ← X.presheaf.map_comp]
    rfl

/-- The structure map `𝒪_X(W) → 𝒪_X(W)[t, I(W) t⁻¹]` of the extended Rees presheaf, the
inclusion of the constant Laurent polynomials, natural in the affine open `W`. -/
noncomputable def Scheme.IdealSheafData.extReesStructureMap (I : X.IdealSheafData) :
    (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ Scheme.IdealSheafData.extReesPresheaf I where
  app W := CommRingCat.ofHom (algebraMap Γ(X, W.unop.1)
    (extendedReesAlgebra (I.ideal ⟨W.unop.1, W.unop.2⟩)))
  naturality {W V} f := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
    change LaurentPolynomial.C _ = AddMonoidAlgebra.mapRingHom ℤ _ (LaurentPolynomial.C x)
    rw [← LaurentPolynomial.single_eq_C]
    erw [AddMonoidAlgebra.mapRingHom_single]
    rfl

end HodgeAtoms
