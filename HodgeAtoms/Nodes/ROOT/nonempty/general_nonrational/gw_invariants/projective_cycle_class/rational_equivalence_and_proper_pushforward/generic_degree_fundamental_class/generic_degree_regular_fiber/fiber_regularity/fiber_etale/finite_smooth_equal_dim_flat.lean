module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic

import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A finite dominant map between smooth equidimensional integral complex schemes is flat. -/
@[blueprint "finite_smooth_equal_dim_flat"]
theorem finite_smooth_equal_dim_flat
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral A.left] [IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    (g : A ⟶ B) [IsDominant g.left]
    (V : B.left.Opens)
    (hfinite : IsFinite (g.left ∣_ V)) :
    Flat (g.left ∣_ V) := by
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme B.left := by
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk]
    intro y
    letI : Smooth B.hom := AlgebraicGeometry.SmoothOfRelativeDimension.smooth k B.hom
    have hreg : IsRegularLocalRing (B.left.presheaf.stalk y) :=
      TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth B.hom y
    letI := hreg
    constructor <;> infer_instance
  haveI : Smooth A.hom := AlgebraicGeometry.SmoothOfRelativeDimension.smooth k A.hom
  haveI : Smooth B.hom := AlgebraicGeometry.SmoothOfRelativeDimension.smooth k B.hom
  let U := g.left ⁻¹ᵁ V
  let f := g.left ∣_ V
  refine Flat.of_stalkMap f fun x ↦ ?_
  haveI : Smooth (U.ι ≫ A.hom) := by infer_instance
  haveI : Smooth (V.ι ≫ B.hom) := by infer_instance
  have hregS : IsRegularLocalRing (U.toScheme.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (U.ι ≫ A.hom) x
  have hregR : IsRegularLocalRing (V.toScheme.presheaf.stalk (f x)) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (V.ι ≫ B.hom) (f x)
  letI := hregS
  letI := hregR
  letI : Nonempty U.toScheme := ⟨x⟩
  letI : IsFinite f := hfinite
  haveI : IsIntegral U.toScheme := by infer_instance
  have hVne : (V : Set B.left).Nonempty := ⟨(f x).val, (f x).property⟩
  have hVdense : Dense (V : Set B.left) := V.2.dense hVne
  haveI : IsDominant f :=
    (AlgebraicGeometry.isDominant_morphismRestrict_iff g.left hVdense).mpr
      (inferInstance : IsDominant g.left)
  have hdimEq :
      ringKrullDim (U.toScheme.presheaf.stalk x) =
        ringKrullDim (V.toScheme.presheaf.stalk (f x)) :=
    AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_eq_of_locallyQuasiFinite f x
  exact f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt
    (f.quasiFiniteAt x) TauCeti.IsRegularLocalRing.isCohenMacaulay hdimEq

end HodgeAtoms
