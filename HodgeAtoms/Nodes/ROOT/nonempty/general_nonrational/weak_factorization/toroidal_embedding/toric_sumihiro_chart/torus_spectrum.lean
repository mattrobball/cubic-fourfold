module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.monomial_localization
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Geometry.Toric.Algebraic.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.TorusAction.Action
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.weight_support
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic

/-!
# The split torus and the dense torus of a cone as spectra of group algebras
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

local notation "𝐃[" G "]" => Scheme.asOver (Spec (CommRingCat.of (MonoidAlgebra ℂ G))) 𝐒

namespace HodgeAtoms

/-- The split torus over the complex numbers is the spectrum of the group algebra of its character
group, as a group scheme. -/
theorem exists_splitTorusOver_iso (idx : Type) [Finite idx] {M : Type} [AddCommGroup M]
    (L : M ≃+ (idx →₀ ℤ)) :
    ∃ e : (splitTorusOver 𝐒 idx).X ≅ 𝐃[Multiplicative M], IsMonHom e.hom := by
  let e₁ : TauCeti.SplitTorus.groupScheme ℂ idx ≅ (hopfSpec (CommRingCat.of ℂ)).obj
      (Opposite.op (CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative M)))) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup idx)) ≪≫
    (hopfSpec (CommRingCat.of ℂ)).mapIso (CommHopfAlgCat.isoMk
      (MonoidAlgebra.domCongrBialgEquiv ℂ ℂ L.toMultiplicative)).op
  let e₂ := splitTorusOverSpecIso ℂ idx ≪≫ e₁
  exact ⟨(Grp.forget (Over 𝐒)).mapIso e₂, show IsMonHom e₂.hom.hom.hom from inferInstance⟩

/-- The dense torus of an affine toric scheme is the spectrum of the group algebra of the character
lattice, as a group scheme. -/
theorem exists_denseTorusScheme_iso {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) :
    ∃ e : 𝐃[Multiplicative (N →+ ℤ)] ≅ (TauCeti.Toric.denseTorusScheme hi).asOver 𝐒,
      IsMonHom e.hom ∧ e.hom.left = Spec.map (CommRingCat.ofHom
        (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi (⊥ : PointedCone ℝ V))).toRingHom) := by
  let φ := MonoidAlgebra.domCongrBialgEquiv ℂ ℂ
    (TauCeti.Toric.denseTorusDualEquiv hi).toMultiplicative
  let e₁ := (bialgSpec (CommRingCat.of ℂ)).mapIso (CommBialgCat.isoMk φ).op
  refine ⟨(Mon.forget (Over 𝐒)).mapIso e₁, show IsMonHom e₁.hom.hom from inferInstance, ?_⟩
  show Spec.map (CommRingCat.ofHom (φ : MonoidAlgebra ℂ (Multiplicative
    (TauCeti.Toric.dualSemigroup hi (⊥ : PointedCone ℝ V))) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (N →+ ℤ))).toRingHom) = _
  refine congrArg (fun k : MonoidAlgebra ℂ (Multiplicative (TauCeti.Toric.dualSemigroup hi
    (⊥ : PointedCone ℝ V))) →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) =>
      Spec.map (CommRingCat.ofHom k.toRingHom)) ?_
  apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
  intro m
  rw [submonoidAlgebraMap_single]
  refine (MonoidAlgebra.domCongr_single _ _ _).trans ?_
  congr 1
  exact congrArg Multiplicative.ofAdd (TauCeti.Toric.denseTorusDualEquiv_apply hi m.toAdd)

/-- The open immersion of the dense torus in an affine toric scheme corresponds to the inclusion of
the ring of the dual semigroup in the group algebra of the character lattice. -/
theorem specMap_submonoidAlgebraMap_comp_face {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : (⊥ : PointedCone ℝ V).IsFaceOf σ) :
    Spec.map (CommRingCat.ofHom (submonoidAlgebraMap
        (TauCeti.Toric.dualSemigroup hi (⊥ : PointedCone ℝ V))).toRingHom) ≫
        TauCeti.Toric.faceAffineToricSchemeMap hi hσ =
      Spec.map (CommRingCat.ofHom
        (submonoidAlgebraMap (TauCeti.Toric.dualSemigroup hi σ)).toRingHom) := by
  rw [TauCeti.Toric.faceAffineToricSchemeMap_def, ← Spec.map_comp]
  refine congrArg (fun k : MonoidAlgebra ℂ (Multiplicative (TauCeti.Toric.dualSemigroup hi σ))
    →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) => Spec.map (CommRingCat.ofHom k.toRingHom))
    (a₁ := (submonoidAlgebraMap _).comp (TauCeti.Toric.faceAffineCoordinateRingMap hi hσ)) ?_
  apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
  intro m
  rw [AlgHom.comp_apply, submonoidAlgebraMap_single]
  refine (congrArg _ (TauCeti.Toric.faceAffineCoordinateRingMap_single hi hσ m.toAdd 1)).trans ?_
  exact submonoidAlgebraMap_single _ _ _

end HodgeAtoms
