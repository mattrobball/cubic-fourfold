module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_iso
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

namespace HodgeAtoms

universe u

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- If the relative differentials of a smooth genus-one curve over `ℂ` are trivial, then its
tangent determinant is trivial. -/
theorem tangentDeterminant_trivial_of_relativeDifferentials_iso_unit {X : Scheme.{0}}
    [X.Over Sℂ] [SmoothOfRelativeDimension 1 (X ↘ Sℂ)]
    (h : Nonempty (X.relativeDifferentials ℂ ≅ SheafOfModules.unit X.ringCatSheaf)) :
    Nonempty (tangentDeterminant (R := ℂ) (X := X) 1 ≅ InvertibleSheaf.trivial X) := by
  classical
  haveI : Smooth (X ↘ Sℂ) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨hrel⟩ := h
  obtain ⟨TX, hTX, hX⟩ := exists_tangentDeterminant_eq (R := ℂ) X 1
  rw [hX]
  let dualIso := SheafOfModules.dualIso (R := X.sheaf)
    (M := X.relativeDifferentials ℂ)
    (N := SheafOfModules.unit X.ringCatSheaf) hrel
  let unitDualIso : (ihom (𝟙_ X.Modules : X.Modules)).obj (𝟙_ X.Modules) ≅
      (𝟙_ X.Modules : X.Modules) :=
    TauCeti.ihomUnitIso (𝟙_ X.Modules) (𝟙_ X.Modules)
  let unitToFree : (𝟙_ X.Modules : X.Modules) ≅
      SheafOfModules.free (R := X.ringCatSheaf) PUnit :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (S := X.ringCatSheaf)).symm
  have hTXobj : TX.obj.obj =
      (ihom (X.relativeDifferentials ℂ)).obj (𝟙_ X.Modules) := by
    rw [congrArg (fun F : FiniteLocallyFreeSheaf X => F.obj) hTX,
      FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  let eDual : TX.obj.obj ≅
      (ihom (X.relativeDifferentials ℂ)).obj (𝟙_ X.Modules) := eqToIso hTXobj
  let efree : TX.obj.obj ≅ SheafOfModules.free (R := X.ringCatSheaf) PUnit :=
    eDual ≪≫ dualIso ≪≫ unitDualIso ≪≫ unitToFree
  let eExt : (SheafOfModules.exteriorPower X.sheaf 1).obj (TX.obj.obj) ≅
      SheafOfModules.free (R := X.ringCatSheaf) PUnit :=
    (SheafOfModules.exteriorPowerOneIso X.sheaf).app (TX.obj.obj) ≪≫ efree
  let eUnderlying : ((FiniteLocallyFreeSheaf.determinant X 1).obj TX).obj ≅
      (InvertibleSheaf.trivial X).obj :=
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj (X := X) (r := 1) TX) ≪≫
      eExt ≪≫ eqToIso (InvertibleSheaf.trivial_obj X).symm
  exact ⟨ObjectProperty.isoMk _ eUnderlying⟩

/-- For a fibre product over `Spec R` with smooth relative dimensions `m` and `n`, if the
tangent determinant of the first factor is trivial, then the tangent determinant of the product
is the pullback of the tangent determinant of the second factor. -/
theorem tangentDeterminant_of_pullback_trivial_left
    {R : Type u} [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
    [Z.Over (Spec (CommRingCat.of R))]
    (a : Z ⟶ X) (b : Z ⟶ Y)
    [a.IsOver (Spec (CommRingCat.of R))] [b.IsOver (Spec (CommRingCat.of R))]
    (hp : IsPullback a b (X ↘ Spec (CommRingCat.of R)) (Y ↘ Spec (CommRingCat.of R)))
    (m n : ℕ)
    [SmoothOfRelativeDimension m (X ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension (m + n) (Z ↘ Spec (CommRingCat.of R))]
    (hX : Nonempty (tangentDeterminant (R := R) (X := X) m ≅ InvertibleSheaf.trivial X)) :
    Nonempty (tangentDeterminant (R := R) (X := Z) (m + n) ≅
      (InvertibleSheaf.pullback b).obj (tangentDeterminant (R := R) (X := Y) n)) := by
  obtain ⟨eZ⟩ := tangentDeterminant_pullback_square R a b hp m n
  obtain ⟨eX⟩ := hX
  let eLeft : (InvertibleSheaf.pullback a).obj (tangentDeterminant (R := R) (X := X) m) ≅
      InvertibleSheaf.trivial Z :=
    (InvertibleSheaf.pullback a).mapIso eX ≪≫ InvertibleSheaf.pullbackTrivialIso a
  let eRight := (InvertibleSheaf.pullback b).obj (tangentDeterminant (R := R) (X := Y) n)
  exact ⟨eZ ≪≫ InvertibleSheaf.tensorProductCongrLeft eLeft ≪≫
    InvertibleSheaf.tensorTrivialLeftIso eRight⟩

/-- The affine line `Spec ℂ[X]` is smooth of relative dimension one over `Spec ℂ`. -/
theorem affineLine_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.SmoothOfRelativeDimension 1)]
  let toPoly : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun _ => Polynomial.X)
  let fromPoly : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
    Polynomial.aeval (MvPolynomial.X 0)
  let eAlg : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    AlgEquiv.ofAlgHom toPoly fromPoly (by
      apply AlgHom.toRingHom_injective
      apply Polynomial.ringHom_ext
      · intro c
        change toPoly (fromPoly (Polynomial.C c)) = Polynomial.C c
        rw [Polynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
      · simp [toPoly, fromPoly]) (by
      apply AlgHom.toRingHom_injective
      apply MvPolynomial.ringHom_ext
      · intro c
        have h0 : MvPolynomial.C c = algebraMap ℂ (MvPolynomial (Fin 1) ℂ) c := rfl
        change fromPoly (toPoly (MvPolynomial.C c)) = MvPolynomial.C c
        rw [h0, AlgHom.commutes, AlgHom.commutes]
      · intro i
        fin_cases i
        simp [toPoly, fromPoly])
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Polynomial ℂ) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) eAlg
  have hring : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ (Polynomial ℂ)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (R := ℂ) (S := Polynomial ℂ) 1).mpr hstd
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (by simpa using hring)

/-- The tangent determinant of the affine line `Spec ℂ[X]` over `ℂ` is trivial. -/
theorem tangentDeterminant_affineLine_trivial
    (hSmooth : SmoothOfRelativeDimension 1
      ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))).left ↘ Sℂ)) :
    let X := (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))).left
    Nonempty (@tangentDeterminant ℂ _ X _ 1 hSmooth ≅ InvertibleSheaf.trivial X) := by
  classical
  let A : CommRingCat := CommRingCat.of (Polynomial ℂ)
  let X : Scheme.{0} := Spec A
  haveI : SmoothOfRelativeDimension 1 (X ↘ Sℂ) := by
    change SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))
    exact affineLine_smoothOfRelativeDimension
  let eK : KaehlerDifferential (R := ℂ) (Polynomial ℂ) ≃ₗ[Polynomial ℂ] Polynomial ℂ :=
    KaehlerDifferential.polynomialEquiv (R := ℂ)
  let eMod : ModuleCat.of A (KaehlerDifferential (R := ℂ) (Polynomial ℂ)) ≅
      ModuleCat.of A (Polynomial ℂ) :=
    LinearEquiv.toModuleIso eK
  have hrel : Nonempty (X.relativeDifferentials ℂ ≅
      SheafOfModules.unit X.ringCatSheaf) := by
    exact ⟨TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso ℂ A ≪≫
      (AlgebraicGeometry.tilde.functor A).mapIso eMod ≪≫
      AlgebraicGeometry.tildeSelf (R := A)⟩
  exact tangentDeterminant_trivial_of_relativeDifferentials_iso_unit hrel

end HodgeAtoms
