module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.AlgebraicSurfaceOverField
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild1

public section
open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Vanishing of the cohomology of an invertible sheaf and its Serre dual above the surface dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.vanishing_above_dimension"]
theorem surfaceLineBundleVanishingAboveDimension
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (hS : AlgebraicSurfaceOverField S.scheme S.structureMap)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] :
    letI : S.scheme.Over (AlgebraicGeometry.Spec (.of ℂ)) := ⟨S.structureMap⟩
    letI : CategoryTheory.MonoidalCategory S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalCategory S.scheme.sheaf
    letI : CategoryTheory.MonoidalClosed S.scheme.Modules :=
      TauCeti.SheafOfModules.monoidalClosed S.scheme.sheaf
    let ΩS := AlgebraicGeometry.Scheme.relativeDifferentials ℂ S.scheme
    let ωS := (SheafOfModules.exteriorPower S.scheme.sheaf 2).obj ΩS
    let Mdual := (ihom M).obj (SheafOfModules.unit S.scheme.ringCatSheaf)
    let F := M
    let Fdual := TauCeti.SheafOfModules.tensorProduct S.scheme.sheaf ωS Mdual
    let H : S.scheme.Modules → ℤ → Type := fun G q =>
      if hq : 0 ≤ q then
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G q.toNat
      else Fin 0 → ℂ
    ∀ q : ℤ, 2 < q →
      Subsingleton (H F q) ∧ Subsingleton (H Fdual q) := by
  intro ΩS ωS Mdual F Fdual H q hq
  let _ := hS
  have hq0 : 0 ≤ q := by omega
  have hq2 : (2 : ℕ) < q.toNat := by omega
  have hvan : ∀ (G : S.scheme.Modules) [TauCeti.SheafOfModules.IsInvertible G],
      Subsingleton (H G q) := by
    intro G _
    simp only [H, hq0, ↓reduceDIte]
    have : G.IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree G
        ⟨TauCeti.SheafOfModules.IsInvertible.isLocallyFree G,
          TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := G)⟩
    have : IsProper S.structureMap := inferInstance
    have : AlgebraicGeometry.IsNoetherian S.scheme := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType S.structureMap
    obtain ⟨P⟩ := (inferInstance : IsProjective S.structureMap).nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    have : IsAffineHom P.immersion := inferInstance
    have : IsAffine (⊤_ Scheme.{0}) :=
      isAffine_of_isAffineHom (terminalIsTerminal.uniqueUpToIso specULiftZIsTerminal).hom
    have : IsAffineHom (terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
    let qProj : ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule
          (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)) :=
      pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule
          (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))))
    have : IsAffineHom qProj :=
      isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
    have : IsAffineHom (P.immersion ≫ qProj) := inferInstance
    exact (P.immersion ≫ qProj).subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj G
      (by rw [hSdim]; exact_mod_cast hq2)
  have hωinv : TauCeti.SheafOfModules.IsInvertible ωS :=
    HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible S
  have hMdual_inv : TauCeti.SheafOfModules.IsInvertible Mdual :=
    SheafOfModules.IsInvertible.dual M
  have hFdual_inv : TauCeti.SheafOfModules.IsInvertible Fdual :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct
  exact ⟨hvan F, hvan Fdual⟩

end HodgeAtoms

end
