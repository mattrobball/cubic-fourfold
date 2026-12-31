module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_descent
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.QuasiAffine
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.OpenImmersionStalkCriterion
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.MilnorChainLocalization

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- For two standard pairs `a₁` of rank `r₁` and stage `s` and `a₂` of rank `r₂` and stage `m`,
and a homomorphism `φ` of split tori, there is a scheme `R` over the quotient `B₁` of `a₁`
with an algebraic associated-bundle structure for the action of `GTor(r₁)` on the torsor `U₂`
of `a₂` through `φ`. -/
theorem exists_torusBorelRoof_associatedBundle
    (r₁ r₂ : ℕ) (v₁ d₁ v₂ d₂ : ℤ) (s m : ℕ)
    (hc₁ : d₁ - v₁ < ((s + 1 : ℕ) : ℤ))
    (hc₂ : d₂ - v₂ < ((m + 1 : ℕ) : ℤ))
    (φ : GTor(r₁) ⟶ GTor(r₂)) :
    let a₁ := Stack.mkStandardStablePair (k := ℂ) (r := r₁) v₁ d₁ (s + 1) hc₁
    let a₂ := Stack.mkStandardStablePair (k := ℂ) (r := r₂) v₂ d₂ (m + 1) hc₂
    letI := a₁.pair.torsorObject.act
    letI := a₂.pair.torsorObject.act
    ∃ (R : Over a₁.pair.quotient.left)
      (cover : a₁.pair.torsorObject.E ⊗ a₂.pair.torsorObject.E ⟶
        (Over.map a₁.pair.quotient.hom).obj R),
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (GTor(r₁)).X) (X := a₁.pair.torsorObject.E))
        ((φ.hom.hom ▷ a₂.pair.torsorObject.E) ≫
          ModObj.smul (M := (GTor(r₂)).X) (X := a₂.pair.torsorObject.E))
        a₁.pair.torsorObject.π R cover := by
  classical
  dsimp only
  let a₁ := Stack.mkStandardStablePair (k := ℂ) (r := r₁) v₁ d₁ (s + 1) hc₁
  let a₂ := Stack.mkStandardStablePair (k := ℂ) (r := r₂) v₂ d₂ (m + 1) hc₂
  letI := a₁.pair.action
  letI := a₂.pair.action
  letI := a₁.pair.torsorObject.act
  letI := a₂.pair.torsorObject.act
  have hXq : Stacks.AlgebraicGeometry.IsQuasiAffineHom a₂.pair.torsorObject.E.hom := by
    change Stacks.AlgebraicGeometry.IsQuasiAffineHom a₂.pair.openTorsor.E.hom
    haveI : AlgebraicGeometry.IsAffine S := AlgebraicGeometry.isAffine_Spec (CommRingCat.of ℂ)
    have hcomp : a₂.pair.openTorsor.E.hom =
        a₂.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{0} (Fin a₂.pair.dimension)) S ↘ S) :=
      (Over.w a₂.pair.openTorsor.eps).symm
    rw [hcomp]
    haveI : AlgebraicGeometry.IsOpenImmersion a₂.pair.openTorsor.eps.left :=
      a₂.pair.isOpen
    haveI : AlgebraicGeometry.Scheme.IsQuasiAffine
        (Over.mk (AffineSpace (ULift.{0} (Fin a₂.pair.dimension)) S ↘ S)).left := by
      change AlgebraicGeometry.Scheme.IsQuasiAffine
        (AffineSpace (ULift.{0} (Fin a₂.pair.dimension)) S)
      infer_instance
    haveI hXc : CompactSpace a₂.pair.openTorsor.E.left := by
      have hπaff : IsAffineHom (a₂.pair.openTorsor.π).left :=
        Stack.fppfTorsor_isAffineHom (G := (GTor(r₂)).X) a₂.pair.openTorsor.π
      haveI : AlgebraicGeometry.IsAffineHom (a₂.pair.openTorsor.π).left := hπaff
      have hπqc : QuasiCompact (a₂.pair.openTorsor.π).left := by infer_instance
      have hBqc : QuasiCompact a₂.pair.quotient.hom := a₂.pair.quasiCompact
      have hcompqc : QuasiCompact
          ((a₂.pair.openTorsor.π).left ≫ a₂.pair.quotient.hom) := by infer_instance
      have hScompact : CompactSpace S := by infer_instance
      exact @QuasiCompact.compactSpace_of_compactSpace _ _
        ((a₂.pair.openTorsor.π).left ≫ a₂.pair.quotient.hom) hcompqc hScompact
    have hXq' : AlgebraicGeometry.Scheme.IsQuasiAffine a₂.pair.openTorsor.E.left :=
      AlgebraicGeometry.Scheme.IsQuasiAffine.of_isImmersion
        a₂.pair.openTorsor.eps.left
    rw [Stacks.AlgebraicGeometry.isQuasiAffineHom_iff_isQuasiAffine]
    exact hXq'
  letI : ModObj (M := (GTor(r₁)).X) a₂.pair.torsorObject.E :=
    Mod.scalarRestriction φ.hom.hom a₂.pair.torsorObject.E
  refine exists_associatedBundle_of_isQuasiAffine (G := (GTor(r₁)).X)
    (U := a₁.pair.torsorObject.E) (B := a₁.pair.quotient)
    (X := a₂.pair.torsorObject.E) (π := a₁.pair.torsorObject.π) ?_
  exact hXq

end HodgeAtoms
