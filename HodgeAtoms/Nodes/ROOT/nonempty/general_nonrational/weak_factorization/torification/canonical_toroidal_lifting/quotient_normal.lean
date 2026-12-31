module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.tangent_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.torus_geometrically_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

/-!
# Good quotients of normal varieties by the multiplicative group are normal
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁

/-- The multiplicative group over `ℂ` is smooth and geometrically irreducible. -/
theorem smooth_and_geometricallyIrreducible_multiplicativeGroupScheme :
    Smooth (𝔾).hom ∧ GeometricallyIrreducible (𝔾).hom := by
  have h1 : Smooth (𝐆).hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have h2 : GeometricallyIrreducible (𝐆).hom := torus_geometricallyIrreducible
  have hiso := isIso_gmToSplit ℂ
  have h3 : IsIso ((Grp.forget (Over 𝐒)).map (gmHom)) := inferInstance
  have h4 : IsIso (gmHom).hom.hom := h3
  have h5 : IsIso (gmHom).hom.hom.left := inferInstance
  have h6 : (gmHom).hom.hom.left ≫ (𝐆).hom = (𝔾).hom := Over.w _
  have h7 : IsPullback (gmHom).hom.hom.left (𝔾).hom (𝐆).hom (𝟙 𝐒) :=
    IsPullback.of_horiz_isIso ⟨h6.trans (Category.comp_id _).symm⟩
  exact ⟨MorphismProperty.of_isPullback h7 h1, MorphismProperty.of_isPullback h7 h2⟩

/-- An affine good quotient of a normal variety over `ℂ` by the multiplicative group is normal. -/
theorem isNormal_of_affineGoodQuotient_multiplicativeGroupScheme
    (W Y : Over (Spec (CommRingCat.of ℂ))) [IsIntegral W.left] [IsIntegral Y.left]
    (normal : ∀ x : W.left, IsIntegrallyClosed (W.left.presheaf.stalk x))
    [ModObj (Grp.X (multiplicativeGroupScheme ℂ)) W] (p : W ⟶ Y)
    (hp : γ[𝔾, W] ≫ p = snd 𝔾 W ≫ p) (hgood : affineGoodQuotient 𝔾 W Y inferInstance p hp) :
    Stacks.AlgebraicGeometry.IsNormal Y.left := by
  obtain ⟨_, _⟩ := smooth_and_geometricallyIrreducible_multiplicativeGroupScheme
  exact ⟨fun _ => inferInstance, fun z =>
    isIntegrallyClosed_stalk_of_affineGoodQuotient 𝔾 W Y normal p hp hgood z⟩

end HodgeAtoms
