module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import all HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sectionwise

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The sectionwise form of the invariant-sheaf condition of an affine good quotient:
sections of the target over any open inject into the sections of the source over the
preimage, and every section of the source over the preimage on which the action and the
second projection agree comes from the target. -/
@[blueprint "def.affine_good_quotient_gm.affine_good_quotient.sectionwise"]
theorem affineGoodQuotient_sectionwise
    {S : Scheme.{u}} (G W : Over S) [GrpObj G] [ModObj G W]
    (U : Over S) (qW : W ⟶ U)
    (hinv : (γ[G, W]).left ≫ qW.left = (snd G W).left ≫ qW.left)
    (hGood : HodgeAtoms.affineGoodQuotient G W U inferInstance qW (by
      ext
      exact hinv)) :
    ∀ (O : U.left.Opens), Function.Injective (qW.left.app O) ∧
      ∀ (s : Γ(W.left, qW.left ⁻¹ᵁ O)),
        ((γ[G, W]).left.app (qW.left ⁻¹ᵁ O)) s =
          ((snd G W).left.appLE (qW.left ⁻¹ᵁ O) _
            (le_of_eq (congrArg (fun h : (G ⊗ W).left ⟶ U.left => h ⁻¹ᵁ O) hinv))) s →
        ∃ t : Γ(U.left, O), (qW.left.app O) t = s :=
  invariantFunctions_sectionwise G W U qW hinv hGood.2.2

/-- An affine good quotient has a surjective quotient morphism. -/
@[blueprint "def.affine_good_quotient_gm.affine_good_quotient.surjective"]
theorem affineGoodQuotient_surjective
    {S : Scheme.{u}} (G W : Over S) [GrpObj G] [ModObj G W]
    (U : Over S) (qW : W ⟶ U)
    (hinv : (γ[G, W]).left ≫ qW.left = (snd G W).left ≫ qW.left)
    (hGood : HodgeAtoms.affineGoodQuotient G W U inferInstance qW (by
      ext
      exact hinv)) :
    Surjective qW.left := by
  obtain ⟨_, hSurj, _⟩ := hGood
  exact hSurj

end HodgeAtoms
