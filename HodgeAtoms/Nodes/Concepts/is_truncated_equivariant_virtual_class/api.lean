module

public import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class
import all HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.quotient_point
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point

/-!
# Properties of the equivariant virtual class of a truncated obstruction arrow
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack

/-- An equivariant Chow class is a virtual class of a truncated obstruction arrow exactly when the arrow
descends to a compatible family of theories on the mixed spaces of the good pairs stable in some lower
degree whose virtual classes are the values of the class. -/
theorem isTruncatedEquivariantVirtualClass_iff {k : Type} [Field k] {r : ℕ}
    (Z : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := Tor(k, r).X) Z.toStackOver.X Z.toStackOver.toBase)
    (C : RelativeDmCotangentPresentation Z.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules Z.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Z.isDM.1 hPt(k)))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X Z.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (v : ℤ) (z : EquivariantChowGroup Z v) :
    IsTruncatedEquivariantVirtualClass Z act C φ desc v z ↔
  ∃ (r₁ r₀ : ℕ) (hv : v = 0 + (r₀ : ℤ) - r₁) (i : ℤ) (hi : i ≤ v)
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
      (stackActionQuotientForget Tor(k, r) Z.stack Z.action)) (Z.comparisons i) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A),
    IsTruncatedMixedObstructionDescent Z act C φ desc A ∧
    ∀ a : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension,
      z.val ⟨a.codim, lt_of_le_of_lt (sub_le_sub_left hi _) a.stableRange, a.pair, a.classifying,
          a.classifies⟩ =
        rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tor(k, r) Z.stack Z.action)).X)
          (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + a.pair.dimension - r by omega)
          (behrendFantechiVirtualClass ((Z.comparisons i).mixedDM a) (A.stageBase a)
            (A.diagram.stage a) (A.stage a) (H.stage a)) :=
  Iff.rfl

/-- The value of the equivariant virtual class of a compatible family of theories at a good pair is the
virtual class of the theory on the mixed space of the pair. -/
theorem equivariantChowGroup_val_of_virtualClass {k : Type} [Field k] {r : ℕ}
    (Z : AffineEquivariantDMStack k r) {v : ℤ} {r₁ r₀ : ℕ} (hv : v = 0 + (r₀ : ℤ) - r₁)
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget Tor(k, r) Z.stack Z.action)}
    (A : EdidinGrahamCompatibleObstructionTheories D (Z.comparisons v) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A) (z : EquivariantChowGroup Z v)
    (hz : HEq z (tequivariantVirtualFundamentalClass hv A H))
    (a : EdidinGrahamStablePair (K := k) r v Z.toStackOver.chowDimension) :
    z.val a =
      rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tor(k, r) Z.stack Z.action)).X)
        (show (0 + (a.pair.dimension : ℤ) - r) + (r₀ : ℤ) - r₁ = v + a.pair.dimension - r by omega)
        (behrendFantechiVirtualClass ((Z.comparisons v).mixedDM a) (A.stageBase a)
          (A.diagram.stage a) (A.stage a) (H.stage a)) := by
  have val_eq : ∀ {M : Type _} [AddCommGroup M] [Module ℚ M] {P Q : Submodule ℚ M} (_ : P = Q)
      {x : P} {y : Q}, HEq x y → x.val = y.val := by
    intro M _ _ P Q h x y hxy
    subst h
    rw [eq_of_heq hxy]
  by_cases hX : Nonempty (GeometricPoint Z.toStackOver.X)
  · exact (congrFun (val_eq (equivariantChowGroup_eq_of_nonempty Z v hX) hz) a).trans
      (tequivariantVirtualFundamentalClass_val hv A H a)
  · have hn : ¬ Nonempty (GeometricPoint
        (a.mixed (stackActionQuotientForget Tor(k, r) Z.stack Z.action)).X) := by
      rintro ⟨pt⟩
      exact hX (nonempty_geometricPoint_of_quotient Z
        ⟨⟨pt.K, pt.point ≫ (a.toQuotient (stackActionQuotientForget Tor(k, r) Z.stack Z.action)).left⟩⟩)
    exact @Subsingleton.elim _ (@rationalChowGroup_subsingleton_of_isEmpty _ _
      (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn)) _ _

/-- The equivariant virtual class of a compatible family of theories which is given in the virtual
dimension and descends a truncated obstruction arrow is a virtual class of this arrow. -/
theorem isTruncatedEquivariantVirtualClass_of_family {k : Type} [Field k] {r : ℕ}
    (Z : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := Tor(k, r).X) Z.toStackOver.X Z.toStackOver.toBase)
    (C : RelativeDmCotangentPresentation Z.toStackOver.toBase)
    {K : DerivedCategory (DifferentialStackModules Z.toStackOver.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject Z.isDM.1 hPt(k)))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X Z.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
      (smallEtaleHasDerivedCategory _))
    {v : ℤ} {r₁ r₀ : ℕ} (hv : v = 0 + (r₀ : ℤ) - r₁)
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces
      (stackActionQuotientForget Tor(k, r) Z.stack Z.action)) (Z.comparisons v) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A)
    (trunc : IsTruncatedMixedObstructionDescent Z act C φ desc A) (z : EquivariantChowGroup Z v)
    (hz : HEq z (tequivariantVirtualFundamentalClass hv A H)) :
    IsTruncatedEquivariantVirtualClass Z act C φ desc v z := by
  exact (isTruncatedEquivariantVirtualClass_iff Z act C φ desc v z).mpr
    ⟨r₁, r₀, hv, v, le_rfl, A, H, trunc, equivariantChowGroup_val_of_virtualClass Z hv A H z hz⟩

end HodgeAtoms
