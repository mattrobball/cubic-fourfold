module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction.api
import all HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- From a restricted moving Euler correction, extract the equivariant presentation and
the moving weight bundle presentations of its two terms. -/
theorem fixedFamilyMovingData {k : Type u} [Field k] (r : ℕ) {S : Scheme.{u}}
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (OnBase F))
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (X : AffineEquivariantDMStack k r)
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow X)
    (h : RestrictedMovingEulerCorrection r F hF E desc X π y x) :
    ∃ (V : EquivariantVectorBundlePresentation
        (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1) E desc)
      (N₁ : MovingWeightBundlePresentation r F hF.1 (V.complex.X (-1))
        (V.quasicoherent (-1)) (V.lin (-1)))
      (N₀ : MovingWeightBundlePresentation r F hF.1 (V.complex.X 0)
        (V.quasicoherent 0) (V.lin 0)),
      ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l) := by
  obtain ⟨V, hVvan, hRatio⟩ :=
    (restrictedMovingEulerCorrection_iff r F hF E desc X π y x).mp h
  obtain ⟨N₁, N₀, -⟩ := hRatio
  exact ⟨V, N₁, N₀, hVvan⟩

/-- The rank clause of the moving sequence. -/
theorem fixedFamilyMovingSequenceRank (X : AffineEquivariantDMStack ℂ 1)
    {Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))) X.stack X.action).X Z)
    {Idx : Type} (l : List Idx) (V : Idx → StackFiniteLocallyFreeModule Z)
    (d : Idx → ℕ) (χ : Idx → ULift (Fin 1) →₀ ℤ)
    (E B : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))) X.stack X.action).X)
    {e b : ℕ} (h : bigJFixedMovingSequence X p l V d χ E B e b) :
    e = (l.map d).sum + b :=
  h.2.1

end HodgeAtoms
