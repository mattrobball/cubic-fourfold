module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.whitney

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
/-- Multiplicativity of the localized top Chern cap for extensions. -/
theorem bigJFixed_exact_cap (X : AffineEquivariantDMStack k r)
    (A E B : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X)
    (m n : ℕ)
    (ha₀ : ∀ x, ∀ t : x.base, (A.pullback x).rank t = m)
    (hb₀ : ∀ x, ∀ t : x.base, (B.pullback x).rank t = n)
    (he₀ : ∀ x, ∀ t : x.base, (E.pullback x).rank t = m + n)
    (hex : ∀ (Y : StackOver (Spec (CommRingCat.of k))) (_ : IsSeparatedDMFiniteType Y)
        (p : StackInGroupoids.Hom Y.X (stackActionQuotient Tgrp X.stack X.action).X),
      let P := stackFiniteLocallyFree_pullback p A
      let Q := stackFiniteLocallyFree_pullback p E
      let R := stackFiniteLocallyFree_pullback p B
      ∃ (f : stackFiniteLocallyFree_toEtale P ⟶ stackFiniteLocallyFree_toEtale Q)
        (g : stackFiniteLocallyFree_toEtale Q ⟶ stackFiniteLocallyFree_toEtale R)
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact)
    : localizedEquivariantChernCap X E (m + n) =
      localizedEquivariantChernCap X A m * localizedEquivariantChernCap X B n := by
  refine Eq.trans ?_ (localizedTopChernCap_biprod X A B m n ha₀ hb₀)
  rw [localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq]
  apply congrArg (localizedEquivariantChowCap X)
  have h := congrArg Subtype.val (bigJFixed_whitney X A E B m n ha₀ hb₀ he₀ hex (m+n))
  exact Subtype.ext h

end HodgeAtoms.Stack
