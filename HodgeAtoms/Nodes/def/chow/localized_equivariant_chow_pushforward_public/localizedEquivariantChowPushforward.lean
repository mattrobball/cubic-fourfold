module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)


/-- Proper pushforward on equivariant Chow homology after character localization. -/
@[blueprint "localized_equivariant_chow_pushforward"]
def localizedEquivariantChowPushforward (X Y : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f)) :
    LocalizedEquivariantChow X →ₗ[Localization (equivariantChowDenominators.{u} r)]
      LocalizedEquivariantChow Y := by
  letI := Module.compHom (CHT X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  letI := Module.compHom (CHT Y)
    ((equivariantOpCap Y).comp (equivariantChowCoefficientMap Y)).toRingHom
  let push := equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf)
  let pushR : CHT X →ₗ[EquivariantChowCoefficients.{u} r] CHT Y :=
    { toFun := push
      map_add' := push.map_add
      map_smul' := by
        intro a x
        change push (equivariantOpCap X (equivariantChowCoefficientMap X a) x) =
          equivariantOpCap Y (equivariantChowCoefficientMap Y a) (push x)
        rw [← equivariantChowCoefficientMap_pullback X Y f a]
        exact (equivariantChowProperCap X Y f hf (equivariantChowCoefficientMap Y a) x).symm }
  exact LocalizedEquivariantChow.baseChange X Y pushR

end HodgeAtoms.Stack
