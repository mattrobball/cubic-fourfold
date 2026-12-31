module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.AffineSections

public section
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry (specΓSectionsEquiv specΓSectionsEquiv_naturality)
open Stacks.AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms.Stack

/-- Over an affine chart, maps from a quasi-coherent module to any
module are determined freely by their action on global sections. -/
theorem coneSpecialization_affineHom {T : Scheme.{0}} [IsAffine T]
    (M N : T.Modules) [M.IsQuasicoherent] :
    ∃ e : (M ⟶ N) ≃ (Γ(M, ⊤) →ₗ[Γ(T, ⊤)] Γ(N, ⊤)),
      ∀ f s, e f s = f.app ⊤ s := by
  let P := Scheme.Modules.pushforward T.isoSpec.hom
  have : (P.obj M).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso T.isoSpec M
  let a : (M ⟶ N) ≃ (P.obj M ⟶ P.obj N) := (pushforwardEquivOfIso T.isoSpec).fullyFaithfulFunctor.homEquiv
  let b := Equiv.ofBijective _ (Scheme.Modules.moduleSpecΓFunctor_map_bijective (P.obj M) (P.obj N))
  let c : (moduleSpecΓFunctor.obj (P.obj M) →ₗ[Γ(T, ⊤)] moduleSpecΓFunctor.obj (P.obj N)) ≃ₗ[Γ(T, ⊤)] (Γ(M, ⊤) →ₗ[Γ(T, ⊤)] Γ(N, ⊤)) := (specΓSectionsEquiv T M).arrowCongr (specΓSectionsEquiv T N)
  refine ⟨((a.trans b).trans ModuleCat.homEquiv).trans c.toEquiv, fun f s => ?_⟩
  exact LinearMap.congr_fun (specΓSectionsEquiv_naturality f).symm s

end HodgeAtoms.Stack
