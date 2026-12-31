module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_descent
import HodgeAtoms.Nodes.def.qrr_flow.grr.projective_ambient_smooth.pullback_sections_closed
import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On an affine ambient scheme every conormal frame lifts to equations. -/
theorem coneSpecialization_frameLifts {P U : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] {σ : Type}
    (w : σ → Γ(i.conormal.obj, ⊤)) :
    ∃ v : σ → Γ(i.ker.sheaf, ⊤), ∀ j, w j = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ (v j)) := by
  let e := (Scheme.Modules.sectionsFunctor (⊤ : U.Opens)).mapIso i.conormalObjIsoPullbackKer
  have h := surjective_pullbackSectionsLE_top_of_isClosedImmersion i i.ker.sheaf
  choose v hv using fun j => h (e.hom (w j))
  refine ⟨v,fun j => ?_⟩
  have ht := hv j
  rw [Scheme.Hom.pullbackSectionsLE_top] at ht
  change w j = e.inv _
  rw [ht]
  exact (ConcreteCategory.congr_hom e.hom_inv_id (w j)).symm

end HodgeAtoms.Stack
