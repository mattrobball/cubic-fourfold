module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Finiteness and projectivity of sections transfer along an isomorphism from a
universe-lifted Zariski presheaf of modules. -/
@[blueprint "ulift_finite_projective_sections_of_iso"]
theorem uliftFiniteProjectiveSectionsOfIso
    {P : Scheme.{u}} {Ω : P.Modules}
    {M : PresheafOfModules.{u + 1} P.ringCatSheaf.obj}
    (e : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅ M)
    (U : P.Opens)
    (hM : Module.Finite ↑(P.ringCatSheaf.obj.obj (op U)) ↑(M.obj (op U)) ∧
      Module.Projective ↑(P.ringCatSheaf.obj.obj (op U)) ↑(M.obj (op U))) :
    Module.Finite ↑(P.ringCatSheaf.obj.obj (op U)) ↑(Ω.val.obj (op U)) ∧
      Module.Projective ↑(P.ringCatSheaf.obj.obj (op U)) ↑(Ω.val.obj (op U)) := by
  have h1 : e.hom.app (op U) ≫ e.inv.app (op U) = 𝟙 _ :=
    congrArg (fun f => f.app (op U)) e.hom_inv_id
  have h2 : e.inv.app (op U) ≫ e.hom.app (op U) = 𝟙 _ :=
    congrArg (fun f => f.app (op U)) e.inv_hom_id
  let eU : (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val).obj (op U) ≅
      M.obj (op U) := ⟨e.hom.app (op U), e.inv.app (op U), h1, h2⟩
  let φ : ↑(Ω.val.obj (op U)) ≃ₗ[↑(P.ringCatSheaf.obj.obj (op U))] ↑(M.obj (op U)) :=
    ULift.moduleEquiv.symm.trans eU.toLinearEquiv
  refine ⟨(Module.Finite.equiv_iff φ).mpr hM.1, ?_⟩
  haveI : Module.Projective ↑(P.ringCatSheaf.obj.obj (op U)) ↑(M.obj (op U)) := hM.2
  exact Module.Projective.of_equiv' φ.symm

end HodgeAtoms.Stack
