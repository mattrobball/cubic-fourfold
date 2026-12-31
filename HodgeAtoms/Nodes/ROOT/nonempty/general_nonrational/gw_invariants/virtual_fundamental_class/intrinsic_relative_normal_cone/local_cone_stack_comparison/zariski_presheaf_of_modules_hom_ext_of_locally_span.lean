module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Two morphisms of presheaves of modules on the Zariski opens of a scheme, with target a
sheaf, are equal once they agree on a family of sections that spans every section of the
source near each point. -/
@[blueprint "zariski_presheaf_of_modules_hom_ext_of_locally_span"]
theorem presheafOfModules_hom_ext_of_locally_span {P : Scheme.{u}}
    {E F : PresheafOfModules.{u + 1} P.ringCatSheaf.obj}
    (hF : Presheaf.IsSheaf (Opens.grothendieckTopology P) F.presheaf)
    (S : ∀ U : P.Opens, Set (E.obj (op U)))
    (h₁ h₂ : E ⟶ F) (hfix : ∀ (U : P.Opens), ∀ z ∈ S U, h₁.app (op U) z = h₂.app (op U) z)
    (hloc : ∀ (U : P.Opens) (z : E.obj (op U)), ∀ p ∈ U, ∃ (V : P.Opens) (hVU : V ≤ U),
      p ∈ V ∧ E.map (homOfLE hVU).op z ∈ Submodule.span (P.ringCatSheaf.obj.obj (op V)) (S V)) :
    h₁ = h₂ := by
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  ext z
  change h₁.app (op U) z = h₂.app (op U) z
  let G : TopCat.Sheaf AddCommGrpCat.{u + 1} P := ⟨F.presheaf, hF⟩
  choose V hVU hpV hspan using hloc U z
  let W : U → P.Opens := fun p => V p.1 p.2
  refine G.eq_of_locally_eq' W U (fun p => homOfLE (hVU p.1 p.2)) ?_
    (h₁.app (op U) z) (h₂.app (op U) z) ?_
  · intro p hp
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨p, hp⟩, hpV p hp⟩
  · intro p
    change F.map (homOfLE (hVU p.1 p.2)).op (h₁.app (op U) z) =
      F.map (homOfLE (hVU p.1 p.2)).op (h₂.app (op U) z)
    rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
    exact LinearMap.eqOn_span (f := (h₁.app (op (V p.1 p.2))).hom)
      (g := (h₂.app (op (V p.1 p.2))).hom) (fun y hy => hfix _ y hy) (hspan p.1 p.2)

end HodgeAtoms.Stack
