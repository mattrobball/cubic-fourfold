module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- An equivariant map of torsors along a change of group induces a unique base map. -/
theorem torsor_map_of_equivariant {S : Scheme.{u}}
    {G H U V B C : Over S}
    [GrpObj G] [GrpObj H] [ModObj G U] [ModObj H V]
    {πU : U ⟶ B} {πV : V ⟶ C}
    [Stack.IsFppfGTorsor (G := G) πU]
    [Stack.IsFppfGTorsor (G := H) πV]
    {p : G ⟶ H} {i : U ⟶ V}
    (hi : (p ⊗ₘ i) ≫ γ[H, V] = γ[G, U] ≫ i) :
    ∃! j : B ⟶ C, i ≫ πV = πU ≫ j := by
  have h : γ[G, U] ≫ i ≫ πV = snd G U ≫ i ≫ πV := by
    rw [← Category.assoc, ← hi, Category.assoc,
      Stack.IsFppfGTorsor.actOver (G := H) (π := πV)]
    simp
  obtain ⟨j,hj,hu⟩ := Stack.IsFppfGTorsor.existsUnique_descend (G := G) πU (i ≫ πV) h
  exact ⟨j,hj.symm,fun k hk => hu k hk.symm⟩

end HodgeAtoms
