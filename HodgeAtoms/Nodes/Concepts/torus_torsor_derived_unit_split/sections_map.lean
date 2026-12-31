module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.functions_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The chart section comparisons given by evaluation at the identity
intertwine restriction with the global sections map on schemes. -/
theorem schemeChart_sections_map {X : StackInGroupoids.{u}}
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {A B : Scheme.{u}} (i : yoneda.obj A ⟶ V.V.obj) (j : yoneda.obj B ⟶ W.V.obj)
    (d : W ⟶ V) (π : B ⟶ A) (hπ : yoneda.map π ≫ i = j ≫ d.φ.hom) :
    let O := structureSheafCommRing X.toSchPseudofunctor
    let t := toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)
    ∀ (u : O.obj.obj (op V) ≃+* Γ(A, ⊤)) (v : O.obj.obj (op W) ≃+* Γ(B, ⊤)),
      (∀ a : globalFunctions V.V.obj, u (t.app (op V) a) =
        a.val (V.V.obj.elementsMk (op A) (i.app (op A) (𝟙 A)))) →
      (∀ a : globalFunctions W.V.obj, v (t.app (op W) a) =
        a.val (W.V.obj.elementsMk (op B) (j.app (op B) (𝟙 B)))) →
      Function.Surjective (t.app (op V)) →
      ∀ x, v (O.obj.map d.op x) = π.appTop.hom (u x) := by
  intro O t u v hu hv ht x
  obtain ⟨a, rfl⟩ := ht x
  have he : O.obj.map d.op (t.app (op V) a) = t.app (op W) (globalFunctionsMap d.φ.hom a) :=
    congrArg (fun p : (structurePresheaf X.toSchPseudofunctor).obj (op V) ⟶
      O.obj.obj (op W) => p.hom a) (t.naturality d.op).symm
  rw [he, hv, hu]
  exact schemeChart_functions_map j i d.φ.hom π hπ a

end HodgeAtoms.Stack
