module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

/-!
# The two structure sheaves of `X_et` agree

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`structureSheafComparison` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a stack in groupoids `X`, the underlying sheaf of rings of the sheaf of commutative
rings `structureSheafCommRing X` is isomorphic to the ring-valued structure sheaf
`structureSheaf X`, via the sheafification units (both sheafify the structure presheaf, which is
already a sheaf). -/
@[blueprint "def.stack_layer.users.relative_duality.structure_sheaf_comparison"]
def structureSheafComparison (X : StackInGroupoids.{u}) :
    (sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (structureSheafCommRing X.toSchPseudofunctor) ≅ structureSheaf X.toSchPseudofunctor := by
  have hc : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) (private_decl% (structurePresheaf_isSheaf X))
  let ic := CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor) hc
  let ir := CategoryTheory.isoSheafify (etaleTopology X.toSchPseudofunctor)
    (private_decl% (structurePresheaf_isSheaf X))
  let mid : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1} :=
    ⟨_, private_decl% (structurePresheaf_isSheaf X)⟩
  let a : (sheafCompose (etaleTopology X.toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (structureSheafCommRing X.toSchPseudofunctor) ≅ mid := ObjectProperty.isoMk _
    (((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
      ic).symm
  let b : mid ≅ structureSheaf X.toSchPseudofunctor := ObjectProperty.isoMk _ ir
  exact a ≪≫ b

end HodgeAtoms.Stack
