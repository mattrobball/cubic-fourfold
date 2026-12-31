module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# The structure sheaf of the big fppf site of a stack

For a pseudofunctor `X` on all schemes with groupoid fibres, the sheaf of commutative rings
`(T, x) ↦ Γ(T, 𝒪_T)` on the big fppf site of `X` (the Grothendieck construction of `X` with the
topology induced from the fppf topology on schemes).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack.StackBigFlatSite

/-- The structure sheaf `𝒪_{X_fl}` of the big fppf site of `X`: the presheaf
`(T, x) ↦ Γ(T, 𝒪_T)`, a sheaf by `structurePresheaf_isSheaf`. -/
@[blueprint "def.stack_layer.users.normal_cone.structure_sheaf"]
def structureSheaf (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X) :
    Sheaf ((Pseudofunctor.CoGrothendieck.forget X).restrictedTopology Scheme.fppfTopology)
      CommRingCat.{u} :=
  ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ Scheme.Γ, private_decl% (structurePresheaf_isSheaf X hX)⟩

/-- The structure sheaf of the big fppf site at `op S` is global functions on the
underlying scheme of `S`. -/
theorem structureSheaf_obj_op (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    (S : Pseudofunctor.CoGrothendieck X) :
    (structureSheaf X hX).obj.obj (op S) =
      Scheme.Γ.obj (op ((Pseudofunctor.CoGrothendieck.forget X).obj S)) :=
  rfl

/-- The structure sheaf map along `φ.op` is restriction of global functions along the
underlying scheme map of `φ`. -/
theorem structureSheaf_map_op (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    {S T : Pseudofunctor.CoGrothendieck X} (φ : S ⟶ T) :
    (structureSheaf X hX).obj.map φ.op =
      Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget X).map φ).op :=
  rfl

end HodgeAtoms.Stack.StackBigFlatSite
