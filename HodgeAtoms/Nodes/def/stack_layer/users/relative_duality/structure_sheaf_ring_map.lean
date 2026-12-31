module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_ring_laws

/-!
# The structure-sheaf ring map `O_X ⟶ g_et,* O_{X'}`

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`structureSheafRingMap` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `g : X' ⟶ X` of Deligne–Mumford stacks, the morphism of sheaves of commutative
rings `β_g : O_X ⟶ g_et,* O_{X'}`: a global function `s` on an object `V` of `X_et` goes to the
morphism from the section-pair sheaf `u_g(V)` whose value at `W` on a section pair `(φ, α)` is
`φ^* s`; it is the sheafification transpose of this sectionwise ring map on the structure
presheaf. -/
@[blueprint "def.stack_layer.users.relative_duality.structure_sheaf_ring_map"]
def structureSheafRingMap {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    structureSheafCommRing X.toSchPseudofunctor ⟶
      (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
        (structureSheafCommRing X'.toSchPseudofunctor) := by
  let T := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
    (structureSheafCommRing X'.toSchPseudofunctor)
  let η : structurePresheaf X.toSchPseudofunctor ⟶ T.obj := {
    app := fun V => by
      letI : CommRing (T.obj.obj V) := (T.obj.obj V).commRing
      exact @CommRingCat.ofHom ((structurePresheaf X.toSchPseudofunctor).obj V) (T.obj.obj V)
        ((structurePresheaf X.toSchPseudofunctor).obj V).commRing (T.obj.obj V).commRing {
      toFun := sectionwiseValue g hX hX' V.unop
      map_one' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.1
      map_mul' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.2.2
      map_zero' := (sectionwiseRingLaws g hX hX').1 V.unop |>.1
      map_add' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.2.1 }
    naturality := by
      intro V V' f
      ext s
      exact ((sectionwiseRingLaws g hX hX').2 V.unop V'.unop f.unop s).symm }
  exact ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
    CommRingCat.{u + 1}).homEquiv (structurePresheaf X.toSchPseudofunctor) T).symm η

end HodgeAtoms.Stack
