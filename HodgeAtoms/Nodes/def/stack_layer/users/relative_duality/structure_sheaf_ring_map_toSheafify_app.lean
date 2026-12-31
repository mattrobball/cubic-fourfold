module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For `g : X' ⟶ X` between Deligne–Mumford stacks, the structure-sheaf ring map at an étale
object `U` of `X` sends the sheafification image of a structure presheaf section to its
sectionwise value for `g`. -/
theorem structureSheafRingMap_toSheafify_app {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (structurePresheaf X.toSchPseudofunctor).obj (op U)) :
    (structureSheafRingMap g hX hX').hom.app (op U)
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op U) s) =
      sectionwiseValue g hX hX' U s := by
  let J := etaleTopology X.toSchPseudofunctor
  let T := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
    (structureSheafCommRing X'.toSchPseudofunctor)
  let adjSh := sheafificationAdjunction J CommRingCat.{u + 1}
  have h1 : adjSh.homEquiv (structurePresheaf X.toSchPseudofunctor) T (structureSheafRingMap g hX hX') =
      { app := fun V =>
          @CommRingCat.ofHom ((structurePresheaf X.toSchPseudofunctor).obj V) (T.obj.obj V)
            ((structurePresheaf X.toSchPseudofunctor).obj V).commRing (T.obj.obj V).commRing
            { toFun := sectionwiseValue g hX hX' V.unop
              map_one' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.1
              map_mul' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.2.2
              map_zero' := (sectionwiseRingLaws g hX hX').1 V.unop |>.1
              map_add' := (sectionwiseRingLaws g hX hX').1 V.unop |>.2.2.1 }
        naturality := fun V V' f => by
          ext s'; exact ((sectionwiseRingLaws g hX hX').2 V.unop V'.unop f.unop s').symm } := by
    dsimp only [structureSheafRingMap]
    exact Equiv.apply_symm_apply _ _
  exact congrArg (fun m : structurePresheaf X.toSchPseudofunctor ⟶ T.obj => (m.app (op U)).hom s) h1

end HodgeAtoms.Stack
