module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny.api
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "Base" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

local infixr:80 " ⋆ᵥ " => Pseudofunctor.StrongTrans.vcomp

/-- The cotangent comparison of the fixed square intertwines the ambient
cotangent linearization with the trivial linearization on the component. -/
theorem fixedCotangentRestriction (R : D.RestrictedLinearization)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.fixedStack.X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (D.fixedInclusion.left ⋆ᵥ D.space.toStackOver.toBase) (D.fixedStack.toBase ⋆ᵥ (Base).toBase))
    (CX : RelativeDmCotangentPresentation D.structureMap.onProduct) :
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let δ := (RelativeDmCotangentDescent D.space.isDM.1 D.fixedStack_isDM.1
      hS.isAlgebraicStack hS.isAlgebraicStack D.space.toStackOver.toBase D.fixedStack.toBase
      D.fixedInclusion.left (Base).toBase cell D.theory.underlying.presentation D.cotangent).val
    let hTX := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver
      D.space.isDM.1
    let hTF := groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack
      D.fixedStack_isDM.1
    let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Base hS
    let oL := dmCotangentTorusLinearization D.structureMap D.space.isDM.1
      hS.isAlgebraicStack hTX hTS.isAlgebraicStack D.theory.underlying.presentation CX
      D.flat
    (fixedObstructionDescentIso D.fixedInclusion.left R.squares.onProduct
      D.ambientProjection D.action.smul D.fixedProjection D.fixedAction.smul
      R.squares.projections R.squares.fixing D.space.isDM.1 D.fixedStack_isDM.1 hTX hTF _
      oL).hom ≫
        (dmStackDerivedPullback D.fixedAction.smul D.fixedStack_isDM.1 hTF).map δ =
      (dmStackDerivedPullback D.fixedProjection D.fixedStack_isDM.1 hTF).map δ ≫
        (dmCotangentTorusLinearization
          (trivialCotangentEquivariantMorphism r D.inclusion.stack)
          D.fixedStack_isDM.1 hS.isAlgebraicStack hTF
          (groupSchemeActionProduct_isDeligneMumford WTor Base hS).isAlgebraicStack
          D.cotangent
          (trivialCotangentProductPresentation r D.inclusion.stack D.fixedStack_isDM.1)
          (splitTorusOver_flat (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).hom := by
  intro hS δ hTX hTF hTS oL
  let hWS := groupSchemeActionProduct_isDeligneMumford WTor Base hS
  let n := trivialCotangentEquivariantMorphism r D.inclusion.stack
  let CF := trivialCotangentProductPresentation r D.inclusion.stack D.fixedStack_isDM.1
  have fh := splitTorusOver_flat (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
  have eh := trivialSchemeStackGroupAction_smul_eq_proj (G := (WTor).X)
  have hj := R.squares.onProduct_group
  rw [D.coordinateIsogeny_eq_schemeStackMap] at hj
  obtain ⟨ec⟩ := actionProduct_changeGroup_baseCell
    ((splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom ≫ D.isogeny).hom.hom
    R.squares.onProduct D.structureMap.onProduct n.onProduct
    (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
    (actFst (G := (WTor).X) D.fixedStack.toBase)
    D.structureMap.onProduct_fst n.onProduct_fst hj
  have bp := groupSchemeActionProductChangeGroup_snd
    ((splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom ≫ D.isogeny).hom.hom Base
  have ba : (groupSchemeActionProductChangeGroup
        ((splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom ≫ D.isogeny).hom.hom Base).vcomp
        D.baseAction.smul =
      (trivialSchemeStackGroupAction (S := Spec (CommRingCat.of k)) (G := (WTor).X)).smul := by
    rw [D.baseAction_trivial]
    exact bp.trans eh.symm
  have hg := dmCotangentTorusLinearization_hom_comp (X := D.space.toStackOver) (Y := Base)
    D.structureMap D.space.isDM.1 hS.isAlgebraicStack hTX hTS.isAlgebraicStack
    D.theory.underlying.presentation CX D.flat
  have hh := dmCotangentTorusLinearization_hom_comp (X := D.fixedStack) (Y := Base)
    n D.fixedStack_isDM.1 hS.isAlgebraicStack hTF hWS.isAlgebraicStack D.cotangent CF fh
  have hi := (dmCotangentActionSquareIsos (X := D.fixedStack) (Y := Base)
    n D.fixedStack_isDM.1 hS.isAlgebraicStack hTF hWS.isAlgebraicStack D.cotangent CF fh).2
  apply cotangent_linearization_of_squares (S := Spec (CommRingCat.of k))
    D.fixedStack_isDM.1 D.space.isDM.1 hTF hTX hS.isAlgebraicStack hTS.isAlgebraicStack
    hWS.isAlgebraicStack
  · exact ec
  · exact Pseudofunctor.StrongTrans.rightUnitor
      (groupSchemeActionProjectionPseudofunctor (WTor).X Base) ≪≫ eqToIso bp.symm
  · exact Pseudofunctor.StrongTrans.rightUnitor
      (trivialSchemeStackGroupAction (S := Spec (CommRingCat.of k)) (G := (WTor).X)).smul ≪≫
      eqToIso ba.symm
  · exact hg
  · exact hh
  · exact hi

end HodgeAtoms.EquivariantFixedComponentData
