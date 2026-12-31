module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- For an equivariant closed immersion `i : Z ⟶ W` over `S` and a flat group scheme `G`, the
isomorphism `a^* C ≅ q^* C` of the conormal sheaf `C` of `i`, where `a` and `q` are the action and
the projection `G ×_S Z ⟶ Z`: both pullbacks are the conormal sheaf of `id_G × i`, by the action
and the projection squares of `i`. -/
@[blueprint "equivariant_conormal_pullback_iso"]
noncomputable def equivariantConormalPullbackIso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i] :
    (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Z)).left).obj ((Scheme.Hom.conormal i.left).obj) ≅
      (Scheme.Modules.pullback (snd G Z).left).obj ((Scheme.Hom.conormal i.left).obj) :=
  have h := equivariantActionSquares (G := G) i
  letI : IsClosedImmersion (G ◁ i).left :=
    MorphismProperty.of_isPullback h.1.flip inferInstance
  letI : Flat (snd G W).left := h.2.2.1
  letI : Flat (ModObj.smul (M := G) (X := W)).left := h.2.2.2
  letI : IsIso (Stack.conormalCartesianMap h.2.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso h.2.1
  letI : IsIso (Stack.conormalCartesianMap h.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso h.1
  asIso (Stack.conormalCartesianMap h.2.1) ≪≫ (asIso (Stack.conormalCartesianMap h.1)).symm

/-- The forward map of `equivariantConormalPullbackIso`, composed with the
conormal comparison of the projection square, is the conormal comparison of
the action square, for any choices of those two Cartesian squares. -/
theorem equivariantConormalPullbackIso_hom_comp {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i] [IsClosedImmersion (G ◁ i).left]
    (sq_a : IsPullback (G ◁ i).left (ModObj.smul (M := G) (X := Z)).left
      (ModObj.smul (M := G) (X := W)).left i.left)
    (sq_q : IsPullback (G ◁ i).left (snd G Z).left (snd G W).left i.left) :
    (equivariantConormalPullbackIso (G := G) i).hom ≫ Stack.conormalCartesianMap sq_q =
      Stack.conormalCartesianMap sq_a := by
  have h1 : Stack.conormalCartesianMap sq_a =
      Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 := by
    have h := conormalCartesianMap_congr (equivariantActionSquares (G := G) i).2.1 sq_a rfl rfl
    simpa [Scheme.Modules.pullbackCongr] using h.symm
  have h2 : Stack.conormalCartesianMap sq_q =
      Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1 := by
    have h := conormalCartesianMap_congr (equivariantActionSquares (G := G) i).1 sq_q rfl rfl
    simpa [Scheme.Modules.pullbackCongr] using h.symm
  haveI : Flat (snd G W).left := (equivariantActionSquares (G := G) i).2.2.1
  haveI : Flat (ModObj.smul (M := G) (X := W)).left :=
    (equivariantActionSquares (G := G) i).2.2.2
  haveI : IsIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso _
  haveI : IsIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso _
  simp only [equivariantConormalPullbackIso]
  show (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 ≫
      (asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).inv) ≫
    (asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).hom =
      Stack.conormalCartesianMap sq_a
  calc (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 ≫
        (asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).inv) ≫
      (asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).hom =
    Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 ≫
      ((asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).inv ≫
        (asIso (Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).1)).hom) :=
      Category.assoc _ _ _
    _ = Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 :=
      (congrArg (fun t => Stack.conormalCartesianMap (equivariantActionSquares (G := G) i).2.1 ≫ t)
        (Iso.inv_hom_id (asIso (Stack.conormalCartesianMap
          (equivariantActionSquares (G := G) i).1)))).trans
        (Category.comp_id _)
    _ = Stack.conormalCartesianMap sq_a := h1.symm

end HodgeAtoms
