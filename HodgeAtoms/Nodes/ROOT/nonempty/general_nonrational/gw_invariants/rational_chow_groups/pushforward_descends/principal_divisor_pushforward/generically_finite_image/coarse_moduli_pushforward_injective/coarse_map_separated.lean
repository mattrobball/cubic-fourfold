module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_alg_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a separated stack over a scheme, the relative diagonal of any morphism to an
algebraic space over that scheme is proper. -/
@[blueprint "coarse_map_separated"]
theorem coarseMap_separated {B : Scheme.{u}} {Z : StackOver B}
    (hZ : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (M : Over (AlgSpace.ofScheme.obj B))
    (f : StackOver.Hom Z (StackOver.ofAlgSpace M)) :
    IsProperStack (relativeStackDiagonal.{u, u + 1} f.left) := by
  refine ⟨Z.X.isGroupoid,
    fun T => twoFibreProduct_isGroupoid.{u, u + 1} f.left f.left Z.X.isGroupoid
      Z.X.isGroupoid T, fun T t => ?_⟩
  obtain ⟨S, -⟩ := (hZ.1.diagonal T
    (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left)).2.2 T
    (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left)
  have hbase : Z.str (((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left).app
      (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      Z.str (((t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left).app
      (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    let c := (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    have h1 : ((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left).app
        (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) = c.fst := rfl
    have h2 : ((t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left).app
        (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) = c.snd := rfl
    rw [h1, h2, ← f.str_app T c.fst, ← f.str_app T c.snd]
    exact hom_eq (yoneda.obj B)
      (((StackOver.ofAlgSpace M).toBase.app (.mk (op T))).toFunctor.map c.iso.hom)
  obtain ⟨R, hRalg, hSalg, e, he⟩ :=
    relativeDiagonalTest_algSpace (X := Z.X.toSchPseudofunctor)
      (M := AlgSpace.toPresheaf.obj M.left) f.left T t S
  refine ⟨R, ?_⟩
  have hres : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
  have hid : (MorphismProperty.presheaf @IsClosedImmersion) (𝟙 S.isomSpace) :=
    (MorphismProperty.relative_isMultiplicative (P := @IsClosedImmersion)
      (F := yoneda)).id_mem _
  have eCI : (MorphismProperty.presheaf @IsClosedImmersion) e.hom := by
    have h := (MorphismProperty.RespectsIso.precomp
      (MorphismProperty.presheaf @IsClosedImmersion) e.hom (𝟙 S.isomSpace) hid)
    have hcomp : e.hom ≫ (𝟙 S.isomSpace) = e.hom := Category.comp_id _
    exact hcomp ▸ h
  have hproper : IsProperHom (e.hom ≫ S.isomToBase) :=
    isProperHom_comp_closedImmersion e.hom S.isomToBase hRalg hSalg eCI
      (hZ.2 T _ _ hbase S)
  exact he ▸ hproper

end HodgeAtoms.Stack
