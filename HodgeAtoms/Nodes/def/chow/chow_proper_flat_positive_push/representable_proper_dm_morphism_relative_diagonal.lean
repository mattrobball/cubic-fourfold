module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.def.chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The relative diagonal of a proper morphism between separated finite-type Deligne–Mumford
stacks is proper. -/
@[blueprint "representable_proper_dm_morphism.relative_diagonal"]
theorem representableProperDM_morphism_relativeDiagonal {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (_hf : IsProperStack f.left) :
    ∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left f.left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left ≅ 𝟙 X.X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left ≅ 𝟙 X.X.toSchPseudofunctor),
      eA.hom ▷ f.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left f.left) f.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} f.left f.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left f.left) f.left).inv ≫ eB.hom ▷ f.left ∧
        IsProperStack δ := by
  obtain ⟨eA, eB, hcompat⟩ := relativeStackDiagonal_projectionIsos f
  let δ := relativeStackDiagonal.{u, u + 1} f.left
  refine ⟨δ, eA, eB, hcompat, X.X.isGroupoid, ?_, ?_⟩
  · exact twoFibreProduct_isGroupoid.{u, u + 1} f.left f.left X.X.isGroupoid X.X.isGroupoid
  · intro T t
    obtain ⟨R, S, i, hS, hi, hq⟩ := relativeDiagonalTest_closedIn_sourceIsom.{u}
      hX.1.isAlgebraicStack hY.2.1 f δ eA eB hcompat T t
    let c := (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    have hbase : X.str c.fst = X.str c.snd := by
      rw [← f.str_app T c.fst, ← f.str_app T c.snd]
      exact hom_eq (yoneda.obj B) ((Y.toBase.app (.mk (op T))).toFunctor.map c.iso.hom)
    refine ⟨R, hq ▸ ?_⟩
    exact isProperHom_comp_closedImmersion i S.isomToBase R.isAlgebraicSpace hS hi
      (hX.2.1.2 T _ _ hbase S)

end HodgeAtoms.Stack
