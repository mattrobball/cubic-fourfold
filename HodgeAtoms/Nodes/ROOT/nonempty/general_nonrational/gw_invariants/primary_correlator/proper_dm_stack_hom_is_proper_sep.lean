module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism over `B` between separated finite-type DM stacks has a proper relative
diagonal. -/
theorem separatedDMStack_hom_isSeparated {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) :
    (∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
        (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
        (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor),
        eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left ∧
        IsProperStack δ) := by
  obtain ⟨δ, eA, eB, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p.left p.left X.X.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _)
  have hcomm := (Category.comp_id _).symm.trans hcompat
  refine ⟨δ, eA, eB, hcomm, X.X.isGroupoid, ?_, ?_⟩
  · exact twoFibreProduct_isGroupoid.{u, u + 1} p.left p.left X.X.isGroupoid X.X.isGroupoid
  · intro T t
    obtain ⟨R, S, i, hS, hi, hq⟩ := relativeDiagonalTest_closedIn_sourceIsom.{u}
      hX.1.isAlgebraicStack hY.2.1 p δ eA eB hcomm T t
    let c := (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    have hbase : X.str c.fst = X.str c.snd := by
      rw [← p.str_app T c.fst, ← p.str_app T c.snd]
      exact hom_eq (yoneda.obj B) ((Y.toBase.app (.mk (op T))).toFunctor.map c.iso.hom)
    refine ⟨R, hq ▸ ?_⟩
    exact isProperHom_comp_closedImmersion i S.isomToBase R.isAlgebraicSpace hS hi
      (hX.2.1.2 T _ _ hbase S)

/-- Step of `properDMStack_hom_isProper`: the relative diagonal of a morphism from a proper
DM stack to a separated finite-type DM stack is proper. -/
@[blueprint "proper_dm_stack_hom_is_proper_sep"]
theorem properDMStack_hom_isProper_sep {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hXproper : dmFiniteTypeProperStacks.IsProperStack X)
    (p : StackOver.Hom X Y) :
    (∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
        (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
        (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor),
        eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left ∧
        IsProperStack δ) :=
  separatedDMStack_hom_isSeparated hX hY p

end HodgeAtoms.Stack
