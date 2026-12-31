module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism over the base from a Deligne--Mumford stack of finite type to an algebraic
stack has Deligne--Mumford base changes locally of finite type along every scheme, and the
source with structure map the composite is locally of finite type. -/
theorem sliceModel_baseChange {S : Scheme.{u}} {M B : StackOver S}
    (f : StackInGroupoids.Hom M.X B.X)
    (hw : (Pseudofunctor.StrongTrans.vcomp f B.toBase) = M.toBase)
    (hM : IsDeligneMumford M.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hB : IsAlgebraicStack B.X) :
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B.X),
      IsDeligneMumford (twoFibreProductStack f t) ∧
        dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
          (⟨twoFibreProductStack f t,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t⟩ : StackOver T)) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        ⟨M.X, Pseudofunctor.StrongTrans.vcomp f B.toBase⟩ := by
  have hMlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack M := by
    obtain ⟨halg, A, -, hlft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hft
    exact (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff M).mpr ⟨halg, A, hlft⟩
  refine ⟨fun T t => ⟨?_, ?_⟩, ?_⟩
  · have ht := hB.diagonal T t
    exact twoFibreProductStack_isDeligneMumford f t hM hB
      (schemeStack_isDeligneMumford T).isAlgebraicStack
      ⟨ht.1, ht.2.1, fun U v => let ⟨R, _⟩ := ht.2.2 U v; ⟨R, trivial⟩⟩
  · exact stackBaseChange_locallyOfFiniteType (Over.homMk f hw) hMlft hB t
  · rw [hw]
    exact hMlft

end HodgeAtoms.Stack
