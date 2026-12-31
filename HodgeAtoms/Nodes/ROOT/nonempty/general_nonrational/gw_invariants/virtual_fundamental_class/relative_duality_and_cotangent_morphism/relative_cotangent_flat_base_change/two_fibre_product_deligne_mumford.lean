module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The 2-fibre product of a Deligne–Mumford stack and an algebraic stack over an algebraic stack,
with second leg representable by algebraic spaces, is a Deligne–Mumford stack. -/
theorem twoFibreProductStack_isDeligneMumford {M B C' : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C' B)
    (hMDM : IsDeligneMumford M) (hBAlg : IsAlgebraicStack B) (hCAlg : IsAlgebraicStack C')
    (hq : IsRepresentableWith (fun _ _ _ => True) q) :
    IsDeligneMumford (twoFibreProductStack p q) := by
  let UStack : StackInGroupoids.{u} := twoFibreProductStack (X := M) (Y := B) (Z := C') p q
  have hπ : IsRepresentableWith (fun _ _ _ => True) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) :=
    twoFibreProductFst_isRepresentableWith (X' := M) (S' := B) (F' := C') p q hq
  refine ⟨twoFibreProduct_isAlgebraicStack (X := M) (Y := B) (Z := C') p q
    hMDM.isAlgebraicStack hBAlg hCAlg, ?_⟩
  obtain ⟨V, v, hvE, hvS⟩ := hMDM.exists_etale_atlas
  obtain ⟨R, -⟩ := hπ.2.2 V v
  obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) v
  have hfstE : IsRepresentableWith (HoldsViaSome @Etale) fstV :=
    twoFibreProductFst_isRepresentableWith (X' := UStack) (S' := M) (F' := schemeStack V)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) v hvE
  have hfstS : IsRepresentableWith (HoldsViaSome @Surjective) fstV :=
    twoFibreProductFst_isRepresentableWith (X' := UStack) (S' := M) (F' := schemeStack V)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) v hvS
  have hcE : IsRepresentableWith (HoldsViaSome @Etale) (R.bicategoricalEquivalence.hom.vcomp fstV) :=
    IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstE
  have hcS : IsRepresentableWith (HoldsViaSome @Surjective) (R.bicategoricalEquivalence.hom.vcomp fstV) :=
    IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfstS
  exact ⟨W, w.vcomp (R.bicategoricalEquivalence.hom.vcomp fstV),
    compositionRepresentableEtale w _ hwE hcE,
    compositionRepresentableSurjective w _ hwE hwS hcS⟩

end HodgeAtoms.Stack
