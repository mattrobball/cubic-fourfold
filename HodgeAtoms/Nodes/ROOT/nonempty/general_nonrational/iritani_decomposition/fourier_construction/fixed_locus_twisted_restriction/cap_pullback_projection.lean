module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public section
open AlgebraicGeometry CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- Either projection of the matching pullback computes the evaluation on
the corresponding factor on every test family. -/
theorem bigJFixed_cap_pullback_projection {S : Scheme.{0}} {P X : StackOver S}
    {W T L : Over S} (test : StackOver.Hom P (schemeOverStack T))
    (inc : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
    (p : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
    (x : StackOver.Hom P X) (f : StackOver.Hom X (schemeOverStack L))
    (i : W.left ⟶ T.left) (a : T.left ⟶ L.left) (l : W.left ⟶ L.left)
    (hi : inc.left = schemeStackMap i) (hp : p.left = schemeStackMap a)
    (hl : i ≫ a = l)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (test.left.vcomp p.left)
      (x.left.vcomp f.left)) :
    let fst := StackOver.twoFibreProductFst test inc
    let snd := StackOver.twoFibreProductSnd test inc
    ∀ V z, (pt(snd,V).obj z).down.as ≫ l =
      (pt(f,V).obj (pt(x,V).obj (pt(fst,V).obj z))).down.as := by
  intro fst snd V z
  have c : fst.left.vcomp test.left = snd.left.vcomp inc.left :=
    hom_schemeStack_eq_of_iso (twoFibreProductComm test.left inc.left)
  have d := hom_schemeStack_eq_of_iso sq
  have h : (snd.left.vcomp inc.left).vcomp p.left =
      fst.left.vcomp (x.left.vcomp f.left) := by
    rw [← c, ← d]
    exact hom_schemeStack_eq_of_iso (Bicategory.associator (B := SchPseudofunctor.{0}) fst.left test.left p.left)
  rw [hi, hp, schemeStackMap_def, schemeStackMap_def] at h
  rw [← hl]
  refine (Category.assoc _ i a).symm.trans ?_
  exact congrArg (fun k : StackInGroupoids.Hom (StackOver.twoFibreProduct test inc).X
    (schemeStack L.left) => ((k.app V).toFunctor.obj z).down.as) h

end HodgeAtoms
