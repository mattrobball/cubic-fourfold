module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

/-! # Two base changes of the same morphism over the base scheme -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An invertible modification, as an isomorphism of maps. -/
private theorem nonempty_iso_of_modification {A B : SchPseudofunctor.{u}} {f g : A ⟶ B}
    (j : Pseudofunctor.StrongTrans.Modification f g) (hj : ∀ U, IsIso (j.app U)) :
    Nonempty (@Iso (A ⟶ B) Pseudofunctor.StrongTrans.homCategory f g) :=
  ⟨Pseudofunctor.StrongTrans.isoMk (fun a => asIso (j.app a)) (fun h => j.naturality h)⟩

/-- Two base changes `q : A ⟶ W` and `p' : P' ⟶ W` of the same morphism, with their maps `t` and
`t'` to its source, are equivalent over the base scheme, compatibly with all four maps. -/
theorem exists_equiv_over_of_isTwoCartesian {S : Scheme.{u}} {A P' W : StackOver S}
    {P D : StackInGroupoids.{u}} (t : StackInGroupoids.Hom A.X P) (q : StackOver.Hom A W)
    (t' : StackInGroupoids.Hom P'.X P) (p' : StackOver.Hom P' W)
    {r : StackInGroupoids.Hom P D} {b : StackInGroupoids.Hom W.X D}
    (h : IsTwoCartesian t q.left r b) (h' : IsTwoCartesian t' p'.left r b) :
    ∃ ε : StackOver.Hom A P', ε.left.IsFiberwiseEquiv ∧
      (∃ i : Pseudofunctor.StrongTrans.Modification (ε.left.vcomp p'.left) q.left,
        ∀ U, IsIso (i.app U)) ∧
      Nonempty (@Iso (A.X.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (ε.left.vcomp t') t) := by
  obtain ⟨e, he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_apex_equivalence_both_edges h h'
  have hstr : ∀ (T : Scheme.{u}) (x : A.X.toSchPseudofunctor.obj (.mk (op T))),
      P'.str ((e.app (.mk (op T))).toFunctor.obj x) = A.str x := by
    intro T x
    exact (p'.str_app T ((e.app (.mk (op T))).toFunctor.obj x)).symm.trans
      ((StacksBridge.str_eq_of_hom W ((i.app (.mk (op T))).toNatTrans.app x)).trans
        (q.str_app T x))
  exact ⟨StackOver.Hom.mk' e hstr,
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T => he (op T),
    ⟨i, hi⟩, nonempty_iso_of_modification j hj⟩

/-- Let `t` be isomorphic to `ε` followed by `t'`. If `L'` is the pullback of the étale module of
`L` along `t'`, then the pullback of `L'` along `ε` is the étale module of the pullback of `L`
along `t`. -/
theorem nonempty_iso_pullback_toEtale_of_twoIso {A P' P : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hP' : IsDeligneMumford P') (hP : IsDeligneMumford P)
    (ε : StackInGroupoids.Hom A P') (t' : StackInGroupoids.Hom P' P)
    (t : StackInGroupoids.Hom A P)
    (σ : @Iso (A.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ε.vcomp t') t)
    (L : StackFiniteLocallyFreeModule P)
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.toSchPseudofunctor))
    (e : Nonempty (rationalSectionPullbackTarget t' hP' hP (stackFiniteLocallyFree_toEtale L) ≅
      L')) :
    Nonempty (rationalSectionPullbackTarget ε hA hP' L' ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t L)) := by
  obtain ⟨e⟩ := e
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_toEtale_pullback_iso t' hP hP' L
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ε hP' hA
    (stackFiniteLocallyFree_pullback t' L)
  obtain ⟨e₃⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso ε t' t σ L
  obtain ⟨e₄⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e₃
  exact ⟨(SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison A).inv).mapIso
    ((CategoryTheory.Sheaf.modulePullback (structureSheafCommRing P'.toSchPseudofunctor)
      (structureSheafCommRing A.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism ε hP' hA)).mapIso
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P').hom).mapIso
        (e.symm.trans e₁))) ≪≫ e₂ ≪≫ e₄⟩

end HodgeAtoms.Stack
