module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

/-- A natural open neighbourhood of a marking admits the lifted marking
and computes the very same cotangent module along it. -/
theorem exists_open_cotangent_neighbourhood {M P : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom P M) (t : StackInGroupoids.Hom M P)
    (O : ∀ T : Scheme.{u}, P.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (iso : ∀ (T : Scheme.{u}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩),
      (x ≅ y) → O T x = O T y)
    (pull : ∀ (T V : Scheme.{u}) (g : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      O V ((P.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x)
    (contains : ∀ (T : Scheme.{u}) (x : M.toSchPseudofunctor.obj ⟨op T⟩),
      O T ((t.app ⟨op T⟩).toFunctor.obj x) = ⊤) :
    ∃ (A : StackInGroupoids.{u}) (hA : IsDeligneMumford A)
      (j : StackInGroupoids.Hom A P) (s : StackInGroupoids.Hom M A),
      representableOpenImmersion P.toSchPseudofunctor A.toSchPseudofunctor j ∧
      (∀ (T : Scheme.{u}) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ y : A.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((j.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔ O T x = ⊤) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.toSchPseudofunctor) (G := P.toSchPseudofunctor)) (s.vcomp j) t) ∧
      Nonempty (stackSectionCotangentModule hM hP π t ≅
        stackSectionCotangentModule hM hA (j.vcomp π) s) := by
  obtain ⟨A,j,hj,full,faithful,image⟩ := exists_open_substack_of_natural_opens P O iso pull
  have et := isRepresentableWith_etale_of_representableOpenImmersion hj
  have rep : IsRepresentableWith (fun _ _ _ => True) j := by
    obtain ⟨ha,hp,h⟩ := (isRepresentableWith_iff j).mp et
    refine (isRepresentableWith_iff j).mpr ⟨ha,hp,fun T x => ?_⟩
    obtain ⟨R,-⟩ := h T x
    exact ⟨R,trivial⟩
  have hA := HodgeAtoms.isDeligneMumford_of_representable j rep hP
  have ff : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (j.app a).toFunctor.FullyFaithful := by
    rintro ⟨⟨T⟩⟩
    have := full T
    have := faithful T
    exact Functor.FullyFaithful.ofFullyFaithful _
  have lift : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : M.toSchPseudofunctor.obj a),
      (j.app a).toFunctor.essImage ((t.app a).toFunctor.obj x) := by
    rintro ⟨⟨T⟩⟩ x
    exact (image T _).mpr (contains T x)
  obtain ⟨s,⟨es⟩⟩ := HodgeAtoms.exists_strongTrans_lift_of_fullyFaithful.{u, u+1, u, u+1}
    (F := M.toSchPseudofunctor) (G := A.toSchPseudofunctor) (H := P.toSchPseudofunctor)
    t j ff lift
  refine ⟨A,hA,j,s,hj,image,⟨es⟩,?_⟩
  let p : A.toSchPseudofunctor ⟶ M.toSchPseudofunctor := j.vcomp π
  obtain ⟨e⟩ := markedCotangentIsoOfEtale hM hP hA π p j et
    (Bicategory.rightUnitor p).symm s t es
  rw [stackSectionCotangentModule_eq hM hP π t,
    stackSectionCotangentModule_eq hM hA (j.vcomp π) s, HodgeAtoms.dmModulePullback_def,
    HodgeAtoms.dmModulePullback_def]
  exact ⟨e.symm⟩

end HodgeAtoms.Stack
