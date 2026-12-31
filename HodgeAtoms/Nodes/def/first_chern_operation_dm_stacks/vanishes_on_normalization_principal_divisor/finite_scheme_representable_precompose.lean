module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u


/-- Precomposing a scheme-representable finite map with a finite map of schemes preserves
representability by schemes and finiteness. -/
@[blueprint "finite_scheme_representable_precompose"]
theorem finiteSchemeRepresentable_precompose {X : StackInGroupoids.{u}}
    {Z N : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack Z) X)
    (hFinRep : IsRepresentableWith
      (fun Y _T q => Y.IsRepresentable ∧
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y),
          IsFinite (yoneda.preimage (e.hom ≫ q))) p)
    (ν : N ⟶ Z) (hFin : IsFinite ν) :
    IsRepresentableWith
      (fun Y _T q => Y.IsRepresentable ∧
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)).vcomp p) := by
  have hνfin : IsRepresentableWith
      (fun Y _T q => Y.IsRepresentable ∧
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)) := by
    refine ⟨(schemeStack N).isGroupoid, (schemeStack Z).isGroupoid, ?_⟩
    intro T s
    let t' : T ⟶ Z := yoneda.preimage (homOfStrongTrans s)
    have ht' : yoneda.map t' = homOfStrongTrans s := yoneda.map_preimage _
    have hfHom : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)) =
        yoneda.map ν := by
      ext b x; rfl
    have hpb : IsPullback (yoneda.map (Limits.pullback.fst ν t'))
        (yoneda.map (Limits.pullback.snd ν t'))
        (homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)))
        (homOfStrongTrans s) := by
      rw [hfHom, ← ht']
      exact (IsPullback.of_hasPullback ν t').map yoneda
    obtain ⟨R, hRe, hRbase⟩ :=
      exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj N)
        (Y := AlgSpace.ofScheme.obj Z)
        (m := HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)) (t := s)
        (p₁ := yoneda.map (Limits.pullback.fst ν t'))
        (p₂ := yoneda.map (Limits.pullback.snd ν t'))
        (Spaces.IsAlgebraicSpace.yoneda_obj (Limits.pullback ν t')) hpb
    refine ⟨R, ?_, Limits.pullback ν t', eqToIso hRe.symm, ?_⟩
    · rw [hRe]
      exact Functor.IsRepresentable.mk' (Iso.refl _)
    · show IsFinite (yoneda.preimage (eqToHom hRe.symm ≫ R.toBase))
      have hcomp' : eqToHom hRe.symm ≫ R.toBase =
          yoneda.map (Limits.pullback.snd ν t') := by
        rw [hRbase]; simp
      rw [hcomp', yoneda.preimage_map]
      exact @AlgebraicGeometry.IsFinite.instSndScheme _ _ _ ν t' hFin
  refine ⟨hνfin.1, hFinRep.2.1, ?_⟩
  intro T t
  obtain ⟨R, _hRrep, S0, e0, hfin0⟩ := hFinRep.2.2 T t
  obtain ⟨Q, φ, hQbase, hφ⟩ :=
    spaceRep_vcomp_of_representable (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν)) p t hνfin R
  obtain ⟨W, k, qW, hpbW, _hWrep, S1, e1, hfin1⟩ := hφ S0 e0.hom
  have key : (e1 ≪≫ @asIso _ _ _ _ k hpbW.isIso_fst_of_isIso).hom ≫ Q.toBase =
      (e1.hom ≫ qW) ≫ (e0.hom ≫ R.toBase) := by
    calc (e1 ≪≫ @asIso _ _ _ _ k hpbW.isIso_fst_of_isIso).hom ≫ Q.toBase
        = e1.hom ≫ (k ≫ φ) ≫ R.toBase := by
          rw [hQbase]
          exact (Category.assoc e1.hom k (φ ≫ R.toBase)).trans
            (congrArg (fun a => e1.hom ≫ a) (Category.assoc k φ R.toBase).symm)
      _ = e1.hom ≫ (qW ≫ e0.hom) ≫ R.toBase := by rw [hpbW.w]
      _ = (e1.hom ≫ qW) ≫ (e0.hom ≫ R.toBase) := by
          simp only [Category.assoc]
  refine ⟨Q, Functor.IsRepresentable.mk' (e1 ≪≫ @asIso _ _ _ _ k hpbW.isIso_fst_of_isIso), S1, e1 ≪≫ @asIso _ _ _ _ k hpbW.isIso_fst_of_isIso, ?_⟩
  have hfin' : IsFinite (yoneda.preimage ((e1.hom ≫ qW) ≫ (e0.hom ≫ R.toBase))) := by
    rw [yoneda.preimage_comp]
    exact @AlgebraicGeometry.IsFinite.instCompScheme _ _ _ _ _ hfin1 hfin0
  exact key.symm ▸ hfin'

end HodgeAtoms.Stack
