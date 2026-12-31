module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.identity_vcomp_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- For `u : Z → X` étale and the identity chart `a` of `Z`, the charts of `X` and of `Z` on each
open of `Z` are matched by section pairs over the identity map, compatibly with restriction. -/
theorem exists_zariskiRestriction_sectionPairs {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) {Z : Scheme.{u}} (hZ : IsDeligneMumford (schemeStack Z))
    (w : StackInGroupoids.Hom (schemeStack Z) X)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (a : StackInGroupoids.Hom (schemeStack Z) (schemeStack Z))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hid : a = Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor) :
    ∃ t : ∀ O : Z.Opens,
        (sectionPairPresheaf w
          ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z w hw).obj O) hX hZ).obj
          (op ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O)),
      (∀ O : Z.Opens, (t O).1 = 𝟙 (AlgSpace.ofScheme.obj
          ((Z.restrictFunctor ⋙ Over.forget Z).obj O))) ∧
      (∀ (O : Z.Opens) (g : globalFunctions (AlgSpace.ofScheme.obj
          ((Z.restrictFunctor ⋙ Over.forget Z).obj O)).obj),
        globalFunctionsMap (t O).1.hom g = g) ∧
      (∀ {O' O : Z.Opens} (i : O' ⟶ O),
        (sectionPairPresheaf w
          ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z w hw).obj O) hX hZ).map
            ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).map i).op
            (t O) =
          ((sectionPairFunctor w hX hZ).map
            ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z w hw).map i)).hom.app
              (op ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O'))
              (t O')) := by
  subst hid
  let F := zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z w hw
  let G := zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z
    (Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor) ha
  let φ : ∀ O : Z.Opens, (G.obj O).V ⟶ (F.obj O).V := fun O =>
    𝟙 (AlgSpace.ofScheme.obj ((Z.restrictFunctor ⋙ Over.forget Z).obj O))
  have key : ∀ O : Z.Opens, ∃ η : @Iso
        ((ofAlgSpace (G.obj O).V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace (G.obj O).V).toSchPseudofunctor)
          (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (φ O).hom) (F.obj O).v)
        (Pseudofunctor.StrongTrans.vcomp (G.obj O).v w),
      ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace (G.obj O).V).toSchPseudofunctor.obj T),
        (η.hom.as.app T).toNatTrans.app x =
          𝟙 (((G.obj O).v.vcomp w).app T |>.toFunctor.obj x) := by
    intro O
    exact exists_iso_identity_vcomp (D := (Z.restrictFunctor ⋙ Over.forget Z).obj O)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) w
  choose η hη using key
  let t : ∀ O : Z.Opens, (sectionPairPresheaf w (F.obj O) hX hZ).obj (op (G.obj O)) :=
    fun O => ⟨φ O, η O⟩
  refine ⟨t, fun O => rfl, fun O g => globalFunctionsMap_id_apply g, ?_⟩
  intro O' O i
  have ext : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack Z).toSchPseudofunctor)
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (p q : (sectionPairPresheaf w V hX hZ).obj (op W)), p.1 = q.1 →
      (∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
        HEq ((p.2.hom.as.app T).toNatTrans.app x) ((q.2.hom.as.app T).toNatTrans.app x)) →
      p = q := by
    intro W V p q h1 h2
    obtain ⟨φ, η⟩ := p
    obtain ⟨ψ, θ⟩ := q
    dsimp only at h1
    subst h1
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (h2 T x)
  refine ext _ _ _ _ ?_ ?_
  · rw [sectionPairPresheaf_map_fst, sectionPairFunctor_map_fst]
    change (G.map i).φ ≫ φ O = φ O' ≫ (F.map i).φ
    rw [zariskiRestrictionSiteFunctor_map_φ, zariskiRestrictionSiteFunctor_map_φ]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro T x
    refine (sectionPairPresheaf_map_snd_hom_app w hX hZ (F.obj O) (G.map i) (t O) T x).trans ?_
    refine HEq.trans ?_ (heq_of_eq (sectionPairFunctor_map_snd_hom_app w hX hZ (F.map i)
      (G.obj O') (t O') T x)).symm
    refine heq_of_eq ?_
    obtain ⟨f, hf⟩ := zariskiRestrictionSiteFunctor_map_α X.toSchPseudofunctor Z w hw i
      T.as x.down.as
    have hs : ∀ (P Q : (schemeStack Z).toSchPseudofunctor.obj T) (m n : P ⟶ Q), m = n := by
      intro P Q m n
      change P.down ⟶ Q.down at m n
      exact Subsingleton.elim (α := P.down ⟶ Q.down) m n
    have key : (w.app T).toFunctor.map (((G.map i).α T.as x.down.as).inv) =
        ((F.map i).α T.as x.down.as).inv := by
      refine (cancel_epi ((F.map i).α T.as x.down.as).hom).1 ?_
      rw [Iso.hom_inv_id]
      refine (congrArg (· ≫ _) hf).trans ?_
      refine ((w.app T).toFunctor.map_comp f _).symm.trans ?_
      refine (congrArg (w.app T).toFunctor.map (hs _ _ _ (𝟙 _))).trans ?_
      exact (w.app T).toFunctor.map_id _
    change ((η O).hom.as.app T).toNatTrans.app
        (ULift.up (Discrete.mk ((G.map i).φ.hom.app T.as x.down.as))) ≫
          (w.app T).toFunctor.map (((G.map i).α T.as x.down.as).inv) =
      ((F.map i).α T.as x.down.as).inv ≫ ((η O').hom.as.app T).toNatTrans.app x
    rw [hη, hη, key]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end HodgeAtoms.Stack
