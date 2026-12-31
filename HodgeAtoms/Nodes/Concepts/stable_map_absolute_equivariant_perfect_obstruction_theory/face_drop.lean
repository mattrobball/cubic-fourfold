module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {X : StackInGroupoids.{u}} {toBaseX : StackInGroupoids.Hom X (schemeStack S)}

/-- The forgetful face of the action groupoid is the base change of `G ⟶ S` along the
outer group coordinate. -/
theorem actionFaceDrop_isTwoCartesian (a : DmStackGroupAction (G := G) X toBaseX) :
    IsTwoCartesian a.faceDrop ((tripFst toBaseX).vcomp (gSqFst (G := G)))
      ((actFst toBaseX).vcomp (groupToBase (G := G))) (groupToBase (G := G)) := by
  have hSsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq S b u v p q
  have hGsub : ∀ (b : Scheme.{u}ᵒᵖ)
      {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
    fun b u v p q => @hom_schemeFibre_eq G.left b u v p q
  have hmap_eq : ∀ {A B : StackInGroupoids.{u}} {t₁ t₂ : A.Hom B} (ht : t₁ = t₂)
      {b : Scheme.{u}ᵒᵖ} {p₁ p₂ : A.toSchPseudofunctor.obj ⟨b⟩} (ψ : p₁ ⟶ p₂),
      (t₁.app ⟨b⟩).toFunctor.map ψ ≫
        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
          (t₂.app ⟨b⟩).toFunctor.map ψ := by
    intro A B t₁ t₂ ht b p₁ p₂ ψ; subst ht; simp
  have hSeq : (gSqSnd (G := G)).vcomp (groupToBase (G := G)) =
      (gSqFst (G := G)).vcomp (groupToBase (G := G)) := by
    have happ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (((gSqSnd (G := G)).vcomp (groupToBase (G := G))).app b) =
          (((gSqFst (G := G)).vcomp (groupToBase (G := G))).app b) := by
      intro b
      apply CategoryTheory.Cat.Hom.ext
      refine CategoryTheory.Functor.ext
        (fun p => ULift.ext (Discrete.ext (Discrete.eq_of_hom p.iso.hom).symm)) ?_
      intro X Y f
      exact @hom_schemeFibre_eq S _ _ _ _ _
    match ((gSqSnd (G := G)).vcomp (groupToBase (G := G))),
        ((gSqFst (G := G)).vcomp (groupToBase (G := G))), happ with
    | ⟨a1, n1, _, _, _⟩, ⟨a2, n2, _, _, _⟩, happ =>
        have ha : a1 = a2 := funext happ
        subst ha
        congr 1
        funext a b f
        apply CategoryTheory.Iso.ext
        ext x
        exact @hom_schemeFibre_eq S _ _ _ _ _
  let cell :=
    @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (show a.faceDrop.vcomp ((actFst toBaseX).vcomp (groupToBase (G := G))) =
          ((tripFst toBaseX).vcomp (gSqFst (G := G))).vcomp (groupToBase (G := G)) from by
        rw [← strongTrans_vcomp_assoc a.faceDrop (actFst toBaseX) (groupToBase (G := G)),
          a.faceDrop_fst,
          strongTrans_vcomp_assoc (tripFst toBaseX) (gSqSnd (G := G)) (groupToBase (G := G)),
          strongTrans_vcomp_assoc (tripFst toBaseX) (gSqFst (G := G)) (groupToBase (G := G)),
          hSeq])
  let sq : TwoCartesianSquare ((actFst toBaseX).vcomp (groupToBase (G := G)))
      (groupToBase (G := G)) :=
    { isGroupoidValued_source := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack G.left).isGroupoid
      apex := (tripDom (G := G) toBaseX).toSchPseudofunctor
      fst := a.faceDrop
      snd := (tripFst toBaseX).vcomp (gSqFst (G := G))
      comm := cell
      isEquivalence := fun b => by
        let F := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
          ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (a.faceDrop.app ⟨b⟩).toFunctor
             snd := (((tripFst toBaseX).vcomp (gSqFst (G := G))).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨b⟩) }))
        let Ginv : Limits.CategoricalPullback
            (((actFst toBaseX).vcomp (groupToBase (G := G))).app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩ :=
          { obj := fun r =>
              { fst := { fst := r.snd, snd := r.fst.fst, iso := r.iso.symm }
                snd := r.fst.snd
                iso := r.iso.symm ≪≫ r.fst.iso }
            map := fun φ =>
              { fst := { fst := φ.snd, snd := φ.fst.fst, w := hSsub b _ _ }
                snd := φ.fst.snd
                w := hSsub b _ _ }
            map_id := fun r => Limits.CategoricalPullback.hom_ext
              (Limits.CategoricalPullback.hom_ext rfl rfl) rfl
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext
              (Limits.CategoricalPullback.hom_ext rfl rfl) rfl }
        have hf1 : ∀ p : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩,
            ((a.faceDrop.app ⟨b⟩).toFunctor.obj p).fst = p.fst.snd :=
          fun p => congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.faceDrop_fst
        have hf2 : ∀ p : (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩,
            ((a.faceDrop.app ⟨b⟩).toFunctor.obj p).snd = p.snd :=
          fun p => congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.faceDrop_snd
        have hη : 𝟭 _ ≅ F ⋙ Ginv := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (Limits.CategoricalPullback.mkIso (Iso.refl _) (eqToIso (hf1 p).symm)
              (hSsub b _ _))
            (eqToIso (hf2 p).symm) (hSsub b _ _))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · apply Limits.CategoricalPullback.hom_ext
              · exact hGsub b _ _
              · exact hGsub b _ _
            · exact hmap_eq a.faceDrop_snd.symm φ)
        have hε : Ginv ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
          (fun r => Limits.CategoricalPullback.mkIso
            (Limits.CategoricalPullback.mkIso
              (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ginv.obj r))
                a.faceDrop_fst))
              (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ginv.obj r))
                a.faceDrop_snd))
              (hSsub b _ _))
            (Iso.refl _) (hSsub b _ _))
          (fun {r₁ r₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · apply Limits.CategoricalPullback.hom_ext
              · exact hGsub b _ _
              · exact hmap_eq a.faceDrop_snd (Ginv.map φ)
            · exact hGsub b _ _)
        exact (CategoryTheory.Equivalence.mk F Ginv hη hε).isEquivalence_functor }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms
