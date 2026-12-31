module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {X : StackInGroupoids.{u}} {toBaseX : StackInGroupoids.Hom X (schemeStack S)}

/-- The rebracketing `assoc` of the action groupoid is a fibrewise equivalence. -/
theorem actionAssoc_isFiberwiseEquiv (a : DmStackGroupAction (G := G) X toBaseX) :
    a.assoc.IsFiberwiseEquiv := by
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
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let b : Scheme.{u}ᵒᵖ := Opposite.op T
  let F := (a.assoc.app ⟨b⟩).toFunctor
  let Ginv : Limits.CategoricalPullback
      ((groupToBase (G := G)).app ⟨b⟩).toFunctor
      ((Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).toBase.app ⟨b⟩).toFunctor ⥤
      (tripDom (G := G) toBaseX).toSchPseudofunctor.obj ⟨b⟩ :=
    { obj := fun q =>
        { fst := { fst := q.fst, snd := q.snd.fst, iso := q.iso ≪≫ q.snd.iso.symm }
          snd := q.snd.snd
          iso := q.iso }
      map := fun φ =>
        { fst := { fst := φ.fst, snd := φ.snd.fst, w := hSsub b _ _ }
          snd := φ.snd.snd
          w := hSsub b _ _ }
      map_id := fun q => Limits.CategoricalPullback.hom_ext
        (Limits.CategoricalPullback.hom_ext rfl rfl) rfl
      map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext
        (Limits.CategoricalPullback.hom_ext rfl rfl) rfl }
  have hη : 𝟭 _ ≅ F ⋙ Ginv := NatIso.ofComponents
    (fun p => Limits.CategoricalPullback.mkIso
      (Limits.CategoricalPullback.mkIso
        (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.assoc_fst).symm)
        (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.assoc_snd_fst).symm)
        (hSsub b _ _))
      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj p) a.assoc_snd_snd).symm)
      (hSsub b _ _))
    (fun {p₁ p₂} φ => by
      apply Limits.CategoricalPullback.hom_ext
      · apply Limits.CategoricalPullback.hom_ext
        · exact hmap_eq a.assoc_fst.symm φ
        · exact hmap_eq a.assoc_snd_fst.symm φ
      · exact hmap_eq a.assoc_snd_snd.symm φ)
  have hε : Ginv ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
    (fun q => Limits.CategoricalPullback.mkIso
      (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ginv.obj q)) a.assoc_fst))
      (Limits.CategoricalPullback.mkIso
        (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ginv.obj q)) a.assoc_snd_fst))
        (eqToIso (congrArg (fun u => (u.app ⟨b⟩).toFunctor.obj (Ginv.obj q)) a.assoc_snd_snd))
        (hSsub b _ _))
      (hSsub b _ _))
    (fun {q₁ q₂} φ => by
      apply Limits.CategoricalPullback.hom_ext
      · exact hmap_eq a.assoc_fst (Ginv.map φ)
      · apply Limits.CategoricalPullback.hom_ext
        · exact hmap_eq a.assoc_snd_fst (Ginv.map φ)
        · exact hmap_eq a.assoc_snd_snd (Ginv.map φ))
  exact (CategoryTheory.Equivalence.mk F Ginv hη hε).isEquivalence_functor

end HodgeAtoms
