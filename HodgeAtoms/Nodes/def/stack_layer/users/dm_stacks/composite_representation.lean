module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.assembly
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

/-! # Representability of the base change of a composite with a representable étale map -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `f : A ⟶ B` be representable by algebraic spaces with étale projections and `g : B ⟶ C`
any strong transformation of pseudofunctors on schemes. If the 2-fibre product `B ×_C h_T`
along `t : h_T ⟶ C` is represented by an algebraic space, then so is `A ×_C h_T` for the
composite `f ≫ g`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation"]
lemma compositeRepresentation {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
    (R : SpaceRep g t) :
    Nonempty (SpaceRep (f.vcomp g) t) := by
  classical
  have : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    compFibre_small hf R
  have hthin := compFibre_subsingleton hf R
  have hrep : ∀ (b : Scheme.{u}ᵒᵖ) (x : (compClasses f g t).obj b),
      ∃ c, compClass f g t c = x := fun b x => exists_isoClass_eq _ _ _ x
  choose rep hrep' using hrep
  let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (compClasses f g t)).obj ⟨b⟩ ⥤
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x => rep b (pt _ (T := b.unop) x)
      map := fun {x y} k => eqToHom (congrArg (rep b) (hom_eq _ (T := b.unop) k))
      map_id := fun _ => (hthin b _ _).elim _ _
      map_comp := fun _ _ => (hthin b _ _).elim _ _ }
  refine ⟨{
    space := compClasses f g t
    isAlgebraicSpace := compClasses_isAlgebraicSpace hf R
    equiv := E
    isEquivalence := fun b => ?_
    naturality := fun {b b'} v => NatIso.ofComponents (fun x => ?_)
      (fun _ => (hthin b' _ _).elim _ _) }⟩
  · refine
      { faithful := ⟨fun _ => Discrete.hom_eq⟩
        full := ⟨fun {x y} k => ⟨homOfEq _ (T := b.unop) ?_, (hthin b _ _).elim _ _⟩⟩
        essSurj := ⟨fun c => ⟨(show ULift.{u + 1} (Discrete ((compClasses f g t).obj b)) from
          ⟨⟨compClass f g t c⟩⟩), ⟨Classical.choice (compClass_eq_iff.1 (hrep' b _))⟩⟩⟩ }
    haveI : IsGroupoid (A.obj ⟨b⟩) := hf.1 b.unop
    haveI : IsGroupoid (((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)) := (schemeStack T).isGroupoid b.unop
    have := compFibre_isIso ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor k
    exact (hrep' b _).symm.trans ((compClass_eq_iff.2 ⟨asIso k⟩).trans (hrep' b _))
  · refine Classical.choice (compClass_eq_iff.1 ?_)
    refine (hrep' b' _).trans ?_
    exact (congrArg ((compClasses f g t).map v) (hrep' b _).symm).trans (map_isoClass _ _ _ v _)

end HodgeAtoms.Stack
