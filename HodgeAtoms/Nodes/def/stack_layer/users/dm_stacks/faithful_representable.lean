module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.iso_class_presheaf_algebraic_of_thin
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A space representing the pullback of a morphism `F ×_G h_T ⟶ h_T` along a self-equivalence of
`h_T` represents `F ×_G h_T`. -/
private theorem spaceRep_of_snd {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    (p : StackInGroupoids.Hom (twoFibreProductStack f t) (schemeStack T))
    (i : StackInGroupoids.Hom (schemeStack T) (schemeStack T))
    (hi : ∀ b : Scheme.{u}ᵒᵖ, ((i.app ⟨b⟩).toFunctor).IsEquivalence)
    (R : SpaceRep p i) : Nonempty (SpaceRep f t) := by
  let c : StackInGroupoids.Hom (twoFibreProductStack p i) (twoFibreProductStack f t) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p i
  have hc (b : Scheme.{u}ᵒᵖ) : ((c.app ⟨b⟩).toFunctor).IsEquivalence := by
    have := hi b
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_fst_app.{u + 1, u} p i ⟨b⟩
  exact ⟨{
    space := R.space
    isAlgebraicSpace := R.isAlgebraicSpace
    equiv := fun b => R.equiv b ⋙ (c.app ⟨b⟩).toFunctor
    isEquivalence := fun b =>
      @CategoryTheory.Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (c.app ⟨b⟩).toFunctor
        (R.isEquivalence b) (hc b)
    naturality := fun {b b'} v =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (R.naturality v) (c.app ⟨b'⟩).toFunctor ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (R.equiv b) (Cat.Hom.toNatIso (c.naturality v.toLoc)) ≪≫
        (Functor.associator _ _ _).symm }⟩

/-- A morphism from a Deligne–Mumford stack to an algebraic stack that is faithful on the
groupoids over every scheme is representable by algebraic spaces. -/
theorem isRepresentableWith_of_faithful {F G : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (hF : IsDeligneMumford F) (hG : IsAlgebraicStack G)
    (hf : ∀ b : Scheme.{u}ᵒᵖ, ((f.app ⟨b⟩).toFunctor).Faithful) :
    IsRepresentableWith (fun _ _ _ => True) f := by
  refine ⟨F.isGroupoid, G.isGroupoid, fun T t => ?_⟩
  have hT : IsDeligneMumford (schemeStack T) := schemeStack_isDeligneMumford T
  have hW : IsDeligneMumford (twoFibreProductStack f t) :=
    twoFibreProductStack_isDeligneMumford f t hF hG hT.isAlgebraicStack (hG.diagonal T t)
  let p : StackInGroupoids.Hom (twoFibreProductStack f t) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t
  let i : StackInGroupoids.Hom (schemeStack T) (schemeStack T) :=
    𝟙 (schemeStack T).toSchPseudofunctor
  have hi (b : Scheme.{u}ᵒᵖ) : ((i.app ⟨b⟩).toFunctor).IsEquivalence :=
    inferInstanceAs (𝟭 ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence
  have hthin (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (p.app ⟨b⟩).toFunctor (i.app ⟨b⟩).toFunctor) :
      Subsingleton (c ⟶ d) := by
    refine ⟨fun φ ψ => CategoricalPullback.hom_ext ?_ Discrete.hom_eq⟩
    have h1 : φ.fst.snd = ψ.fst.snd := Discrete.hom_eq
    refine CategoricalPullback.hom_ext ((hf b).map_injective ?_) h1
    have h2 := φ.fst.w
    have h3 := ψ.fst.w
    rw [h1] at h2
    exact (cancel_mono d.fst.iso.hom).1 (h2.trans h3.symm)
  have hgr (b : Scheme.{u}ᵒᵖ) :
      IsGroupoid (CategoricalPullback (p.app ⟨b⟩).toFunctor (i.app ⟨b⟩).toFunctor) :=
    (twoFibreProductStack p i).isGroupoid b.unop
  have := fun b => small_isoClasses_of_isDeligneMumford p hW hT i b
  obtain ⟨R⟩ := spaceRep_from_isoClasses p i
    (isoClassPresheaf_isAlgebraicSpace_of_thin p hW hT i hthin) hgr hthin
  exact ⟨(spaceRep_of_snd f t p i hi R).some, trivial⟩

end HodgeAtoms.Stack
