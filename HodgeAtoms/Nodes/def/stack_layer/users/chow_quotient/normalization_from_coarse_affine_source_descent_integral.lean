module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_integral.source_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_integral.source_irreducible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The source of a descended normalization is integral: if `ν : S ⟶ W` is a morphism over
`Spec K` to an integral closed substack `W`, representable with finite scheme base changes, whose
base change along an étale atlas `p : h_U ⟶ W` is represented by a finite morphism `q : U' ⟶ U`
from a normal scheme that is an isomorphism over a dense open `U₀` with dense inverse image, then
`S` carries an integral closed substack structure whose closed substack is all of `S`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_integral"]
theorem normalization_from_coarse_affine_source_descent_integral (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (_hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (U' : Scheme.{u}) (q : U' ⟶ U)
    (_hqFin : IsFinite q) (_hqNorm : IsNormalScheme U')
    (U₀ : U.Opens) (_hqWit : IsModification.Witness q U₀)
    (S : StackOver (Spec (CommRingCat.of K))) (ν : StackOver.Hom S (W.W.toStackOver X))
    (_hνFin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left)
    (R : SpaceRep ν.left p)
    (_hR : Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase)) :
    ∃ sourceWhole : IntegralClosedSubstack S, sourceWhole.W.objects.prop = ⊤ := by
  have hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S :=
    normalization_source_descent_source_properties K X W S ν _hνFin
  have hSirr : @IrreducibleSpace (dmFiniteTypeProperStacks.points S.X)
      (dmFiniteTypeProperStacks.pointsTopology S.X) :=
    normalization_source_descent_source_irreducible K X W U p _hpEt _hpSurj U' q _hqFin
      _hqNorm U₀ _hqWit S ν _hνFin R _hR
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
    dmFiniteTypeProperStacks.pointsTopology S.X
  have hTopIrr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology S.X)
      (Set.univ : Set (dmFiniteTypeProperStacks.points S.X)) := by
    exact @IrreducibleSpace.isIrreducible_univ _ _ hSirr
  obtain ⟨sourceWhole, hfield⟩ :=
    HodgeAtoms.Stack.exists_integralClosedSubstack_of_isClosed_of_isIrreducible
      S hS Set.univ isClosed_univ hTopIrr
  have hAtlas : ∃ (p' : StackInGroupoids.Hom (schemeStack U') S.X),
      IsRepresentableWith (HoldsViaSome @Etale) p' ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p' := by
    obtain ⟨hR'⟩ := _hR
    let e : yoneda.obj U' ≅ R.space := asIso hR'.hom.left
    let φ := R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left p)
    have hφEt : IsRepresentableWith (HoldsViaSome @Etale) φ :=
      R.firstProjection_isRepresentableWith _hνFin.1 _hpEt
    have hφSurj : IsRepresentableWith (HoldsViaSome @Surjective) φ :=
      R.firstProjection_isRepresentableWith _hνFin.1 _hpSurj
    let eBicat : Bicategory.Equivalence
        (schemeStack U').toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := by
      let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
        CategoryTheory.Pseudofunctor.ofPresheafMap e.hom
      let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') :=
        CategoryTheory.Pseudofunctor.ofPresheafMap e.inv
      let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')) ≅
          mapHom ≫ mapInv :=
        Pseudofunctor.StrongTrans.isoMk
          (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
            (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
              have h : e.inv.app b.as (e.hom.app b.as s.down.as) = s.down.as := by simp
              exact h.symm)))
            (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
          (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
      let counit : mapInv ≫ mapHom ≅
          𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
        Pseudofunctor.StrongTrans.isoMk
          (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
            (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
              have h : e.hom.app b.as (e.inv.app b.as s.down.as) = s.down.as := by simp
              exact h)))
            (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
          (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
      exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
    exact ⟨eBicat.hom.vcomp φ,
      IsRepresentableWith.comp_equivalence eBicat hφEt,
      IsRepresentableWith.comp_equivalence eBicat hφSurj⟩
  have hWhole : sourceWhole.W.objects.prop = ⊤ := by
    obtain ⟨p', hp'E, hp'S⟩ := hAtlas
    letI : IsNormalScheme U' := _hqNorm
    letI : IsReduced U' := IsNormalScheme.isReduced U'
    have hField : ∀ (T : Scheme.{u}) (hT : IsSpecOfField T)
        (t : (schemeStack U').toSchPseudofunctor.obj ⟨op T⟩),
        sourceWhole.W.objects.prop ⟨op T⟩ ((p'.app ⟨op T⟩).toFunctor.obj t) := by
      intro T hT t
      exact (hfield ⟨T, hT, (p'.app ⟨op T⟩).toFunctor.obj t⟩).mpr (Set.mem_univ _)
    have hAll : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (t : (schemeStack U').toSchPseudofunctor.obj T),
        sourceWhole.W.objects.prop T ((p'.app T).toFunctor.obj t) := by
      intro T t
      exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints p' sourceWhole.W hField T t
    have hSAll : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (t : S.X.toSchPseudofunctor.obj T), sourceWhole.W.objects.prop T t := by
      intro T t
      have hid : ((Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor).app T).toFunctor.obj t = t := rfl
      rw [← hid]
      exact ClosedSubstack.map_mem_of_etaleAtlas p' hp'E hp'S
        (Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor)
        sourceWhole.W hAll T t
    ext T t
    constructor
    · intro _
      trivial
    · intro _
      exact hSAll T t
  exact ⟨sourceWhole, hWhole⟩

end HodgeAtoms.Stack.IntegralSubstack
