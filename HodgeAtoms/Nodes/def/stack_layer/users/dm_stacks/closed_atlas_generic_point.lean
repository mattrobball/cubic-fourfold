module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The pullback of a nonempty integral closed substack to a specified étale surjective
scheme atlas is a closed subscheme of the atlas and has a generic component point. -/
@[blueprint "closed_atlas_generic_point"]
theorem exists_closed_atlas_genericPoint {B : Scheme.{u}} (S : StackOver B)
    (D : IntegralClosedSubstack S) (hD : D.dimension ≠ ⊥)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) S.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ U) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S D.W).left p))
      (_ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver S D.W).left p).app T).toFunctor.obj
              ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j),
      ∃ z : Z, ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C := by
  let ι := (ClosedSubstack.inclusionOver S D.W).left
  -- the closed substack `D` pulled back along `p`
  obtain ⟨R, hR⟩ : ∃ R : SpaceRep ι p,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
    D.W.isClosedImmersion.2.2 U p
  let g : yoneda.obj U ⟶ yoneda.obj U := 𝟙 _
  let Z : Scheme.{u} := hR.1.pullback g
  let j : Z ⟶ U := hR.1.snd g
  have hClosed : AlgebraicGeometry.IsClosedImmersion j := hR.property_snd g
  let fst : yoneda.obj Z ⟶ R.space := hR.1.fst g
  have hpb : IsPullback fst (yoneda.map j) R.toBase g := hR.1.isPullback g
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  have hw : fst ≫ R.toBase = yoneda.map j := by simpa [g] using hpb.w
  let ePS : (schemeStack Z).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom fst
  let eInvPS : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (inv fst)
  have thinZ : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) (k l : x ⟶ y), k = l := by
    intro b x y k l
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj Z).obj b)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj Z).obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have thinR : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) (k l : x ⟶ y), k = l := by
    intro b x y k l
    let x' : ULift.{u + 1} (Discrete (R.space.obj b)) := x
    let y' : ULift.{u + 1} (Discrete (R.space.obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  let eEquiv (b : Scheme.{u}ᵒᵖ) :
      CategoryTheory.Equivalence.{u, u} ((schemeStack Z).toSchPseudofunctor.obj ⟨b⟩)
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
    CategoryTheory.Equivalence.mk
      (ePS.app ⟨b⟩).toFunctor
      (eInvPS.app ⟨b⟩).toFunctor
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk x) =
            ULift.up (Discrete.mk ((inv fst).app b (fst.app b x)))
          have h := congrArg (fun φ : yoneda.obj Z ⟶ yoneda.obj Z => φ.app b x)
            (IsIso.hom_inv_id fst)
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h.symm))
        (fun _ => thinZ b _ _ _ _))
      (NatIso.ofComponents
        (fun x => eqToIso (by
          cases x with | up x => cases x with | mk x =>
          change ULift.up (Discrete.mk (fst.app b ((inv fst).app b x))) =
            ULift.up (Discrete.mk x)
          have h := congrArg (fun φ : R.space ⟶ R.space => φ.app b x) (IsIso.inv_hom_id fst)
          exact congrArg (fun y => ULift.up (Discrete.mk y)) h))
        (fun _ => thinR b _ _ _ _))
  let R' : SpaceRep ι p :=
    { space := yoneda.obj Z
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj Z
      equiv := fun b => (ePS.app ⟨b⟩).toFunctor ⋙ R.equiv b
      isEquivalence := fun b =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (ePS.app ⟨b⟩).toFunctor (R.equiv b)
          (eEquiv b).isEquivalence_functor (R.isEquivalence b)
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Cat.Hom.toNatIso (ePS.naturality u.toLoc)) _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (R.naturality u) ≪≫
          (Functor.associator _ _ _).symm }
  let e := R'.bicategoricalEquivalence
  have hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z).toSchPseudofunctor.obj T),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι p).app T).toFunctor.obj
        ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j := by
    intro T φ
    have h := congrArg (fun m => m.app T.as φ.down.as) hw
    exact h
  have hne : Nonempty Z := by
    obtain ⟨pZ, hZe, hZs⟩ := closed_chart_atlas S D.W U p hEt hSurj Z e
    have hdim := D.dimension_eq_atlas Z pZ hZe hZs
    by_contra hZ
    rw [not_nonempty_iff] at hZ
    have hbot : topologicalKrullDim Z = ⊥ := by
      rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
      exact ⟨fun C => hZ.false C.isIrreducible.nonempty.some⟩
    rw [hbot] at hdim
    exact hD hdim.symm
  obtain ⟨z, hGeneric⟩ : ∃ z : Z, ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C := by
    obtain ⟨x⟩ := hne
    obtain ⟨C, hC, -⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
    obtain ⟨z, hz⟩ := QuasiSober.sober hC.1
      (isClosed_of_mem_irreducibleComponents C hC)
    exact ⟨z, C, hC, hz⟩
  exact ⟨Z, j, hClosed, e, hCompat, z, hGeneric⟩

end HodgeAtoms.Stack.IntegralSubstack
