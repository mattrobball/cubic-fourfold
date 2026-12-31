module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Avoiding a closed substack at all field-valued points cuts out an open subscheme on a test
scheme whenever the pullback of the closed substack is represented by a closed immersion. -/
@[blueprint "closed_substack_avoidance_open_factor"]
theorem closedSubstackAvoidanceOpenFactor
    {B : Scheme.{u}} (X : StackOver B) (Z : ClosedSubstack X.X)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
    [Z.objects.IsClosedUnderMapObj]
    (R : SpaceRep Z.objects.ι t)
    (hR : MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion) R.toBase) :
    ∃ V : T.Opens, ∀ (S : Scheme.{u}) (s : S ⟶ T),
      (Z.openComplementObjects X.X).prop ⟨op S⟩
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ↔
        ∃ v : S ⟶ V.toScheme, v ≫ V.ι = s := by
  let W : Scheme.{u} := hR.rep.pullback (𝟙 (yoneda.obj T))
  let f : W ⟶ T := hR.rep.snd (𝟙 (yoneda.obj T))
  have hf_cl : AlgebraicGeometry.IsClosedImmersion f := hR.property_snd (𝟙 (yoneda.obj T))
  let fst : yoneda.obj W ⟶ R.space := hR.rep.fst (𝟙 (yoneda.obj T))
  have hpb : IsPullback fst (yoneda.map f) R.toBase (𝟙 (yoneda.obj T)) :=
    hR.rep.isPullback (𝟙 (yoneda.obj T))
  have : IsIso fst := hpb.isIso_fst_of_isIso
  have hfst_base : fst ≫ R.toBase = yoneda.map f := by
    simpa using hpb.w
  have hZ_iff_factor : ∀ (U : Scheme.{u}) (g : U ⟶ T),
      Z.objects.prop ⟨op U⟩ ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨g⟩⟩) ↔
        ∃ w : U ⟶ W, w ≫ f = g := by
    intro U g
    have : (Z.objects.prop ⟨op U⟩).IsClosedUnderIsomorphisms :=
      Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    constructor
    · intro hZ
      let c : CategoricalPullback (Z.objects.ι.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor :=
        { fst := ⟨(t.app ⟨op U⟩).toFunctor.obj ⟨⟨g⟩⟩, hZ⟩
          snd := ⟨⟨g⟩⟩
          iso := Iso.refl _ }
      have := R.isEquivalence (op U)
      let r : R.space.obj (op U) := ((R.equiv (op U)).inv.obj c).down.as
      let eIso : (R.equiv (op U)).obj ⟨⟨r⟩⟩ ≅ c := (R.equiv (op U)).asEquivalence.counitIso.app c
      have hr : R.toBase.app (op U) r = g := by
        change ((R.equiv (op U)).obj ⟨⟨r⟩⟩).snd.down.as = g
        exact Discrete.eq_of_hom eIso.hom.snd
      refine ⟨(inv fst).app (op U) r, ?_⟩
      have hw : fst.app (op U) ((inv fst).app (op U) r) = r :=
        congrArg (fun τ : R.space ⟶ R.space => τ.app (op U) r) (IsIso.inv_hom_id fst)
      calc ((inv fst).app (op U) r) ≫ f
          = (yoneda.map f).app (op U) ((inv fst).app (op U) r) := rfl
        _ = (fst ≫ R.toBase).app (op U) ((inv fst).app (op U) r) := by rw [hfst_base]
        _ = R.toBase.app (op U) (fst.app (op U) ((inv fst).app (op U) r)) := rfl
        _ = R.toBase.app (op U) r := by rw [hw]
        _ = g := hr
    · rintro ⟨w, rfl⟩
      let r : R.space.obj (op U) := fst.app (op U) w
      have hr : R.toBase.app (op U) r = w ≫ f := by
        change (fst ≫ R.toBase).app (op U) w = _
        rw [hfst_base]; rfl
      let c := (R.equiv (op U)).obj ⟨⟨r⟩⟩
      have hsnd : c.snd = ⟨⟨w ≫ f⟩⟩ := ULift.ext (Discrete.ext hr)
      have hiso : c.fst.obj ≅ (t.app ⟨op U⟩).toFunctor.obj ⟨⟨w ≫ f⟩⟩ :=
        c.iso ≪≫ (t.app ⟨op U⟩).toFunctor.mapIso (eqToIso hsnd)
      exact (Z.objects.prop ⟨op U⟩).prop_of_iso hiso c.fst.property
  let V : T.Opens := ⟨(Set.range f)ᶜ, hf_cl.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine ⟨V, fun S s => ?_⟩
  have hAvoid_iff : (Z.openComplementObjects X.X).prop ⟨op S⟩
        ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk s))) ↔
      ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ S),
        ¬ Z.objects.prop ⟨op (Spec (.of K))⟩ ((t.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨p ≫ s⟩⟩) := by
    constructor
    · intro h K _ p hZ
      have : (Z.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
        Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
      apply h K p
      exact (Z.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (t.naturality p.op.toLoc)).app ⟨⟨s⟩⟩) hZ
    · intro h K _ p hZ
      have : (Z.objects.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
        Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
      apply h K p
      exact (Z.objects.prop _).prop_of_iso
        ((Cat.Hom.toNatIso (t.naturality p.op.toLoc)).symm.app ⟨⟨s⟩⟩) hZ
  rw [hAvoid_iff]
  constructor
  · intro h
    have hsub : Set.range s ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      obtain ⟨z, hzf, hzs⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
      let P : Scheme.{u} := pullback f s
      let K : Type u := P.residueField z
      let p : Spec (.of K) ⟶ S := P.fromSpecResidueField z ≫ pullback.snd f s
      let w : Spec (.of K) ⟶ W := P.fromSpecResidueField z ≫ pullback.fst f s
      have hw : w ≫ f = p ≫ s := by
        simp only [w, p, Category.assoc, pullback.condition]
      exact h K p ((hZ_iff_factor (Spec (.of K)) (p ≫ s)).mpr ⟨w, hw⟩)
    exact ⟨IsOpenImmersion.lift V.ι s hsub, IsOpenImmersion.lift_fac V.ι s hsub⟩
  · rintro ⟨v, rfl⟩ K _ p hZ
    obtain ⟨w, hw⟩ := (hZ_iff_factor (Spec (.of K)) (p ≫ v ≫ V.ι)).mp hZ
    let pt : (Spec (.of K) : Scheme.{u}) := default
    have hmem : (p ≫ v ≫ V.ι) pt ∈ Set.range f := by
      rw [← hw]
      exact ⟨w pt, rfl⟩
    have hnot : (p ≫ v ≫ V.ι) pt ∈ (Set.range f)ᶜ := by
      have : V.ι (v (p pt)) ∈ Set.range V.ι := ⟨v (p pt), rfl⟩
      rw [Scheme.Opens.range_ι] at this
      exact this
    exact hnot hmem

end HodgeAtoms.Stack
