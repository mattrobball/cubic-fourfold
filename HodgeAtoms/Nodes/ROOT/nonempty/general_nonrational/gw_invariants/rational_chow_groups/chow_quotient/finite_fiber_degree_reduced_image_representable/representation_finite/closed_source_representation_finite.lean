module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import Mathlib.AlgebraicGeometry.Morphisms.Finite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed source substack of a finite representable morphism still has finite base-change
representations. -/
@[blueprint "stack_finite_fiber_degree_reduced_image_representable_closed_source_representation_finite"]
theorem finitePointFiberDegree_reduced_image_representable_closedSource_representation_finite
    {B : Scheme.{u}} {S X : StackOver B} (p : StackOver.Hom S X)
    (W : ClosedSubstack S.X)
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
    (R : SpaceRep ((W.inclusionOver S).left.vcomp p.left) t) :
    MorphismProperty.map (@IsFinite.{u}) yoneda R.toBase := by
  classical
  -- The representation of `p ×_X h_T` along `t` given by `hfin`.
  obtain ⟨_, _, hfinTT⟩ := hfin
  obtain ⟨R₁, hR₁⟩ := hfinTT T t
  -- The closed immersion property of the inclusion `W ↪ S.X`, as representability with
  -- `P := MorphismProperty.presheaf @IsClosedImmersion`.
  have hciW : IsRepresentableWith
      (fun {_ : SchemePresheaf.{u}} {_ : Scheme.{u}} (q : _ ⟶ yoneda.obj _) =>
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      (W.inclusionOver S).left := W.isClosedImmersion
  -- The representation of the composite `ι ≫ p` with factorized projection and
  -- closed-immersion base changes of `φ`.
  obtain ⟨Q, φ, hQBase, hQpb⟩ :=
    spaceRep_vcomp_of_representable (W.inclusionOver S).left p.left t hciW R₁
  -- `R` and `Q` represent the same 2-fibre product, so their spaces are isomorphic over `h_T`.
  obtain ⟨e, he⟩ := space_representation_iso_over_base R Q
  rw [hQBase] at he
  -- Unpack the finiteness of `R₁.toBase` into a scheme `A₀` finite over `C`.
  obtain ⟨A₀, C, f₀, hf₀, ⟨ai⟩⟩ := hR₁
  -- The two component isomorphisms of the arrow isomorphism `ai`.
  obtain ⟨α, hα⟩ : ∃ α : yoneda.obj A₀ ≅ R₁.space, α.hom = ai.hom.left :=
    ⟨asIso ai.hom.left, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : yoneda.obj C ≅ yoneda.obj T, β.hom = ai.hom.right :=
    ⟨asIso ai.hom.right, rfl⟩
  -- The commuting square of the arrow isomorphism `ai`.
  have hw : α.hom ≫ R₁.toBase = yoneda.map f₀ ≫ β.hom := by
    rw [hα, hβ]; exact ai.hom.w
  -- The pullback of `φ` along the isomorphism `α.hom : h_{A₀} ≅ R₁.space`.
  obtain ⟨W₀, k₀, q₀, hpull₀, hci₀⟩ := hQpb A₀ α.hom
  obtain ⟨hrep₀, hprop₀⟩ := hci₀
  -- Cancellation helpers for the isomorphisms `e` and `α`, in the association shapes used below.
  have heii : e.hom ≫ e.symm.hom = 𝟙 R.space := e.hom_inv_id
  have heii' : e.symm.hom ≫ e.hom = 𝟙 Q.space := e.symm.hom_inv_id
  have heassoc : ∀ {Z : SchemePresheaf.{u}} (m : Q.space ⟶ Z), e.symm.hom ≫ e.hom ≫ m = m :=
    fun m => by rw [← Category.assoc, heii', Category.id_comp]
  have hαii : α.hom ≫ α.symm.hom = 𝟙 (yoneda.obj A₀) := α.hom_inv_id
  have hαii' : α.symm.hom ≫ α.hom = 𝟙 R₁.space := α.symm.hom_inv_id
  -- Identity test for `q₀ : W₀ ⟶ h_{A₀}` at `A₀`: the pullback of `q₀` along `𝟙` is a scheme
  -- `b`, and `snd : b ⟶ A₀` is a closed immersion of schemes.
  obtain ⟨b, snd, fst, hpull₁⟩ := hrep₀ (𝟙 (yoneda.obj A₀))
  have hciSnd : AlgebraicGeometry.IsClosedImmersion snd := hprop₀ (𝟙 (yoneda.obj A₀)) fst snd hpull₁
  have hfst : IsIso fst := hpull₁.isIso_fst_of_isIso
  have hw₁ : fst ≫ q₀ = yoneda.map snd := hpull₁.w.trans (Category.comp_id _)
  -- Right-assoc forms of the two content equations, for rewriting inside associator chains.
  have hpull₀w' : ∀ {Z : SchemePresheaf.{u}} (m : R₁.space ⟶ Z),
      k₀ ≫ φ ≫ m = q₀ ≫ α.hom ≫ m := fun m => by
    rw [← Category.assoc, hpull₀.w, Category.assoc]
  have hw₁' : ∀ {Z : SchemePresheaf.{u}} (m : yoneda.obj A₀ ⟶ Z),
      fst ≫ q₀ ≫ m = yoneda.map snd ≫ m := fun m => by
    rw [← Category.assoc, hw₁]
  -- `R.space ≅ W₀` over `h_{A₀}`: the pullback of the projection `χ` along the identity.
  have hcomm : (k₀ ≫ e.symm.hom) ≫ (e.hom ≫ φ ≫ α.symm.hom) = q₀ ≫ (𝟙 (yoneda.obj A₀)) := by
    rw [Category.comp_id]
    simp only [Category.assoc]
    rw [heassoc, ← Category.assoc, hpull₀.w, Category.assoc, hαii, Category.comp_id]
  have hsq : IsPullback (k₀ ≫ e.symm.hom) q₀ (e.hom ≫ φ ≫ α.symm.hom) (𝟙 (yoneda.obj A₀)) := by
    refine ⟨⟨hcomm⟩, ⟨CategoryTheory.Limits.PullbackCone.IsLimit.mk hcomm
      (fun s => hpull₀.lift (s.fst ≫ e.hom) s.snd ?_)
      (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)⟩⟩
    · have hsw : s.fst ≫ (e.hom ≫ φ ≫ α.symm.hom) = s.snd :=
        s.condition.trans (Category.comp_id _)
      rw [← hsw]
      simp only [Category.assoc]
      rw [hαii', Category.comp_id]
    · have hlift : (s.fst ≫ e.hom) ≫ φ = s.snd ≫ α.hom := by
        have hsw : s.fst ≫ (e.hom ≫ φ ≫ α.symm.hom) = s.snd :=
          s.condition.trans (Category.comp_id _)
        rw [← hsw]
        simp only [Category.assoc]
        rw [hαii', Category.comp_id]
      have hlf : hpull₀.lift (s.fst ≫ e.hom) s.snd hlift ≫ k₀ = s.fst ≫ e.hom :=
        hpull₀.lift_fst _ _ _
      calc hpull₀.lift (s.fst ≫ e.hom) s.snd hlift ≫ (k₀ ≫ e.symm.hom)
          = (hpull₀.lift (s.fst ≫ e.hom) s.snd hlift ≫ k₀) ≫ e.symm.hom :=
            (Category.assoc _ _ _).symm
        _ = (s.fst ≫ e.hom) ≫ e.symm.hom := by rw [hlf]
        _ = s.fst ≫ (e.hom ≫ e.symm.hom) := Category.assoc _ _ _
        _ = s.fst ≫ 𝟙 R.space := by rw [heii]
        _ = s.fst := Category.comp_id _
    · exact hpull₀.lift_snd _ _ _
    · have hmk : m ≫ k₀ = s.fst ≫ e.hom := by
        calc m ≫ k₀ = m ≫ (k₀ ≫ (e.symm.hom ≫ e.hom)) := by
              rw [heii', Category.comp_id]
          _ = (m ≫ (k₀ ≫ e.symm.hom)) ≫ e.hom := (Category.assoc _ _ _).symm
          _ = s.fst ≫ e.hom := by rw [hm₁]
      refine hpull₀.hom_ext ?_ ?_
      · rw [hmk, hpull₀.lift_fst _ _ _]
      · rw [hm₂, hpull₀.lift_snd _ _ _]
  have hk₀' : IsIso (k₀ ≫ e.symm.hom) := hsq.isIso_fst_of_isIso
  -- The scheme isomorphism `γ : C ≅ T` underlying the right component of the arrow iso.
  obtain ⟨γ, hγ⟩ : ∃ γ : C ≅ T, yoneda.map γ.hom = β.hom :=
    ⟨Yoneda.fullyFaithful.preimageIso (asIso β.hom),
      Yoneda.fullyFaithful.map_preimage β.hom⟩
  have : AlgebraicGeometry.IsClosedImmersion snd := hciSnd
  -- The key equation: `R.toBase` transported along `Λ = fst ≫ k₀ ≫ e.symm.hom` is
  -- `yoneda.map snd ≫ yoneda.map f₀ ≫ β.hom`.
  have hkey : (fst ≫ (k₀ ≫ e.symm.hom)) ≫ R.toBase =
      yoneda.map snd ≫ (yoneda.map f₀ ≫ β.hom) := by
    rw [← he]
    simp only [Category.assoc]
    rw [heassoc, hpull₀w', hw₁', hw]
  -- The composite `snd ≫ f₀ ≫ γ.hom` is finite (closed immersion, then finite, then iso).
  have hfinG : IsFinite (snd ≫ f₀ ≫ γ.hom) := by
    have h1 : IsFinite (f₀ ≫ γ.hom) := inferInstance
    exact inferInstance
  -- Assemble the arrow isomorphism witnessing `MorphismProperty.map`.
  show ∃ (X' Y' : Scheme.{u}) (f' : X' ⟶ Y') (_ : IsFinite f'),
    Nonempty (Arrow.mk (yoneda.map f') ≅ Arrow.mk R.toBase)
  refine ⟨b, T, snd ≫ f₀ ≫ γ.hom, hfinG, ⟨Arrow.isoMk' _ _
    (asIso (fst ≫ (k₀ ≫ e.symm.hom))) (Iso.refl (yoneda.obj T)) ?_⟩⟩
  show (fst ≫ (k₀ ≫ e.symm.hom)) ≫ R.toBase =
    yoneda.map (snd ≫ f₀ ≫ γ.hom) ≫ (𝟙 (yoneda.obj T))
  rw [hkey, yoneda.map_comp, yoneda.map_comp, hγ, Category.comp_id]

end HodgeAtoms.Stack
