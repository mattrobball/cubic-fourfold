module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Gluing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- A commutative square whose horizontal maps are open immersions is cartesian as soon as the
image of the upper one is the inverse image of the image of the lower one. -/
theorem isPullback_of_opensRange_eq_preimage {U V W Z : Scheme.{u}} (i : U ⟶ V) (φ : U ⟶ W)
    (π : V ⟶ Z) (j : W ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ π = φ ≫ j)
    (hr : π ⁻¹ᵁ j.opensRange ≤ i.opensRange) : IsPullback i φ π j := by
  have hl : ∀ s : PullbackCone π j, Set.range s.fst ⊆ Set.range i := by
    rintro s _ ⟨z, rfl⟩
    refine hr (show π (s.fst z) ∈ Set.range j from ⟨s.snd z, ?_⟩)
    rw [← Scheme.Hom.comp_apply, ← s.condition, Scheme.Hom.comp_apply]
  exact ⟨⟨h⟩, ⟨PullbackCone.IsLimit.mk h (fun s => IsOpenImmersion.lift i s.fst (hl s))
    (fun s => IsOpenImmersion.lift_fac i s.fst (hl s))
    (fun s => by
      rw [← cancel_mono j, Category.assoc, ← h, ← Category.assoc, IsOpenImmersion.lift_fac,
        s.condition])
    (fun s m hm _ => by rw [← cancel_mono i, hm, IsOpenImmersion.lift_fac])⟩⟩

/-- Morphisms on the members of a family of opens of `X` which agree on the pairwise intersections
glue to a morphism on the union `V` of the family. If moreover the inverse image of an open `O k` of
the target in each member `U i` is `U i ⊓ U k`, then the inverse image of `O k` in `V` is `U k`. -/
theorem exists_hom_of_opens_family {X Z : Scheme.{u}} {I : Type u} (U : I → X.Opens) (V : X.Opens)
    (hV : V = ⨆ i, U i) (f : ∀ i, (U i).toScheme ⟶ Z)
    (hf : ∀ i j, X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ f i =
      X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ f j)
    (O : I → Z.Opens) (hO : ∀ i k, f i ⁻¹ᵁ O k = (U i).ι ⁻¹ᵁ U k) :
    ∃ π : V.toScheme ⟶ Z, (∀ (i : I) (h : U i ≤ V), X.homOfLE h ≫ π = f i) ∧
      ∀ k, π ⁻¹ᵁ O k = V.ι ⁻¹ᵁ U k := by
  subst hV
  let c := Scheme.Opens.iSupOpenCover U
  have hc : ∀ i j, pullback.fst (c.f i) (c.f j) ≫ f i = pullback.snd (c.f i) (c.f j) ≫ f j := by
    intro i j
    have hp := isPullback_opens_inf_le (le_iSup U i) (le_iSup U j)
    refine (cancel_epi hp.isoPullback.hom).mp ?_
    have h1 : hp.isoPullback.hom ≫ pullback.fst (c.f i) (c.f j) = X.homOfLE inf_le_left :=
      hp.isoPullback_hom_fst
    have h2 : hp.isoPullback.hom ≫ pullback.snd (c.f i) (c.f j) = X.homOfLE inf_le_right :=
      hp.isoPullback_hom_snd
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f i) h1).trans ((hf i j).trans
      ((congrArg (· ≫ f j) h2).symm.trans (Category.assoc _ _ _))))
  have hπ : ∀ (i : I) (h : U i ≤ ⨆ i, U i), X.homOfLE h ≫ c.glueMorphisms f hc = f i :=
    fun i _ => Scheme.Cover.ι_glueMorphisms c f hc i
  refine ⟨c.glueMorphisms f hc, hπ, fun k => ?_⟩
  ext z
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp z.2
  have hz : X.homOfLE (le_iSup U i) ⟨z.1, hi⟩ = z := Subtype.ext (by simp)
  have h1 : c.glueMorphisms f hc z = f i ⟨z.1, hi⟩ :=
    (congrArg (c.glueMorphisms f hc) hz.symm).trans ((Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun g : (U i).toScheme ⟶ Z => g ⟨z.1, hi⟩) (hπ i (le_iSup U i))))
  have h2 : f i ⟨z.1, hi⟩ ∈ O k ↔ z.1 ∈ U k :=
    iff_of_eq (congrArg (fun W : (U i).toScheme.Opens => (⟨z.1, hi⟩ : U i) ∈ W) (hO i k))
  exact (iff_of_eq (congrArg (· ∈ O k) h1)).trans h2

/-- Two morphisms from the union of a family of opens agree if they agree on its members. -/
private theorem hom_ext_of_eq_iSup {X Z : Scheme.{u}} {I : Type u} (W : I → X.Opens) (V : X.Opens)
    (hV : V = ⨆ i, W i) (f g : V.toScheme ⟶ Z)
    (h : ∀ (i : I) (hi : W i ≤ V), X.homOfLE hi ≫ f = X.homOfLE hi ≫ g) : f = g := by
  subst hV
  exact Scheme.Cover.hom_ext (Scheme.Opens.iSupOpenCover W) _ _ fun i => h i (le_iSup W i)

/-- Two morphisms from an open `U` agree if every point of `U` lies in an open on which they
agree. -/
theorem homOfLE_hom_ext_of_forall_mem {X Z : Scheme.{u}} (U : X.Opens) (f g : U.toScheme ⟶ Z)
    (h : ∀ x ∈ U, ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧ X.homOfLE hW ≫ f = X.homOfLE hW ≫ g) :
    f = g := by
  choose W hW hx hfg using fun x : U => h x.1 x.2
  have hU : U = ⨆ x, W x :=
    le_antisymm (fun x hxU => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩)
      (iSup_le hW)
  exact hom_ext_of_eq_iSup W U hU f g fun x _ => hfg x

end HodgeAtoms
