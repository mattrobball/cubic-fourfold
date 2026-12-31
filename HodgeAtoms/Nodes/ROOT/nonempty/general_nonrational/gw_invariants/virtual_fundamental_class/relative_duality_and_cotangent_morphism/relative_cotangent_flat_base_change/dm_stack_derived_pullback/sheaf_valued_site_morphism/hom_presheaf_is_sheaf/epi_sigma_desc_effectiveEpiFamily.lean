module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # Effective epimorphic families in a sheaf topos -/

public section

open CategoryTheory Category Limits Opposite

universe w

namespace HodgeAtoms

variable {D : Type w} [Category.{w} D] (K : GrothendieckTopology D)

/-- In the sheaf topos `Sheaf K (Type w)`, an epimorphic coproduct comparison
`Sigma.desc π` is an effective-epimorphic family. Coproducts in a Grothendieck
topos are universal, so Mathlib's `effectiveEpiFamilyStructOfEffectiveEpiDesc`
applies once the comparison `∐_a (Z ×_{∐ X} X a) ⟶ Z` is known to be an
epimorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf.epi_sigma_desc_effectiveEpiFamily"]
lemma sheaf_epi_sigma_desc_effectiveEpiFamily
    {α : Type w} (X : α → Sheaf K (Type w)) {Y : Sheaf K (Type w)}
    (π : (a : α) → X a ⟶ Y) [HasCoproduct X] [Epi (Sigma.desc π)] :
    EffectiveEpiFamily X π := by
  have : IsRegularEpi (Sigma.desc π) :=
    IsRegularEpiCategory.regularEpiOfEpi (Sigma.desc π)
  have : EffectiveEpi (Sigma.desc π) := inferInstance
  have : ∀ {Z : Sheaf K (Type w)} (g : Z ⟶ ∐ X) (a : α),
      HasPullback g (Sigma.ι X a) := inferInstance
  have : ∀ {Z : Sheaf K (Type w)} (g : Z ⟶ ∐ X),
      HasCoproduct fun a ↦ pullback g (Sigma.ι X a) := inferInstance
  have : ∀ {Z : Sheaf K (Type w)} (g : Z ⟶ ∐ X),
      Epi (Sigma.desc fun a ↦ pullback.fst g (Sigma.ι X a)) := by
    intro Z g
    let F := Discrete.functor X
    let E := colimit.cocone (F ⋙ sheafToPresheaf K (Type w))
    let c := Sheaf.sheafifyCocone E
    let hc := Sheaf.isColimitSheafifyCocone E
      (colimit.isColimit (F ⋙ sheafToPresheaf K (Type w)))
    let e := hc.coconePointUniqueUpToIso (coproductIsCoproduct X)
    let e' : sheafify K E.pt ⟶ (∐ X).obj := e.hom.hom
    let q : E.pt ⟶ (∐ X).obj := toSheafify K E.pt ≫ e'
    have : IsIso e' :=
      inferInstanceAs (IsIso ((sheafToPresheaf K (Type w)).map e.hom))
    have : Presheaf.IsLocallySurjective K (toSheafify K E.pt) := inferInstance
    have : Presheaf.IsLocallySurjective K e' := inferInstance
    have hq : Presheaf.IsLocallySurjective K q :=
      Presheaf.isLocallySurjective_comp K (toSheafify K E.pt) e'
    have hι (a : α) : E.ι.app ⟨a⟩ ≫ q = (Sigma.ι X a).hom := by
      dsimp only [q, e']
      erw [← Category.assoc, ← Sheaf.sheafifyCocone_ι_app_val]
      change (c.ι.app ⟨a⟩ ≫ e.hom).hom = _
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
      rfl
    let r := Sigma.desc fun a ↦ pullback.fst g (Sigma.ι X a)
    apply (Sheaf.isLocallySurjective_iff_epi _).mp
    refine ⟨fun {U} z ↦ ?_⟩
    refine K.superset_covering ?_ (Presheaf.imageSieve_mem K q (g.hom.app (op U) z))
    intro V f hf
    obtain ⟨t, ht⟩ := hf
    let ev := (evaluation Dᵒᵖ (Type w)).obj (op V)
    obtain ⟨⟨a⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev (colimit.isColimit
        (F ⋙ sheafToPresheaf K (Type w)))) t
    change (E.ι.app ⟨a⟩).app (op V) x = t at hx
    have hxx : (Sigma.ι X a).hom.app (op V) x =
        g.hom.app (op V) (Z.obj.map f.op z) := by
      rw [← hι a]
      change q.app (op V) (E.ι.app ⟨a⟩ |>.app (op V) x) = _
      rw [hx, ht]
      exact (g.hom.naturality_apply f.op z).symm
    have hpb := ((IsPullback.of_hasPullback g (Sigma.ι X a)).map
      (sheafToPresheaf K (Type w))).map ev
    obtain ⟨p, hp, _⟩ := Types.exists_of_isPullback hpb
      (Z.obj.map f.op z) x hxx.symm
    refine ⟨(Sigma.ι (fun a ↦ pullback g (Sigma.ι X a)) a).hom.app (op V) p, ?_⟩
    change ((Sigma.ι (fun a ↦ pullback g (Sigma.ι X a)) a) ≫ r).hom.app
      (op V) p = _
    dsimp only [r]
    rw [Sigma.ι_comp_desc]
    exact hp
  exact ⟨⟨effectiveEpiFamilyStructOfEffectiveEpiDesc X π⟩⟩
end HodgeAtoms
