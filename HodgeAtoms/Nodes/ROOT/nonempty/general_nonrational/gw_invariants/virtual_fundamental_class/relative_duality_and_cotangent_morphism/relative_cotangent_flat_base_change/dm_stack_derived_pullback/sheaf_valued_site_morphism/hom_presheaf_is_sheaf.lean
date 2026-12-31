module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.RegularEpi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf.epi_sigma_desc_effectiveEpiFamily

/-!
# The Hom-presheaf of a pullback-preserving functor into a sheaf topos is a sheaf

If `u : C ⥤ Sheaf K (Type w)` preserves pullbacks and sends covering sieves to
epimorphic coproduct maps, then `c ↦ (u(c) ⟶ G)` is a `J`-sheaf for every
target sheaf `G`.
-/

public section

open CategoryTheory Category Limits Opposite

universe w

namespace HodgeAtoms

variable {D : Type w} [Category.{w} D] (K : GrothendieckTopology D)


variable {C : Type w} [Category.{w} C]
variable (J : GrothendieckTopology C)
variable (u : C ⥤ Sheaf K (Type w))
variable [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan u]

/-- For every covering sieve `S` on `c`, the coproduct comparison of the
`u`-images of the arrows of `S` is an epimorphism. Then for every sheaf `G`
the presheaf `u.op ⋙ yoneda.obj G` is a `J`-sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf"]
theorem hom_presheaf_is_sheaf
    (h_epi : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    (G : Sheaf K (Type w)) :
    Presheaf.IsSheaf J (u.op ⋙ yoneda.obj G) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro c S hS x hx
  have : Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) =>
      u.map i.2.1) := h_epi c S hS
  have :
      EffectiveEpiFamily
        (fun i : (Σ d : C, { a : d ⟶ c // S.arrows a }) => u.obj i.1)
        (fun i => u.map i.2.1) :=
    sheaf_epi_sigma_desc_effectiveEpiFamily K
      (fun i : (Σ d : C, { a : d ⟶ c // S.arrows a }) => u.obj i.1)
      (fun i => u.map i.2.1)
  have map_precomp {Y Z : C} (g : Z ⟶ Y) (t : u.obj Y ⟶ G) :
      (u.op ⋙ yoneda.obj G).map g.op t = u.map g ≫ t := rfl
  have hcoe :
      ∀ {Z : Sheaf K (Type w)}
        (i₁ i₂ : Σ d : C, { a : d ⟶ c // S.arrows a })
        (g₁ : Z ⟶ u.obj i₁.1) (g₂ : Z ⟶ u.obj i₂.1),
        g₁ ≫ u.map i₁.2.1 = g₂ ≫ u.map i₂.2.1 →
          g₁ ≫ x i₁.2.1 i₁.2.2 = g₂ ≫ x i₂.2.1 i₂.2.2 := by
    intro Z i₁ i₂ g₁ g₂ hg
    let fst := pullback.fst i₁.2.1 i₂.2.1
    let snd := pullback.snd i₁.2.1 i₂.2.1
    have hpb : IsPullback (u.map fst) (u.map snd) (u.map i₁.2.1) (u.map i₂.2.1) :=
      (IsPullback.of_hasPullback i₁.2.1 i₂.2.1).map u
    set ℓ := hpb.lift g₁ g₂ hg
    have hℓ1 : ℓ ≫ u.map fst = g₁ := hpb.lift_fst g₁ g₂ hg
    have hℓ2 : ℓ ≫ u.map snd = g₂ := hpb.lift_snd g₁ g₂ hg
    have hmatch := hx fst snd i₁.2.2 i₂.2.2 pullback.condition
    simp only [map_precomp] at hmatch
    calc
      g₁ ≫ x i₁.2.1 i₁.2.2
          = (ℓ ≫ u.map fst) ≫ x i₁.2.1 i₁.2.2 := by rw [hℓ1]
      _ = ℓ ≫ u.map fst ≫ x i₁.2.1 i₁.2.2 := by rw [assoc]
      _ = ℓ ≫ u.map snd ≫ x i₂.2.1 i₂.2.2 := by rw [hmatch]
      _ = (ℓ ≫ u.map snd) ≫ x i₂.2.1 i₂.2.2 := by rw [assoc]
      _ = g₂ ≫ x i₂.2.1 i₂.2.2 := by rw [hℓ2]
  let t : u.obj c ⟶ G :=
    EffectiveEpiFamily.desc
      (fun i : (Σ d : C, { a : d ⟶ c // S.arrows a }) => u.obj i.1)
      (fun i => u.map i.2.1)
      (fun i => x i.2.1 i.2.2) hcoe
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    have hfac := EffectiveEpiFamily.fac
      (fun i : (Σ d : C, { a : d ⟶ c // S.arrows a }) => u.obj i.1)
      (fun i => u.map i.2.1)
      (fun i => x i.2.1 i.2.2) hcoe ⟨Y, ⟨f, hf⟩⟩
    rw [map_precomp]
    exact hfac
  · intro t' ht'
    exact EffectiveEpiFamily.uniq
      (fun i : (Σ d : C, { a : d ⟶ c // S.arrows a }) => u.obj i.1)
      (fun i => u.map i.2.1)
      (fun i => x i.2.1 i.2.2) hcoe t' fun i => by
        have hi := ht' i.2.1 i.2.2
        rw [map_precomp] at hi
        exact hi

end HodgeAtoms
