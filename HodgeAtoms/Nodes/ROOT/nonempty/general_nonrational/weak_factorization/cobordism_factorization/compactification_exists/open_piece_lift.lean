module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.section_lift

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Let `r : Y' ⟶ Y` be an equivariant separated morphism that is an isomorphism over the open set
`W`. An equivariant open immersion into `Y` with image in `W` lifts to an equivariant open immersion
into `Y'`, whose image is the full preimage; closed subschemes of the source that are closed in `Y`
stay closed in `Y'`. -/
@[blueprint "equivariant_open_piece_lift"]
theorem exists_equivariant_openImmersion_lift {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {L Y Y' : Over S} [ModObj G L] [ModObj G Y] [ModObj G Y'] (r : Y' ⟶ Y) [IsModHom G r]
    [IsSeparated r.left] (W : Y.left.Opens) [IsIso (r.left ∣_ W)] (k : L ⟶ Y) [IsModHom G k]
    [IsOpenImmersion k.left] (hk : ∀ x, k.left x ∈ W) :
    ∃ k' : L ⟶ Y', k' ≫ r = k ∧ IsOpenImmersion k'.left ∧ IsModHom G k' ∧
      Set.range k'.left = r.left ⁻¹' Set.range k.left ∧
      ∀ {X : Over S} (s : X ⟶ L), IsClosedImmersion (s ≫ k).left →
        IsClosedImmersion (s ≫ k').left ∧
          Set.range (s ≫ k').left = r.left ⁻¹' Set.range (s ≫ k).left := by
  have hrange : Set.range k.left ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hk x
  let l : L.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι k.left hrange
  have hl : l ≫ W.ι = k.left := IsOpenImmersion.lift_fac _ _ _
  have hlo : IsOpenImmersion l := by
    have : IsOpenImmersion (l ≫ W.ι) := by rw [hl]; infer_instance
    exact IsOpenImmersion.of_comp l W.ι
  let t : L.left ⟶ Y'.left := l ≫ inv (r.left ∣_ W) ≫ (r.left ⁻¹ᵁ W).ι
  have ht : t ≫ r.left = k.left := by
    simp only [t, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hl]
  have hto : IsOpenImmersion t := inferInstance
  let k' : L ⟶ Y' := Over.homMk t (by rw [← Over.w r, ← Category.assoc, ht, Over.w k])
  have h : k' ≫ r = k := Over.OverMorphism.ext ht
  have hinj : ∀ y y' : Y'.left, r.left y ∈ W → r.left y = r.left y' → y = y' := by
    intro y y' hy hyy
    have hy' : r.left y' ∈ W := hyy ▸ hy
    have h1 : (r.left ∣_ W) ⟨y, hy⟩ = (r.left ∣_ W) ⟨y', hy'⟩ := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe r.left W ⟨y, hy⟩).trans
        (Eq.trans hyy (morphismRestrict_base_coe r.left W ⟨y', hy'⟩).symm)
    exact congrArg Subtype.val ((r.left ∣_ W).isOpenEmbedding.injective h1)
  have hval : ∀ x, r.left (t x) = k.left x := fun x => congrArg (fun q : L.left ⟶ Y.left => q x) ht
  refine ⟨k', h, hto, ⟨Over.OverMorphism.ext ?_⟩, ?_, ?_⟩
  · have h1 : (γ[G, L] ≫ k') ≫ r = ((G ◁ k') ≫ γ[G, Y']) ≫ r := by
      have hr : γ[G, Y'] ≫ r = (G ◁ r) ≫ γ[G, Y] := IsModHom.smul_hom
      have hk' : γ[G, L] ≫ k = (G ◁ k) ≫ γ[G, Y] := IsModHom.smul_hom
      rw [Category.assoc, h, Category.assoc, hr, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, h, hk']
    refine eq_of_comp_eq_of_isIso_restrict r.left W _ _ (congrArg CommaMorphism.left h1) fun z => ?_
    have h2 : (γ[G, L] ≫ k').left ≫ r.left = (γ[G, L]).left ≫ k.left := by
      rw [← Over.comp_left, Category.assoc, h, Over.comp_left]
    rw [h2]
    exact hk ((γ[G, L]).left z)
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, (hval x).symm⟩
    · rintro y ⟨x, hx⟩
      exact ⟨x, hinj (t x) y (by rw [hval]; exact hk x) ((hval x).trans hx)⟩
  · intro X s hs
    have h3 : (s ≫ k').left ≫ r.left = (s ≫ k).left := by
      rw [← Over.comp_left, Category.assoc, h]
    have h4 : ∀ x, r.left ((s ≫ k').left x) = (s ≫ k).left x := fun x =>
      congrArg (fun q : X.left ⟶ Y.left => q x) h3
    have hc : IsClosedImmersion ((s ≫ k').left ≫ r.left) := by rwa [h3]
    refine ⟨IsClosedImmersion.of_comp (s ≫ k').left r.left, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, (h4 x).symm⟩
    · rintro y ⟨x, hx⟩
      refine ⟨x, hinj _ _ ?_ ((h4 x).trans hx)⟩
      rw [h4]
      have h5 : (s ≫ k).left x = k.left (s.left x) := by rw [Over.comp_left]; rfl
      rw [h5]
      exact hk _

end HodgeAtoms
