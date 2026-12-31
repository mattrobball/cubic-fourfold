module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v' u' v u

/-- Let `G` be a prestack in groupoids and `z : C ⟶ G` a morphism that every object of `G` lifts
along locally, and along which every automorphism of an object `z(c)` lifts. A morphism out of
`G` is faithful if its composite with `z` is faithful. -/
theorem faithful_of_locallyEssSurj {𝒮 : Type u} [Category.{v} 𝒮] (J : GrothendieckTopology 𝒮)
    {C G H : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v', u'}} [G.IsPrestack J]
    (hG : ∀ T : 𝒮, IsGroupoid (G.obj ⟨op T⟩))
    (z : C ⟶ G) [hz : z.IsLocallyEssSurj J] (Φ : G ⟶ H)
    (hlift : ∀ (T : 𝒮) (c : C.obj ⟨op T⟩)
      (α : (z.app ⟨op T⟩).toFunctor.obj c ⟶ (z.app ⟨op T⟩).toFunctor.obj c),
      ∃ β : c ⟶ c, (z.app ⟨op T⟩).toFunctor.map β = α)
    (hcomp : ∀ T : 𝒮, ((z.app ⟨op T⟩).toFunctor ⋙ (Φ.app ⟨op T⟩).toFunctor).Faithful)
    (T : 𝒮) : ((Φ.app ⟨op T⟩).toFunctor).Faithful := by
  refine ⟨fun {x y} φ ψ h => ?_⟩
  have := hG T
  suffices hα : φ ≫ inv ψ = 𝟙 x by
    rw [← Category.comp_id φ, ← IsIso.inv_hom_id ψ, ← Category.assoc, hα, Category.id_comp]
  have hΦ : (Φ.app ⟨op T⟩).toFunctor.map (φ ≫ inv ψ) = 𝟙 _ := by
    rw [Functor.map_comp, h, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  generalize φ ≫ inv ψ = α at hΦ ⊢
  obtain ⟨R, hR, hcov⟩ := hz.exists_covering_lift x
  refine Pseudofunctor.IsPrestack.hom_ext (F := G) hR fun T' f hf => ?_
  obtain ⟨c, ⟨e⟩⟩ := hcov f hf
  let P := (G.map f.op.toLoc).toFunctor
  let L := (Φ.app ⟨op T'⟩).toFunctor
  let Z := (z.app ⟨op T'⟩).toFunctor
  have h1 : L.map (P.map α) = 𝟙 _ := by
    have n := (Cat.Hom.toNatIso (Φ.naturality f.op.toLoc)).hom.naturality α
    change L.map (P.map α) ≫ _ =
      _ ≫ (H.map f.op.toLoc).toFunctor.map ((Φ.app ⟨op T⟩).toFunctor.map α) at n
    rw [hΦ, CategoryTheory.Functor.map_id, Category.comp_id] at n
    exact (cancel_mono _).1 (n.trans (Category.id_comp _).symm)
  obtain ⟨β, hβ⟩ := hlift T' c (e.hom ≫ P.map α ≫ e.inv)
  have hβ1 : β = 𝟙 c := by
    have := hcomp T'
    apply (Z ⋙ L).map_injective
    rw [CategoryTheory.Functor.map_id]
    change L.map (Z.map β) = 𝟙 (L.obj (Z.obj c))
    rw [hβ, L.map_comp, L.map_comp, h1, Category.id_comp, ← L.map_comp, e.hom_inv_id, L.map_id]
  rw [hβ1, CategoryTheory.Functor.map_id] at hβ
  have h2 : P.map α = e.inv ≫ (e.hom ≫ P.map α ≫ e.inv) ≫ e.hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  change P.map α = P.map (𝟙 x)
  rw [h2, ← hβ, Category.id_comp, e.inv_hom_id, P.map_id]

end HodgeAtoms.Stack
