module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.charts

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- An affine good quotient stays one after replacing the group and the source by isomorphic
ones, compatibly with the actions. -/
theorem affineGoodQuotient_of_equivariantIso {S : Scheme.{u}} {G G' W W' Q : Over S}
    [GrpObj G] [GrpObj G'] [ModObj G W] [ModObj G' W'] (e : G ≅ G') (α : W ≅ W')
    (h : γ[G, W] ≫ α.hom = (e.hom ⊗ₘ α.hom) ≫ γ[G', W']) (q : W' ⟶ Q)
    (hq' : γ[G', W'] ≫ q = snd G' W' ≫ q)
    (hgood : affineGoodQuotient G' W' Q inferInstance q hq') :
    ∃ hq : γ[G, W] ≫ α.hom ≫ q = snd G W ≫ α.hom ≫ q,
      affineGoodQuotient G W Q inferInstance (α.hom ≫ q) hq := by
  have hq : γ[G, W] ≫ α.hom ≫ q = snd G W ≫ α.hom ≫ q := by
    rw [← Category.assoc, h, Category.assoc, hq', tensorHom_snd_assoc]
  refine ⟨hq, ?_⟩
  have h' : γ[G', W'] ≫ α.inv = (e.inv ⊗ₘ α.inv) ≫ γ[G, W] := by
    have h1 : γ[G', W'] = (e.inv ⊗ₘ α.inv) ≫ γ[G, W] ≫ α.hom := by
      rw [h, ← Category.assoc, tensorHom_comp_tensorHom, e.inv_hom_id, α.inv_hom_id,
        id_tensorHom_id, Category.id_comp]
    rw [h1, Category.assoc, Category.assoc, α.hom_inv_id, Category.comp_id]
  have : IsIso α.hom.left := inferInstanceAs (IsIso ((Over.forget S).map α.hom))
  have : IsIso α.inv.left := inferInstanceAs (IsIso ((Over.forget S).map α.inv))
  have hinvα : α.hom.left ≫ α.inv.left = 𝟙 _ := by
    rw [← Over.comp_left, α.hom_inv_id, Over.id_left]
  have haff : IsAffineHom (α.hom ≫ q).left := by
    have : IsAffineHom q.left := hgood.1
    rw [Over.comp_left]
    infer_instance
  have hsurj : Surjective (α.hom ≫ q).left := by
    have : Surjective q.left := hgood.2.1
    rw [Over.comp_left]
    infer_instance
  refine affineGoodQuotient_of_sectionwise G W Q (α.hom ≫ q) (congrArg Over.Hom.left hq)
    haff hsurj fun O => ⟨?_, ?_⟩
  · have h1 := (affineGoodQuotient_sectionwise G' W' Q q (congrArg Over.Hom.left hq')
      hgood O).1
    have h2 : Function.Injective (α.hom.left.app (q.left ⁻¹ᵁ O)) :=
      (ConcreteCategory.bijective_of_isIso (α.hom.left.app (q.left ⁻¹ᵁ O))).1
    exact h2.comp h1
  · intro s hs
    have hs1 : SectionsAgree (γ[G, W]).left (snd G W).left s := by
      rw [sectionsAgree_iff]
      intro A ha hb
      have h2 := congrArg ((G ⊗ W).left.presheaf.map (homOfLE ha).op) hs
      refine Eq.trans ?_ (h2.trans ?_)
      · exact ConcreteCategory.comp_apply ((γ[G, W]).left.app ((α.hom ≫ q).left ⁻¹ᵁ O))
          ((G ⊗ W).left.presheaf.map (homOfLE ha).op) s
      · exact (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) s)
    have hle : q.left ⁻¹ᵁ O ≤ α.inv.left ⁻¹ᵁ ((α.hom ≫ q).left ⁻¹ᵁ O) := by
      intro z hz
      change q.left (α.hom.left (α.inv.left z)) ∈ O
      have : α.hom.left (α.inv.left z) = z :=
        congrArg (fun k : W'.left ⟶ W'.left => k z)
          (show α.inv.left ≫ α.hom.left = 𝟙 _ by rw [← Over.comp_left, α.inv_hom_id, Over.id_left])
      rw [this]
      exact hz
    have hs2 := SectionsAgree.appLE (a' := (γ[G', W']).left) (b' := (snd G' W').left)
      α.inv.left (e.inv ⊗ₘ α.inv).left
      (by rw [← Over.comp_left, ← Over.comp_left, h'])
      (by rw [← Over.comp_left, ← Over.comp_left, tensorHom_snd]) hs1 hle
    obtain ⟨t, ht⟩ := exists_app_eq_of_sectionsAgree G' q hq' hgood _ hs2
    refine ⟨t, ?_⟩
    change α.hom.left.app (q.left ⁻¹ᵁ O) (q.left.app O t) = s
    rw [ht, ← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have key : ∀ (f : W.left ⟶ W.left), f = 𝟙 _ → ∀ (A : W.left.Opens) (e : A ≤ f ⁻¹ᵁ A),
        f.appLE A A e = 𝟙 _ := by
      rintro f rfl A e
      change 𝟙 Γ(W.left, A) ≫ W.left.presheaf.map (homOfLE e).op = 𝟙 _
      rw [Category.id_comp]
      exact W.left.presheaf.map_id (Opposite.op A)
    refine (ConcreteCategory.congr_hom (key _ hinvα _ _) s).trans ?_
    rfl

end HodgeAtoms
