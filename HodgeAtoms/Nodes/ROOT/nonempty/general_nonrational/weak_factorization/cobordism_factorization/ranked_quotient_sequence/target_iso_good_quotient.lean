module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- An affine good quotient stays one after replacing the target by an isomorphic one. -/
theorem affineGoodQuotient_comp_targetIso {S : Scheme.{u}} {G W Q Q' : Over S}
    [GrpObj G] [ModObj G W] (q : W ⟶ Q) (e : Q ≅ Q')
    (hq : γ[G, W] ≫ q = snd G W ≫ q)
    (hgood : affineGoodQuotient G W Q inferInstance q hq) :
    ∃ hq' : γ[G, W] ≫ q ≫ e.hom = snd G W ≫ q ≫ e.hom,
      affineGoodQuotient G W Q' inferInstance (q ≫ e.hom) hq' := by
  have hq' : γ[G, W] ≫ q ≫ e.hom = snd G W ≫ q ≫ e.hom := by
    rw [← Category.assoc, hq, Category.assoc]
  refine ⟨hq', ?_⟩
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  have haff : IsAffineHom (q ≫ e.hom).left := by
    have : IsAffineHom q.left := hgood.1
    rw [Over.comp_left]
    infer_instance
  have hsurj : Surjective (q ≫ e.hom).left := by
    have : Surjective q.left := hgood.2.1
    rw [Over.comp_left]
    infer_instance
  refine affineGoodQuotient_of_sectionwise G W Q' (q ≫ e.hom) (congrArg Over.Hom.left hq')
    haff hsurj fun O => ?_
  obtain ⟨hinj, hsur⟩ := affineGoodQuotient_sectionwise G W Q q (congrArg Over.Hom.left hq)
    hgood (e.hom.left ⁻¹ᵁ O)
  have hbij := ConcreteCategory.bijective_of_isIso (e.hom.left.app O)
  refine ⟨hinj.comp hbij.1, fun s hs => ?_⟩
  obtain ⟨t, ht⟩ := hsur s hs
  obtain ⟨t', ht'⟩ := hbij.2 t
  exact ⟨t', (congrArg (q.left.app (e.hom.left ⁻¹ᵁ O)) ht').trans ht⟩

end HodgeAtoms
