module

public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification

/-!
# Hom-sheafification keeps groupoid fibres

If every fibre of a pseudofunctor `F` on a site is a groupoid, so is every fibre of its
Hom-sheafification `TauCeti.Stack.Prestackification.prestackification J F`: a morphism there is
a global section of the sheafified presheaf of morphisms, which is locally a morphism of `F`;
the local inverses agree on overlaps and glue to an inverse.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory

universe v' u' v u

namespace HodgeAtoms

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.Stack.Prestackification

section
variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (hF : ∀ U : C, IsGroupoid (F.obj (.mk (op U))))

/-- Inversion of local morphisms, as a morphism of presheaves on `Over S`. -/
private noncomputable def presheafHomInv {S : C} (M N : F.obj (.mk (op S))) :
    F.presheafHom M N ⟶ F.presheafHom N M where
  app T := TypeCat.ofHom fun f => haveI := hF T.unop.left; inv f
  naturality T T' g := by
    ext f
    have := hF T.unop.left
    have := hF T'.unop.left
    exact inv_pullHom f g.unop.left T'.unop.hom T'.unop.hom (Over.w g.unop) (Over.w g.unop)

include hF in
/-- A local morphism followed by its inverse is the identity, as presheaves. -/
private theorem lift_presheafHomInv_comp {S : C} (M N : F.obj (.mk (op S))) :
    lift (𝟙 _) (presheafHomInv hF M N) ≫ presheafHomComp M N M =
      toUnit _ ≫ presheafHomId M := by
  ext T f
  have := hF T.unop.left
  refine (presheafHomComp_app_apply M N M T _).trans ?_
  refine (IsIso.hom_inv_id f).trans ?_
  exact (presheafHomId_app_apply M T _).symm

include hF in
/-- The inverse of a local morphism followed by the morphism is the identity, as presheaves. -/
private theorem lift_presheafHomInv_comp' {S : C} (M N : F.obj (.mk (op S))) :
    lift (presheafHomInv hF M N) (𝟙 _) ≫ presheafHomComp N M N =
      toUnit _ ≫ presheafHomId N := by
  ext T f
  have := hF T.unop.left
  refine (presheafHomComp_app_apply N M N T _).trans ?_
  refine (IsIso.inv_hom_id f).trans ?_
  exact (presheafHomId_app_apply N T _).symm

end

/-- The fibres of the Hom-sheafification of a groupoid-valued pseudofunctor are groupoids. -/
theorem isGroupoid_prestackificationFiber {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
    (hF : ∀ U : C, IsGroupoid (F.obj (.mk (op U)))) (U : C)
    [HasSheafify (J.over U) (Type v')] :
    IsGroupoid (TauCeti.Stack.Prestackification.Fiber J F U) := by
  refine ⟨fun {M N} s => ?_⟩
  let a := Fiber.homEquiv M N s
  let t : N ⟶ M := (Fiber.homEquiv N M).symm
    ((J.sheafifySections U).map (presheafHomInv hF M.obj N.obj) a)
  have ht : Fiber.homEquiv N M t =
      (J.sheafifySections U).map (presheafHomInv hF M.obj N.obj) a :=
    Equiv.apply_symm_apply _ _
  refine ⟨t, ?_, ?_⟩
  · apply Fiber.hom_ext
    rw [Fiber.homEquiv_comp, ← Fiber.homMk_id, Fiber.homEquiv_homMk, ht]
    have hpair : ((a, (J.sheafifySections U).map (presheafHomInv hF M.obj N.obj) a) : (_ ⊗ _)) =
        lift ((J.sheafifySections U).map (𝟙 _))
          ((J.sheafifySections U).map (presheafHomInv hF M.obj N.obj)) a :=
      Prod.ext (ConcreteCategory.congr_hom ((J.sheafifySections U).map_id _) _).symm rfl
    rw [hpair, ← ConcreteCategory.comp_apply, Functor.Monoidal.lift_μ_assoc, ← Functor.map_comp,
      lift_presheafHomInv_comp hF, GrothendieckTopology.sheafifySections_map_toUnit_comp,
      presheafHomId_app_apply]
  · apply Fiber.hom_ext
    rw [Fiber.homEquiv_comp, ← Fiber.homMk_id, Fiber.homEquiv_homMk, ht]
    have hpair : (((J.sheafifySections U).map (presheafHomInv hF M.obj N.obj) a, a) : (_ ⊗ _)) =
        lift ((J.sheafifySections U).map (presheafHomInv hF M.obj N.obj))
          ((J.sheafifySections U).map (𝟙 _)) a :=
      Prod.ext rfl (ConcreteCategory.congr_hom ((J.sheafifySections U).map_id _) _).symm
    rw [hpair, ← ConcreteCategory.comp_apply, Functor.Monoidal.lift_μ_assoc, ← Functor.map_comp,
      lift_presheafHomInv_comp' hF, GrothendieckTopology.sheafifySections_map_toUnit_comp,
      presheafHomId_app_apply]

end HodgeAtoms
