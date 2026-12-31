module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_product
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

public noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor.OplaxMonoidal Opposite
open scoped CategoryTheory.Obj MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- An isomorphism with a product over the second factor gives a coordinate isomorphism preserving the second projection under any fully faithful monoidal functor between cartesian monoidal categories. -/
theorem frameProductCoordinatesOverBase {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Monoidal]
    {H A B : C} {G U W : D}
    (e : G ≅ F.obj H) (i : U ≅ F.obj A) (j : W ≅ F.obj B)
    (w : G ⊗ U ≅ W) (π : W ⟶ U) (hw : w.hom ≫ π = snd G U)
    (p : B ⟶ A) (hp : j.hom ≫ F.map p = π ≫ i.hom) :
    ∃ b : H ⊗ A ≅ B, F.map b.hom = δ F H A ≫ (e.inv ⊗ₘ i.inv) ≫ w.hom ≫ j.hom ∧
      b.hom ≫ p = snd H A := by
  let b := F.preimageIso ((Functor.Monoidal.μIso F H A).symm ≪≫
    (e.symm ⊗ᵢ i.symm) ≪≫ w ≪≫ j)
  have hb : F.map b.hom = δ F H A ≫ (e.inv ⊗ₘ i.inv) ≫ w.hom ≫ j.hom :=
    F.map_preimage _
  refine ⟨b,hb,F.map_injective ?_⟩
  rw [Functor.map_comp, hb, Category.assoc, Category.assoc, Category.assoc, hp,
    ← Category.assoc w.hom, hw, ← Category.assoc (e.inv ⊗ₘ i.inv), tensorHom_snd,
    Category.assoc, i.inv_hom_id, Category.comp_id, δ_snd]

set_option backward.isDefEq.respectTransparency false in
/-- On a trivialized torsor the coordinate algebra identifies over the base with the tensor product of the group algebra of functions and the base algebra. The action becomes comultiplication on the first tensor factor. -/
theorem frameRegularCoordinates {R H A B : Type u} [CommRing R] [CommRing H] [Algebra R H]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    (F : (CommAlgCat.{u} R)ᵒᵖ ⥤ D) [F.Full] [F.Faithful] [F.Monoidal]
    {G U W : D} [MonObj G] [ModObj G W]
    (e : G ≅ F.obj (op (CommAlgCat.of R H)))
    (i : U ≅ F.obj (op (CommAlgCat.of R A)))
    (j : W ≅ F.obj (op (CommAlgCat.of R B)))
    (w : G ⊗ U ≅ W) (π : W ⟶ U) (hw : w.hom ≫ π = snd G U)
    (he : @IsModHom _ _ _ _ _ _ G _ _ W (TauCeti.freeModObj G U) _ w.hom)
    (p : A →ₐ[R] B) (m : H →ₐ[R] H ⊗[R] H) (θ : B →ₐ[R] H ⊗[R] B)
    (hp : j.hom ≫ F.map (CommAlgCat.ofHom p).op = π ≫ i.hom)
    (hm : F.map (CommAlgCat.ofHom m).op = δ F (op (CommAlgCat.of R H))
      (op (CommAlgCat.of R H)) ≫ (e.inv ⊗ₘ e.inv) ≫ μ[G] ≫ e.hom)
    (ht : F.map (CommAlgCat.ofHom θ).op = δ F (op (CommAlgCat.of R H))
      (op (CommAlgCat.of R B)) ≫ (e.inv ⊗ₘ j.inv) ≫ γ[G,W] ≫ j.hom) :
    ∃ b : B ≃ₐ[R] H ⊗[R] A, (∀ a, b (p a) = 1 ⊗ₜ[R] a) ∧
      ∀ x, Algebra.TensorProduct.map (AlgHom.id R H) b.toAlgHom (θ x) =
        (TensorProduct.assoc R H H A) (Algebra.TensorProduct.map m (AlgHom.id R A) (b x)) := by
  obtain ⟨b,hb,hp'⟩ := frameProductCoordinatesOverBase F e i j w π hw (CommAlgCat.ofHom p).op hp
  have hc := frameProductCoordinateMap F e i j w.hom he (CommAlgCat.ofHom m).op b.hom
    (CommAlgCat.ofHom θ).op hm hb ht
  refine ⟨CommAlgCat.algEquivOfIso b.unop, fun a => ?_, fun x => ?_⟩
  · exact congrArg (fun f => f.unop.hom a) hp'
  · exact congrArg (fun f => f.unop.hom x) hc

end HodgeAtoms
