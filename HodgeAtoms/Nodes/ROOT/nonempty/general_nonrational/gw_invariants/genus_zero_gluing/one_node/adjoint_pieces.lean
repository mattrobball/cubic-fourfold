module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Unique

public section
open CategoryTheory
namespace HodgeAtoms

section
variable {M C P : Type*} [Category* M] [Category* C] [Category* P]
  {a : M ⥤ C} {a' : C ⥤ M} (adjA : a ⊣ a') {z : C ⥤ M} {z' : M ⥤ C} (adjZ : z ⊣ z')

/-- If `z` is left inverse to `a`, then so are the right adjoints: evaluation is an isomorphism. -/
theorem isIso_adjoint_value (u : 𝟭 M ≅ a ⋙ z) (W : M) :
    IsIso (u.hom.app (a'.obj (z'.obj W)) ≫ z.map (adjA.counit.app (z'.obj W)) ≫
      adjZ.counit.app W) := by
  let r := (adjA.comp adjZ).ofNatIsoLeft u.symm
  have hr := Adjunction.rightAdjointUniq_hom_app_counit r Adjunction.id W
  change (r.rightAdjointUniq Adjunction.id).hom.app W ≫ 𝟙 _ = u.hom.app _ ≫ (adjA.comp adjZ).counit.app W at hr
  rw [Category.comp_id, Adjunction.comp_counit_app] at hr
  simp only [Functor.comp_obj] at hr
  rw [← hr]
  infer_instance

variable {b : C ⥤ P} {b' : P ⥤ C} (adjB : b ⊣ b') {w : M ⥤ P} {w' : P ⥤ M} (adjW : w ⊣ w')
  {s : P ⥤ M}

/-- **Restriction and value from adjunctions.** Let `w` be the composite of `a` and `b`, let `z` be the
composite of `b` and `s`, and let `s` be left inverse to `w` and `z` to `a`, compatibly. Then the
restriction along `b` over the base and the value along `s` are the images under the right adjoint of
`a` of the unit of `b` and of a map between the direct images, which carries the unit of `b` to the
unit of `z`. -/
theorem exists_adjoint_comparison (e : w ≅ a ⋙ b) (c : z ≅ b ⋙ s) (u : 𝟭 M ≅ a ⋙ z)
    (v : 𝟭 M ≅ w ⋙ s)
    (h : ∀ W, u.hom.app W ≫ c.hom.app (a.obj W) = v.hom.app W ≫ s.map (e.hom.app W))
    {X : C} {Y : P} {T : M} (f : b.obj X ⟶ Y) (g : s.obj Y ⟶ T) :
    ∃ (k : a'.obj (b'.obj Y) ≅ w'.obj Y) (ζ : b'.obj Y ⟶ z'.obj T),
      adjB.homEquiv _ _ f ≫ ζ = adjZ.homEquiv _ _ (c.hom.app X ≫ s.map f ≫ g) ∧
      a'.map (adjB.homEquiv _ _ f) ≫ k.hom =
        adjW.homEquiv _ _ (e.hom.app _ ≫ b.map (adjA.counit.app X) ≫ f) ∧
      a'.map ζ ≫ u.hom.app _ ≫ z.map (adjA.counit.app _) ≫ adjZ.counit.app T =
        k.hom ≫ v.hom.app _ ≫ s.map (adjW.counit.app Y) ≫ g := by
  let r := (adjA.comp adjB).ofNatIsoLeft e.symm
  let k := (r.rightAdjointUniq adjW).app Y
  have hk : w.map k.hom ≫ adjW.counit.app Y =
      e.hom.app _ ≫ b.map (adjA.counit.app (b'.obj Y)) ≫ adjB.counit.app Y := by
    rw [← adjA.comp_counit_app adjB Y]
    exact Adjunction.rightAdjointUniq_hom_app_counit r adjW Y
  let ζ := adjZ.homEquiv _ _ (c.hom.app (b'.obj Y) ≫ s.map (adjB.counit.app Y) ≫ g)
  have hζ : z.map ζ ≫ adjZ.counit.app T = c.hom.app _ ≫ s.map (adjB.counit.app Y) ≫ g :=
    (adjZ.homEquiv _ _).symm_apply_apply _
  have hf : b.map (adjB.homEquiv _ _ f) ≫ adjB.counit.app Y = f :=
    (adjB.homEquiv _ _).symm_apply_apply _
  refine ⟨k, ζ, ?_, ?_, ?_⟩
  · apply (adjZ.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm]
    change z.map _ ≫ (z.map ζ ≫ _) = _
    rw [hζ, ← Category.assoc, c.hom.naturality]
    rw [Functor.comp_map, Category.assoc, ← Category.assoc (s.map _), ← s.map_comp, hf]
  · apply (adjW.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm]
    change w.map _ ≫ (w.map k.hom ≫ _) = _
    rw [hk, ← Category.assoc, e.hom.naturality (a'.map (adjB.homEquiv _ _ f)), Functor.comp_map, Category.assoc,
      ← Category.assoc (b.map _), ← b.map_comp, adjA.counit_naturality (adjB.homEquiv _ _ f), b.map_comp,
      Category.assoc, hf]
  · rw [← Category.assoc, ← Category.assoc k.hom, show a'.map ζ ≫ u.hom.app _ =
        u.hom.app _ ≫ z.map (a.map (a'.map ζ)) from u.hom.naturality _,
      show k.hom ≫ v.hom.app _ = v.hom.app _ ≫ s.map (w.map k.hom) from v.hom.naturality _]
    simp only [Category.assoc]
    erw [← Category.assoc (z.map _), ← z.map_comp, adjA.counit_naturality ζ, z.map_comp,
      Category.assoc (z.map _), hζ, ← Category.assoc (s.map _), ← s.map_comp, hk,
      s.map_comp, s.map_comp, ← Category.assoc (z.map _), c.hom.naturality (adjA.counit.app (b'.obj Y)),
      Functor.comp_map, ← Category.assoc, ← Category.assoc (u.hom.app _), h]
    simp only [Category.assoc, Functor.comp_obj]

end

end HodgeAtoms
