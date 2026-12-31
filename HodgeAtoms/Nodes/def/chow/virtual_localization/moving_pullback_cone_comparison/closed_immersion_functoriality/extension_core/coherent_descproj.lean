module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_descent
public section
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
universe w w'
theorem descendProjection [IsGrothendieckAbelian.{w} B]
    {B' : Type*} [Category* B'] [Abelian B'] [HasDerivedCategory B']
    [IsGrothendieckAbelian.{w'} B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B') [G.Additive]
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (full : ∀ U, Function.Bijective (fun t : U ⟶ Q.obj Y => G.map t))
    {Z : DerivedCategory B} (faith : ∀ U, Function.Injective (fun t : U ⟶ Z => G.map t))
    (π : Q.obj (mappingCone f) ⟶ Z) (π₀ : Q.obj (mappingCone d) ⟶ Z) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := fun {A D : CochainComplex B ℤ} (φ : A ⟶ D) =>
      η.app (mappingCone φ) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso φ F)
    ∀ {U V : CochainComplex B' ℤ} (g : U ⟶ V)
      {W : DerivedCategory B'} (p : Q.obj (mappingCone g) ⟶ W) (z : G.obj Z ≅ W)
      (x : Q.obj (R.obj X) ≅ Q.obj U) (y : Q.obj (R.obj Y) ≅ Q.obj V)
      (k : Q.obj (mappingCone (R.map d)) ≅ Q.obj (mappingCone g)),
      CoherentConeMap (R.map d) g x.hom y.hom k.hom →
      G.map π₀ ≫ z.hom = (e d).hom ≫ k.hom ≫ p →
    ∀ {u v c}, CoherentConeMap (R.map f) g u v c →
      (η.app K).hom ≫ u = G.map a ≫ (η.app X).hom ≫ x.hom →
      (η.app L).hom ≫ v = G.map b ≫ (η.app Y).hom ≫ y.hom →
      (e f).hom ≫ c ≫ p = G.map π ≫ z.hom →
      ∃ t, CoherentConeMap f d a b t ∧ t ≫ π₀ = π := by
  intro R e U V g W p z x y k hd he u v c hf hu hv hp
  have hc := hf.comp hd.inv
  rw [IsIso.Iso.inv_hom, IsIso.Iso.inv_hom, IsIso.Iso.inv_hom,
    (Iso.eq_inv_comp _).mpr hu, (Iso.eq_inv_comp _).mpr hv] at hc
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hc
  obtain ⟨t,ht,eq⟩ := descent F G η full _ hc
  refine ⟨t,ht,faith _ ?_⟩
  change G.map (t ≫ π₀) = G.map π
  have h : G.map t ≫ (e d).hom = (e f).hom ≫ c ≫ k.inv := by
    rw [← eq, Iso.hom_inv_id_assoc]
  rw [← cancel_mono z.hom, G.map_comp, Category.assoc, he, ← Category.assoc, h,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hp]
end HodgeAtoms.CoherentConeMap
