module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_connecting
public section
universe w
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms

/-- Descend the projection calculated on a presentation, keeping its coherent
cone identification and its value on the right inclusion. -/
theorem coneSpecialization_globalProjection
    {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B'] [IsGrothendieckAbelian.{w} B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {X Y : CochainComplex B ℤ} (d : X ⟶ Y)
    {K L : CochainComplex B' ℤ} (f : K ⟶ L)
    {C : DerivedCategory B} (full : ∀ U, Function.Bijective (fun t : U ⟶ C => G.map t))
    (p : Q.obj (mappingCone f) ⟶ G.obj C)
    (hp : Epi ((homologyFunctor B' (-1)).map p)) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := η.app (mappingCone d) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso d F)
    ∀ (a : Q.obj (R.obj X) ≅ Q.obj K) (b : Q.obj (R.obj Y) ≅ Q.obj L),
      Q.map (R.map d) ≫ b.hom = a.hom ≫ Q.map f →
      ∃ (π : Q.obj (mappingCone d) ⟶ C) (c : Q.obj (mappingCone (R.map d)) ≅ Q.obj (mappingCone f)),
        CoherentConeMap (R.map d) f a.hom b.hom c.hom ∧
        G.map π = e.hom ≫ c.hom ≫ p ∧ Epi ((homologyFunctor B' (-1)).map (G.map π)) ∧
        G.map (Q.map (mappingCone.inr d) ≫ π) =
          (η.app Y).hom ≫ b.hom ≫ Q.map (mappingCone.inr f) ≫ p := by
  intro R e a b sq
  obtain ⟨c,hc⟩ := CoherentConeMap.exists_of_comm sq
  let m : Q.mapTriangle.obj (mappingCone.triangle (R.map d)) ⟶
      Q.mapTriangle.obj (mappingCone.triangle f) :=
    { hom₁ := a.hom
      hom₂ := b.hom
      hom₃ := c
      comm₁ := hc.comm
      comm₂ := hc.inr
      comm₃ := (Category.assoc _ _ _).trans hc.connecting.symm }
  have : IsIso c := Pretriangulated.isIso₃_of_isIso₁₂ m
    (mappingCone_triangle_distinguished (R.map d)) (mappingCone_triangle_distinguished f)
    (show IsIso a.hom by infer_instance) (show IsIso b.hom by infer_instance)
  obtain ⟨π,hπ⟩ := (full _).2 (e.hom ≫ c ≫ p)
  change G.map π = _ at hπ
  refine ⟨π, asIso c, hc, hπ, ?_, ?_⟩
  · rw [hπ, Functor.map_comp, Functor.map_comp]
    infer_instance
  have inc : G.map (Q.map (mappingCone.inr d)) ≫ e.hom =
      (η.app Y).hom ≫ Q.map (mappingCone.inr (R.map d)) := by
    have nat : G.map (Q.map (mappingCone.inr d)) ≫ (η.app (mappingCone d)).hom =
        (η.app Y).hom ≫ Q.map (R.map (mappingCone.inr d)) :=
      η.hom.naturality (mappingCone.inr d)
    dsimp only [e,Iso.trans_hom,Functor.mapIso_hom]
    rw [← Category.assoc, nat, Category.assoc, ← Q.map_comp, mappingCone.map_inr]
  rw [Functor.map_comp, hπ, ← Category.assoc, inc, Category.assoc,
    ← Category.assoc (Q.map _), hc.inr, Category.assoc]
end HodgeAtoms
