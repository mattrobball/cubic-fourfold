module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_transfer
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms.CoherentConeMap
open CochainComplex.mappingCone
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory E]
    {X Y : CochainComplex B ℤ}

theorem change (F F' : B ⥤ E) [F.Additive] [F'.Additive] (σ : F ≅ F') (d : X ⟶ Y) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let R' := F'.mapHomologicalComplex (ComplexShape.up ℤ)
    let s := NatIso.mapHomologicalComplex σ (ComplexShape.up ℤ)
    CoherentConeMap (R.map d) (R'.map d) (Q.map (s.hom.app X)) (Q.map (s.hom.app Y))
      (Q.map ((mapHomologicalComplexIso d F).inv ≫ s.hom.app (mappingCone d) ≫
        (mapHomologicalComplexIso d F').hom)) := by
  intro R R' s
  have e := mapHomologicalComplexIso_hom_naturality d σ.hom
  change s.hom.app (mappingCone d) ≫ (mapHomologicalComplexIso d F').hom =
    (mapHomologicalComplexIso d F).hom ≫ mappingCone.map (R.map d) (R'.map d)
      (s.hom.app X) (s.hom.app Y) (s.hom.naturality d) at e
  rw [e,Iso.inv_hom_id_assoc,map_eq_mapOfHomotopy]
  exact .ofHomotopy _

omit [HasDerivedCategory E] in
theorem compCone (F : B ⥤ C) (G : C ⥤ E) [F.Additive] [G.Additive] (d : X ⟶ Y) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let T := G.mapHomologicalComplex (ComplexShape.up ℤ)
    (mapHomologicalComplexIso d (F ⋙ G)).inv =
      (mapHomologicalComplexIso (R.map d) G).inv ≫ T.map (mapHomologicalComplexIso d F).inv := by
  intro R T
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl <;>
    simp [mapHomologicalComplexIso, mapHomologicalComplexXIso, R, T] <;>
    simp only [← G.map_comp] <;> simp
  · erw [inl_v_fst_v_assoc, inl_v_snd_v_assoc]
    simp
  · erw [inr_f_fst_v_assoc, inr_f_snd_v_assoc]
    simp

theorem changeComp (F : B ⥤ C) (G : C ⥤ E) (F' : B ⥤ D) (G' : D ⥤ E)
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive] (σ : F ⋙ G ≅ F' ⋙ G') (d : X ⟶ Y) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let T := G.mapHomologicalComplex (ComplexShape.up ℤ)
    let R' := F'.mapHomologicalComplex (ComplexShape.up ℤ)
    let T' := G'.mapHomologicalComplex (ComplexShape.up ℤ)
    let s := Functor.mapHomologicalComplexCompIso σ (ComplexShape.up ℤ)
    CoherentConeMap (T.map (R.map d)) (T'.map (R'.map d))
      (Q.map (s.hom.app X)) (Q.map (s.hom.app Y))
      (Q.map ((mapHomologicalComplexIso (R.map d) G).inv ≫
        T.map (mapHomologicalComplexIso d F).inv ≫ s.hom.app (mappingCone d) ≫
        T'.map (mapHomologicalComplexIso d F').hom ≫
        (mapHomologicalComplexIso (R'.map d) G').hom)) := by
  intro R T R' T' s
  have e : (mapHomologicalComplexIso d (F' ⋙ G')).hom =
      T'.map (mapHomologicalComplexIso d F').hom ≫ (mapHomologicalComplexIso (R'.map d) G').hom := by
    rw [← cancel_epi (mapHomologicalComplexIso d (F' ⋙ G')).inv,Iso.inv_hom_id,compCone F' G' d]
    dsimp only [R',T']
    rw [Category.assoc,← Category.assoc ((G'.mapHomologicalComplex _).map _),
      ← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id]
  have h := change (F ⋙ G) (F' ⋙ G') σ d
  dsimp only at h
  rw [compCone F G d,e,Category.assoc] at h
  exact h

end HodgeAtoms.CoherentConeMap
