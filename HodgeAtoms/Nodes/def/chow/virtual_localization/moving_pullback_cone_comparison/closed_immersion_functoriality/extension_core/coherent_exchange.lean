module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_change
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms.CoherentConeMap
open CochainComplex.mappingCone
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory E]
    {X Y : CochainComplex B ℤ}

/-- A base-change isomorphism that agrees with termwise pullback on complexes
also agrees on cones, with both cone comparisons included. -/
theorem exchange [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : B ⥤ C) (G : C ⥤ E) (F' : B ⥤ D) (G' : D ⥤ E)
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (σ : F ⋙ G ≅ F' ⋙ G')
    {L : DerivedCategory B ⥤ DerivedCategory C} {M : DerivedCategory C ⥤ DerivedCategory E}
    {L' : DerivedCategory B ⥤ DerivedCategory D} {M' : DerivedCategory D ⥤ DerivedCategory E}
    (i : Q ⋙ L ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (j : Q ⋙ M ≅ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (i' : Q ⋙ L' ≅ F'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (j' : Q ⋙ M' ≅ G'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    (τ : L ⋙ M ≅ L' ⋙ M') (d : X ⟶ Y) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let T := G.mapHomologicalComplex (ComplexShape.up ℤ)
    let R' := F'.mapHomologicalComplex (ComplexShape.up ℤ)
    let T' := G'.mapHomologicalComplex (ComplexShape.up ℤ)
    let s := Functor.mapHomologicalComplexCompIso σ (ComplexShape.up ℤ)
    let a := fun K => M.mapIso (i.app K) ≪≫ j.app (R.obj K)
    let b := fun K => M'.mapIso (i'.app K) ≪≫ j'.app (R'.obj K)
    let e := M.mapIso (i.app (mappingCone d) ≪≫ Q.mapIso (mapHomologicalComplexIso d F)) ≪≫
      j.app (mappingCone (R.map d)) ≪≫ Q.mapIso (mapHomologicalComplexIso (R.map d) G)
    let e' := M'.mapIso (i'.app (mappingCone d) ≪≫ Q.mapIso (mapHomologicalComplexIso d F')) ≪≫
      j'.app (mappingCone (R'.map d)) ≪≫ Q.mapIso (mapHomologicalComplexIso (R'.map d) G')
    (∀ K, τ.hom.app (Q.obj K) ≫ (b K).hom = (a K).hom ≫ Q.map (s.hom.app K)) →
      CoherentConeMap (T.map (R.map d)) (T'.map (R'.map d))
        ((a X).inv ≫ τ.hom.app (Q.obj X) ≫ (b X).hom)
        ((a Y).inv ≫ τ.hom.app (Q.obj Y) ≫ (b Y).hom)
        (e.inv ≫ τ.hom.app (Q.obj (mappingCone d)) ≫ e'.hom) := by
  intro R T R' T' s a b e e' h
  rw [h X, h Y, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have nat : M.map (Q.map (mapHomologicalComplexIso d F).hom) ≫ (j.app _).hom =
      (j.app _).hom ≫ Q.map (T.map (mapHomologicalComplexIso d F).hom) :=
    j.hom.naturality _
  have nat' : M'.map (Q.map (mapHomologicalComplexIso d F').hom) ≫ (j'.app _).hom =
      (j'.app _).hom ≫ Q.map (T'.map (mapHomologicalComplexIso d F').hom) :=
    j'.hom.naturality _
  have he : e.hom = (a (mappingCone d)).hom ≫ Q.map (T.map (mapHomologicalComplexIso d F).hom) ≫
      Q.map (mapHomologicalComplexIso (R.map d) G).hom := by
    dsimp only [e,a,Iso.trans_hom,Functor.mapIso_hom]
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (M.map (Q.map _)), nat,
      Category.assoc, Category.assoc]
  have he' : e'.hom = (b (mappingCone d)).hom ≫ Q.map (T'.map (mapHomologicalComplexIso d F').hom) ≫
      Q.map (mapHomologicalComplexIso (R'.map d) G').hom := by
    dsimp only [e',b,Iso.trans_hom,Functor.mapIso_hom]
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (M'.map (Q.map _)), nat',
      Category.assoc, Category.assoc]
  have eq : e.inv ≫ τ.hom.app (Q.obj (mappingCone d)) ≫ e'.hom =
      Q.map ((mapHomologicalComplexIso (R.map d) G).inv ≫
        T.map (mapHomologicalComplexIso d F).inv ≫ s.hom.app (mappingCone d) ≫
        T'.map (mapHomologicalComplexIso d F').hom ≫
        (mapHomologicalComplexIso (R'.map d) G').hom) := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, he, he',
      ← Category.assoc (τ.hom.app _), h]
    simp only [Functor.map_comp,Category.assoc]
    rw [← Category.assoc (Q.map (mapHomologicalComplexIso (R.map d) G).hom),
      ← Q.map_comp (mapHomologicalComplexIso (R.map d) G).hom, Iso.hom_inv_id, Q.map_id, Category.id_comp, ← Category.assoc (Q.map (T.map _)),
      ← Q.map_comp (T.map (mapHomologicalComplexIso d F).hom), ← T.map_comp (mapHomologicalComplexIso d F).hom, Iso.hom_inv_id, T.map_id, Q.map_id, Category.id_comp]
  rw [eq]
  exact changeComp F G F' G' σ d
end HodgeAtoms.CoherentConeMap
