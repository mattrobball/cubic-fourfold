module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exchange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_transfer
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms.CoherentConeMap
open CochainComplex.mappingCone
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory E]
    {X Y : CochainComplex B ℤ}

theorem transport [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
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
    (∀ K, τ.hom.app (Q.obj K) ≫ (b K).hom = (a K).hom ≫ Q.map (s.hom.app K)) →
    ∀ {U V : CochainComplex D ℤ} (f : U ⟶ V)
      {A B' : CochainComplex E ℤ} (g : A ⟶ B')
      {u v c} (_ : CoherentConeMap (R'.map d) f u v c)
      {u' v' c'} (_ : CoherentConeMap (T'.map f) g u' v' c')
      {Z : DerivedCategory B} {P : DerivedCategory D} {P' : DerivedCategory E}
      (π : Q.obj (mappingCone d) ⟶ Z) (p : Q.obj (mappingCone f) ⟶ P)
      (p' : Q.obj (mappingCone g) ⟶ P')
      (r : L'.obj Z ⟶ P) (r' : M'.obj P ⟶ P'),
      L'.map π ≫ r = (i'.app (mappingCone d)).hom ≫
        Q.map (mapHomologicalComplexIso d F').hom ≫ c ≫ p →
      M'.map p ≫ r' = (j'.app (mappingCone f)).hom ≫
        Q.map (mapHomologicalComplexIso f G').hom ≫ c' ≫ p' →
      ∃ k, CoherentConeMap (T.map (R.map d)) g
        ((a X).inv ≫ τ.hom.app (Q.obj X) ≫ M'.map ((i'.app X).hom ≫ u) ≫ (j'.app U).hom ≫ u')
        ((a Y).inv ≫ τ.hom.app (Q.obj Y) ≫ M'.map ((i'.app Y).hom ≫ v) ≫ (j'.app V).hom ≫ v') k ∧
        e.hom ≫ k ≫ p' = M.map (L.map π) ≫ τ.hom.app Z ≫ M'.map r ≫ r' := by
  intro R T R' T' s a b e h U V f A B' g u v c hf u' v' c' hg Z P P' π p p' r r' hr hr'
  have ht := ((exchange F G F' G' σ i j i' j' τ d h).comp (hf.transfer G' M' j')).comp hg
  let k := e.inv ≫ τ.hom.app (Q.obj (mappingCone d)) ≫ M'.map
    ((i'.app (mappingCone d)).hom ≫ Q.map (mapHomologicalComplexIso d F').hom ≫ c) ≫
    (j'.app (mappingCone f)).hom ≫ Q.map (mapHomologicalComplexIso f G').hom ≫ c'
  refine ⟨k, ?_, ?_⟩
  · dsimp only [R', R, k, e, a, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom] at ht ⊢
    simp only [Category.assoc, M'.map_comp, Iso.hom_inv_id_assoc] at ht ⊢
    rw [← Category.assoc (Q.map (mapHomologicalComplexIso _ G').hom),
      ← Q.map_comp (mapHomologicalComplexIso _ G').hom, Iso.hom_inv_id, Q.map_id,
      Category.id_comp, Iso.hom_inv_id_assoc] at ht
    exact ht
  have nat : M.map (L.map π) ≫ τ.hom.app Z =
      τ.hom.app (Q.obj (mappingCone d)) ≫ M'.map (L'.map π) := τ.hom.naturality π
  unfold k
  rw [← Category.assoc (M.map _), nat, Category.assoc (τ.hom.app _), ← Category.assoc (M'.map (L'.map π)),
    ← M'.map_comp, hr]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hr', M'.map_comp]
end HodgeAtoms.CoherentConeMap
