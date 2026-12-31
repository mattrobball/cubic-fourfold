module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_transport
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_descproj
public section
open CategoryTheory CochainComplex DerivedCategory
universe w w₂

namespace HodgeAtoms.CoherentConeMap
open CochainComplex.mappingCone
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory E]
    {X Y : CochainComplex B ℤ}

theorem descendSquare [IsGrothendieckAbelian.{w} C] [IsGrothendieckAbelian.{w₂} E] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : B ⥤ C) (G : C ⥤ E) (F' : B ⥤ D) (G' : D ⥤ E)
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (σ : F ⋙ G ≅ F' ⋙ G')
    {L : DerivedCategory B ⥤ DerivedCategory C} {M : DerivedCategory C ⥤ DerivedCategory E}
    {L' : DerivedCategory B ⥤ DerivedCategory D} {M' : DerivedCategory D ⥤ DerivedCategory E}
    [M.Additive]     (i : Q ⋙ L ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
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
    ∀ {K N : CochainComplex C ℤ} (l : K ⟶ N) {W : DerivedCategory C}
      (π₀ : Q.obj (mappingCone l) ⟶ W) (z : M.obj W ≅ P')
      (x : Q.obj (T.obj K) ≅ Q.obj A) (y : Q.obj (T.obj N) ≅ Q.obj B')
      (k : Q.obj (mappingCone (T.map l)) ≅ Q.obj (mappingCone g)),
      CoherentConeMap (T.map l) g x.hom y.hom k.hom →
      M.map π₀ ≫ z.hom = (j.app (mappingCone l)).hom ≫
        Q.map (mapHomologicalComplexIso l G).hom ≫ k.hom ≫ p' →
      (∀ H, Function.Bijective (fun t : H ⟶ Q.obj N => M.map t)) →
      (∀ H, Function.Injective (fun t : H ⟶ W => M.map t)) →
    ∀ (α : L.obj (Q.obj X) ⟶ Q.obj K) (β : L.obj (Q.obj Y) ⟶ Q.obj N)
      (γ : L.obj Z ⟶ W),
      τ.hom.app (Q.obj X) ≫ M'.map ((i'.app X).hom ≫ u) ≫ (j'.app U).hom ≫ u' =
        M.map α ≫ (j.app K).hom ≫ x.hom →
      τ.hom.app (Q.obj Y) ≫ M'.map ((i'.app Y).hom ≫ v) ≫ (j'.app V).hom ≫ v' =
        M.map β ≫ (j.app N).hom ≫ y.hom →
      τ.hom.app Z ≫ M'.map r ≫ r' = M.map γ ≫ z.hom →
      ∃ t, CoherentConeMap (R.map d) l ((i.app X).inv ≫ α) ((i.app Y).inv ≫ β) t ∧
        t ≫ π₀ = Q.map (mapHomologicalComplexIso d F).inv ≫
          (i.app (mappingCone d)).inv ≫ L.map π ≫ γ := by
  intro R T R' T' s a b h U V f A B' g u v c hf u' v' c' hg Z P P' π p p' r r' hr hr'
    K N l W π₀ z x y k hl hk full faith α β γ hα hβ hγ
  obtain ⟨t,ht,he⟩ := transport F G F' G' σ i j i' j' τ d h f g hf hg π p p' r r' hr hr'
  refine descendProjection G M j full faith _ π₀ g p' z x y k hl ?_ ht ?_ ?_ ?_
  · exact hk.trans (by simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc])
  · rw [hα]
    dsimp only [R, a, Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, M.map_comp]
  · rw [hβ]
    dsimp only [R, a, Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, M.map_comp]
  · let e := i.app (mappingCone d) ≪≫ Q.mapIso (mapHomologicalComplexIso d F)
    rw [← cancel_epi (M.mapIso e).hom]
    rw [hγ] at he
    rw [← Category.assoc]
    refine he.trans ?_
    rw [← Category.assoc (Q.map (mapHomologicalComplexIso d F).inv)]
    change _ = (M.mapIso e).hom ≫ M.map (e.inv ≫ L.map π ≫ γ) ≫ z.hom
    rw [M.map_comp e.inv, Category.assoc (M.map e.inv), ← Functor.mapIso_inv, Iso.hom_inv_id_assoc,
      M.map_comp, Category.assoc]
end HodgeAtoms.CoherentConeMap
