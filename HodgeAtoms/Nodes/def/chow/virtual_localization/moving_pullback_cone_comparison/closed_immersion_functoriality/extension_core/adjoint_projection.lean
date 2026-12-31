module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.global_projection
public section
universe w
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms
/-- A cone over an adjoint mate inherits the total-site projection.
The resulting map on the right is the direct image of the second arrow. -/
theorem coneSpecialization_adjointProjection
    {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B'] [IsGrothendieckAbelian.{w} B']
    (F : B ⥤ B') [F.Additive] {G : DerivedCategory B ⥤ DerivedCategory B'}
    {U : DerivedCategory B' ⥤ DerivedCategory B} (adj : G ⊣ U)
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {X Y : CochainComplex B ℤ} (d : X ⟶ Y)
    {K L : CochainComplex B' ℤ} (f : K ⟶ L)
    {A : DerivedCategory B} {N Z : DerivedCategory B'}
    (hn : IsIso (adj.counit.app N)) (hz : IsIso (adj.counit.app Z))
    (x : Q.obj X ≅ A) (y : Q.obj Y ≅ U.obj N)
    (i : G.obj A ≅ Q.obj K) (j : Q.obj L ≅ N)
    (hd : Q.map d ≫ y.hom = x.hom ≫ adj.homEquiv A N (i.hom ≫ Q.map f ≫ j.hom))
    (β : N ⟶ Z) (p : Q.obj (mappingCone f) ⟶ Z)
    (hp : Epi ((homologyFunctor B' (-1)).map p))
    (hr : Q.map (mappingCone.inr f) ≫ p = j.hom ≫ β) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := η.app (mappingCone d) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso d F)
    let a := (η.app X).symm ≪≫ G.mapIso x ≪≫ i
    let b := (η.app Y).symm ≪≫ G.mapIso y ≪≫ asIso (adj.counit.app N) ≪≫ j.symm
    ∃ (π : Q.obj (mappingCone d) ⟶ U.obj Z)
      (c : Q.obj (mappingCone (R.map d)) ≅ Q.obj (mappingCone f)),
      CoherentConeMap (R.map d) f a.hom b.hom c.hom ∧
      G.map π ≫ adj.counit.app Z = e.hom ≫ c.hom ≫ p ∧
      Epi ((homologyFunctor B' (-1)).map (G.map π)) ∧
      Q.map (mappingCone.inr d) ≫ π = y.hom ≫ U.map β := by
  intro R e a b
  have full (T : DerivedCategory B) :
      Function.Bijective (fun t : T ⟶ U.obj Z => G.map t) := by
    constructor
    · intro u v h
      apply (adj.homEquiv T Z).symm.injective
      simp only [Adjunction.homEquiv_counit, show G.map u = G.map v from h]
    · intro u
      refine ⟨adj.homEquiv T Z (u ≫ adj.counit.app Z), ?_⟩
      apply (cancel_mono (adj.counit.app Z)).mp
      exact (adj.homEquiv T Z).symm_apply_apply _
  have sq : Q.map (R.map d) ≫ b.hom = a.hom ≫ Q.map f := by
    have nat : Q.map (R.map d) ≫ (η.app Y).inv = (η.app X).inv ≫ G.map (Q.map d) :=
      η.inv.naturality d
    have mate : G.map (adj.homEquiv A N (i.hom ≫ Q.map f ≫ j.hom)) ≫ adj.counit.app N =
        i.hom ≫ Q.map f ≫ j.hom := (adj.homEquiv A N).symm_apply_apply _
    dsimp only [a,b,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom]
    rw [← Category.assoc, nat, Category.assoc, ← Category.assoc (G.map _), ← G.map_comp,
      hd, G.map_comp, Category.assoc, ← Category.assoc (G.map (adj.homEquiv _ _ _)), mate]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hep : Epi ((homologyFunctor B' (-1)).map (p ≫ inv (adj.counit.app Z))) := by
    rw [Functor.map_comp]; infer_instance
  obtain ⟨π,c,hc,eq,epi,inc⟩ := coneSpecialization_globalProjection F G η d f full
    (p ≫ inv (adj.counit.app Z)) hep a b sq
  refine ⟨π,c,hc,?_,epi,?_⟩
  · rw [eq]; simp only [e,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  apply (full _).1
  dsimp only
  rw [inc,Functor.map_comp]
  dsimp only [b,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom]
  rw [← Category.assoc (Q.map _), hr]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]
  have nat : G.map (U.map β) ≫ adj.counit.app Z = adj.counit.app N ≫ β := adj.counit.naturality β
  rw [← Category.assoc (adj.counit.app N), ← nat]
  rw [Category.assoc (G.map (U.map β)), IsIso.hom_inv_id, Category.comp_id]
end HodgeAtoms
