module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transfer_single
public section
open CategoryTheory CochainComplex DerivedCategory
universe w

namespace HodgeAtoms
open HomologicalComplex
variable {B B' : Type*} [Category* B] [Category* B'] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B']
    (F : B ⥤ B') [F.Additive] (G : DerivedCategory B ⥤ DerivedCategory B')
    (η : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {K L : CochainComplex B ℤ}

theorem coneSpecialization_transferEquation (f : K ⟶ L) {P C : B} (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (w : f ≫ mkHomToSingle g hg = 0) (l : P ⟶ C) :
    let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let e := η.app (mappingCone f) ≪≫ Q.mapIso (mappingCone.mapHomologicalComplexIso f F)
    let S := CochainComplex.singleFunctor B (-1)
    let D := DerivedCategory.singleFunctor B (-1)
    let s := singleFunctorIsoCompQ B (-1)
    let j := singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)
    let z := G.mapIso (s.app C) ≪≫ η.app (S.obj C) ≪≫ Q.mapIso (j.app C)
    ∃ (h : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → (R.obj L).d i (-1) ≫ F.map g = 0)
      (w' : R.map f ≫ mkHomToSingle (F.map g) h = 0),
      Q.map (mappingCone.descShortComplex (ShortComplex.mk (R.map f) (mkHomToSingle (F.map g) h) w')) ≫
        Q.map ((CochainComplex.singleFunctor B' (-1)).map (F.map l)) =
      e.inv ≫ G.map (Q.map (mappingCone.descShortComplex (ShortComplex.mk f (mkHomToSingle g hg) w)) ≫
        (s.app P).inv ≫ D.map l) ≫ z.hom := by
  intro R e S D s j z
  obtain ⟨h,w',eq⟩ := coneSpecialization_transferSingle F f g hg w
  refine ⟨h,w',?_⟩
  let u := mappingCone.descShortComplex (ShortComplex.mk f (mkHomToSingle g hg) w)
  have es : (s.app P).inv ≫ D.map l ≫ (s.app C).hom = Q.map (S.map l) :=
    (Iso.inv_comp_eq _).mpr (s.hom.naturality l)
  have ej : R.map (S.map l) ≫ (j.app C).hom =
      (j.app P).hom ≫ (CochainComplex.singleFunctor B' (-1)).map (F.map l) := j.hom.naturality l
  have en : G.map (Q.map (u ≫ S.map l)) ≫ (η.app (S.obj C)).hom =
      (η.app (mappingCone f)).hom ≫ Q.map (R.map (u ≫ S.map l)) := η.hom.naturality _
  apply (Iso.eq_inv_comp e).mpr
  dsimp only [z,e,Iso.trans_hom,Functor.mapIso_hom]
  rw [Category.assoc, ← Category.assoc (G.map _),← G.map_comp,Category.assoc,Category.assoc,es,
    ← Q.map_comp u,← Category.assoc (G.map _), en,Category.assoc,← Q.map_comp (R.map _),
    R.map_comp, Category.assoc, ej, ← Category.assoc (R.map u)]
  unfold u
  dsimp only [R,j]
  erw [eq,Category.assoc,← Q.map_comp,← Q.map_comp]
end HodgeAtoms
