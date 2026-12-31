module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.mate_on_complexes

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

/-- A square of additive left adjoints and a derived square lying over it on complexes: if the
mate of the square is invertible, then so is the mate of the derived square at the class of a
complex `I` which, with its image, computes the derived right adjoints, provided the comparisons
for the two other functors are invertible there. -/
theorem HodgeAtoms.isIso_mateEquiv_app_of_additive
    {A B A' B' DA DB DA' DB' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    [Category* DA] [Category* DB] [Category* DA'] [Category* DB']
    [Preadditive A] [Preadditive B] [Preadditive A'] [Preadditive B']
    {ι : Type*} (c : ComplexShape ι)
    {QA : HomologicalComplex A c ⥤ DA} {QB : HomologicalComplex B c ⥤ DB}
    {QA' : HomologicalComplex A' c ⥤ DA'} {QB' : HomologicalComplex B' c ⥤ DB'}
    {P : B ⥤ A} {F : A ⥤ B} [P.Additive] [F.Additive] {L : DB ⥤ DA} {R : DA ⥤ DB}
    (a : P ⊣ F) (adj : L ⊣ R)
    (lam : QB ⋙ L ⟶ P.mapHomologicalComplex c ⋙ QA)
    (rho : F.mapHomologicalComplex c ⋙ QB ⟶ QA ⋙ R)
    (h : ∀ I, L.map (rho.app I) ≫ adj.counit.app (QA.obj I) =
      lam.app ((F.mapHomologicalComplex c).obj I) ≫
        QA.map ((a.mapHomologicalComplex c).counit.app I))
    {P' : B' ⥤ A'} {F' : A' ⥤ B'} [P'.Additive] [F'.Additive] {L' : DB' ⥤ DA'} {R' : DA' ⥤ DB'}
    (a' : P' ⊣ F') (adj' : L' ⊣ R')
    (lam' : QB' ⋙ L' ⟶ P'.mapHomologicalComplex c ⋙ QA')
    (rho' : F'.mapHomologicalComplex c ⋙ QB' ⟶ QA' ⋙ R')
    (h' : ∀ I, L'.map (rho'.app I) ≫ adj'.counit.app (QA'.obj I) =
      lam'.app ((F'.mapHomologicalComplex c).obj I) ≫
        QA'.map ((a'.mapHomologicalComplex c).counit.app I))
    {E : A ⥤ A'} {E' : B ⥤ B'} [E.Additive] [E'.Additive] {DE : DA ⥤ DA'} {DE' : DB ⥤ DB'}
    (e : QA ⋙ DE ⟶ E.mapHomologicalComplex c ⋙ QA')
    (e' : QB ⋙ DE' ⟶ E'.mapHomologicalComplex c ⋙ QB')
    (s : E' ⋙ P' ⟶ P ⋙ E) (σ : DE' ⋙ L' ⟶ L ⋙ DE)
    (hσ : ∀ Y, σ.app (QB.obj Y) ≫ DE.map (lam.app Y) ≫
        e.app ((P.mapHomologicalComplex c).obj Y) =
      L'.map (e'.app Y) ≫ lam'.app ((E'.mapHomologicalComplex c).obj Y) ≫
        QA'.map ((NatTrans.mapHomologicalComplex s c).app Y))
    (hs : IsIso (mateEquiv a a' s).natTrans) (I : HomologicalComplex A c)
    (hrho : IsIso (rho.app I)) (hrho' : IsIso (rho'.app ((E.mapHomologicalComplex c).obj I)))
    (he : IsIso (e.app I)) (he' : IsIso (e'.app ((F.mapHomologicalComplex c).obj I))) :
    IsIso ((mateEquiv adj adj' σ).app (QA.obj I)) :=
  HodgeAtoms.isIso_mateEquiv_app_of_complexes (a.mapHomologicalComplex c) adj lam rho h
    (a'.mapHomologicalComplex c) adj' lam' rho' h' e e'
    (show E'.mapHomologicalComplex c ⋙ P'.mapHomologicalComplex c ⟶
        P.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c from
      NatTrans.mapHomologicalComplex s c) σ hσ I hrho hrho' he he'
    (HodgeAtoms.isIso_mateEquiv_app_mapHomologicalComplex a a' s hs c I)

namespace CategoryTheory.Sheaf

variable {C D B E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} B]
  [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {L : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {T : Sheaf H CommRingCat.{w}} {U : Sheaf L CommRingCat.{w}}

/-- The base change map of modules of a square of ringed topoi commuting up to invertible
2-morphisms: the mate of the comparison of module pullbacks around the square. -/
noncomputable def modulePullbackSquareMate
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    moduleDirectImage f ⋙ modulePullback R T a ⟶ modulePullback S U p ⋙ moduleDirectImage q :=
  (mateEquiv (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction T U q)
    (modulePullbackSquareIso f p a q c₁ c₂ d).hom).natTrans

/-- The base change map of modules of a square of ringed topoi, unfolded. -/
theorem modulePullbackSquareMate_eq
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq) :
    modulePullbackSquareMate f p a q c₁ c₂ d =
      (mateEquiv (modulePullbackDirectImageAdjunction R S f)
        (modulePullbackDirectImageAdjunction T U q)
        (modulePullbackSquareIso f p a q c₁ c₂ d).hom).natTrans := by
  delta modulePullbackSquareMate
  rfl

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]

/-- If the base change map of modules of a square of ringed topoi is an isomorphism, then so is
the derived base change map at a K-injective complex `I` whose pullback along `p` is K-injective,
provided that `p` and `a` pull complexes back without derived corrections. -/
theorem isIso_derivedSquareMate
    (f : RingedToposMorphism R S) (p : RingedToposMorphism S U)
    (a : RingedToposMorphism R T) (q : RingedToposMorphism T U)
    {aq fp : RingedToposMorphism R U}
    (c₁ : RingedToposMorphism.Iso aq (RingedToposMorphism.comp a q))
    (c₂ : RingedToposMorphism.Iso fp (RingedToposMorphism.comp f p))
    (d : RingedToposMorphism.Iso fp aq)
    (hm : IsIso (modulePullbackSquareMate f p a q c₁ c₂ d))
    [(modulePullback S U p).Additive]
    (I : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (hI : I.IsKInjective)
    (hpI : CochainComplex.IsKInjective
      (((modulePullback S U p).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (hp : IsIso ((ringedToposPullbackCochainComparison S U p).app I))
    (ha : ∀ Y, IsIso ((ringedToposPullbackCochainComparison R T a).app Y)) :
    IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction R S f).derivedAdj
      (derivedPullbackDirectImageAdjunction T U q).derivedAdj
      (totalPullbackSquareIso f p a q c₁ c₂ d).hom).app (DerivedCategory.Q.obj I)) := by
  letI : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI : (modulePullback R T a).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R T a).choose
  letI : (modulePullback T U q).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso T U q).choose
  haveI : (moduleDirectImage f).Additive :=
    (modulePullbackDirectImageAdjunction R S f).right_adjoint_additive
  haveI : (moduleDirectImage q).Additive :=
    (modulePullbackDirectImageAdjunction T U q).right_adjoint_additive
  obtain ⟨rho, hrho, hrhoK⟩ := exists_directImageCochainUnit f
  obtain ⟨rho', hrho', hrhoK'⟩ := exists_directImageCochainUnit q
  rw [modulePullbackSquareMate_eq] at hm
  exact HodgeAtoms.isIso_mateEquiv_app_of_additive (ComplexShape.up ℤ)
    (modulePullbackDirectImageAdjunction R S f)
    (derivedPullbackDirectImageAdjunction R S f).derivedAdj
    (ringedToposPullbackCochainComparison R S f) rho hrho
    (modulePullbackDirectImageAdjunction T U q)
    (derivedPullbackDirectImageAdjunction T U q).derivedAdj
    (ringedToposPullbackCochainComparison T U q) rho' hrho'
    (ringedToposPullbackCochainComparison S U p)
    (ringedToposPullbackCochainComparison R T a)
    (modulePullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso f p a q c₁ c₂ d).hom
    (totalPullbackSquareIso_cochain f p a q c₁ c₂ d) hm I
    (hrhoK I hI) (hrhoK' _ hpI) hp (ha _)

end CategoryTheory.Sheaf
