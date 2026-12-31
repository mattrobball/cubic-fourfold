module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A torsor module marking transports along an equality of the source bundle and a
heterogeneous equality of the marking maps. -/
theorem dmTorsorModuleMarking_of_eq_heq {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {E' E : DifferentialStackModules Z} {A : DifferentialStackModules X.X}
    {j' : (dmModulePullback c hZ hP).obj E' ⟶ (dmModulePullback p hX hP).obj A}
    {j : (dmModulePullback c hZ hP).obj E ⟶ (dmModulePullback p hX hP).obj A}
    {l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj A ≅
      (dmModulePullback act.smul hX hGX).obj A}
    (hE : E' = E) (hj' : HEq j' j)
    (h : DmTorsorModuleMarking c p act O hX hP hZ hGX j l) :
    DmTorsorModuleMarking c p act O hX hP hZ hGX j' l := by
  subst hE
  rw [eq_of_heq hj']
  exact h

/-- The comparison of derived pullbacks for a two-term complex built from an isomorphism of
differentials, postcomposed with a two-term comparison isomorphism, corresponds through the
comparison with termwise pullback to the given identification of differentials. -/
theorem dmComp_term_eq {P Z X : StackInGroupoids.{0}}
    (c : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    {d : Arrow (DifferentialStackModules Z)}
    {X₀ X₁ : DifferentialStackModules X} {f : X₀ ⟶ X₁}
    (e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
      (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk f))
    {W : CochainComplex (DifferentialStackModules X) ℤ}
    (θ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      f (by decide) ≅ W)
    {j0 : (dmStackDerivedPullback c hZ hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj d)) ≅
        (dmStackDerivedPullback p hX hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f)))}
    (hcomp : j0.hom ≫ dmPullbackCochainComparison p hX hP
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f)) =
        dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
          DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
              (cochainDoubleFunctor _ (-1)).map e.hom ≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
                (Arrow.mk f))) :
    dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
        DerivedCategory.Q.map
          (((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
              (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
                (Arrow.mk f)) ≪≫
            ((dmModulePullback p hX hP).mapHomologicalComplex
              (ComplexShape.up ℤ)).mapIso θ).hom =
      (j0.hom ≫ (dmStackDerivedPullback p hX hP).map (DerivedCategory.Q.map θ.hom)) ≫
        dmPullbackCochainComparison p hX hP W := by
  have hsymmF : ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP)
        (-1)).symm.app d).hom =
      (cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d := rfl
  have hsymmG : ((cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP)
        (-1)).app (Arrow.mk f)).hom =
      (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
        (Arrow.mk f) := rfl
  have hk_hom : ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP)
          (-1)).symm.app d ≪≫ (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
        (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
          (Arrow.mk f)).hom =
      (cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
        (cochainDoubleFunctor _ (-1)).map e.hom ≫
        (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
          (Arrow.mk f) := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, hsymmF, hsymmG]
  have step1 : DerivedCategory.Q.map
        (((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
            (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
              (Arrow.mk f)) ≪≫
          ((dmModulePullback p hX hP).mapHomologicalComplex
            (ComplexShape.up ℤ)).mapIso θ).hom =
      DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
            (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
              (Arrow.mk f)).hom ≫
        DerivedCategory.Q.map
          (((dmModulePullback p hX hP).mapHomologicalComplex
            (ComplexShape.up ℤ)).map θ.hom) := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  calc dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
        DerivedCategory.Q.map
          (((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
              (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
                (Arrow.mk f)) ≪≫
            ((dmModulePullback p hX hP).mapHomologicalComplex
              (ComplexShape.up ℤ)).mapIso θ).hom
      = (dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
          DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
              (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
                (Arrow.mk f)).hom) ≫
        DerivedCategory.Q.map
          (((dmModulePullback p hX hP).mapHomologicalComplex
            (ComplexShape.up ℤ)).map θ.hom) := by
        rw [step1, Category.assoc]
    _ = (j0.hom ≫ dmPullbackCochainComparison p hX hP
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f))) ≫
        DerivedCategory.Q.map
          (((dmModulePullback p hX hP).mapHomologicalComplex
            (ComplexShape.up ℤ)).map θ.hom) := by
        rw [hk_hom]
        exact congrArg (· ≫ _) hcomp.symm
    _ = j0.hom ≫ (dmPullbackCochainComparison p hX hP
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk f)) ≫
        DerivedCategory.Q.map
          (((dmModulePullback p hX hP).mapHomologicalComplex
            (ComplexShape.up ℤ)).map θ.hom)) := by
        rw [Category.assoc]
    _ = j0.hom ≫ ((dmStackDerivedPullback p hX hP).map (DerivedCategory.Q.map θ.hom) ≫
        dmPullbackCochainComparison p hX hP W) := by
        simp only [dmPullbackCochainComparison_naturality]
    _ = (j0.hom ≫ (dmStackDerivedPullback p hX hP).map (DerivedCategory.Q.map θ.hom)) ≫
        dmPullbackCochainComparison p hX hP W := by
        rw [Category.assoc]

end HodgeAtoms
