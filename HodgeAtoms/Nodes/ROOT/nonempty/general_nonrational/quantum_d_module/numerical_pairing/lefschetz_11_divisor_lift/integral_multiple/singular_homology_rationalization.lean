module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import StacksFrontier.LinearAlgebra.ExteriorPower.DerivedSquare
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

public section

open CategoryTheory

namespace HodgeAtoms

/-- Scalar extension sends a pure tensor of a homology class to the corresponding scalar multiple
of its image under coefficient change. -/
@[blueprint "singular_homology_rationalization"]
theorem singularHomologyRationalization {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (T : TopCat.{0}) (n : ℕ) :
    let res := ModuleCat.restrictScalars.{0} (algebraMap R S)
    let RM : ModuleCat.{0} R := ModuleCat.of R (ULift.{0} R)
    let SM : ModuleCat.{0} S := ModuleCat.of S S
    let HZ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).obj RM).obj T
    let HQ := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} S) n).obj SM).obj T
    let coeff : RM ⟶ res.obj SM :=
      letI : Module R S := Module.compHom S (algebraMap R S)
      ModuleCat.ofHom ((Module.compHom.toLinearMap (algebraMap R S)).comp
        ULift.moduleEquiv.toLinearMap)
    let h : (↑HZ) →ₗ[R] ↑(res.obj HQ) :=
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) n).map coeff).app T) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso res SM n).inv.app T).hom
    let eIso : ModuleCat.of S (TensorProduct R S (↑HZ)) ≅ HQ :=
      (ModuleCat.extendScalarsAlgebraMapIso HZ).symm ≪≫
        (TopCat.toSSet.obj T).homologyExtendScalarsIso (algebraMap R S) n
    let e : TensorProduct R S (↑HZ) ≃ₗ[S] (↑HQ) :=
      eIso.toLinearEquiv
    ∀ (s : S) (z : ↑HZ), e (s ⊗ₜ[R] z) = s • h z := by
  intro res RM SM HZ HQ coeff h eIso e s z
  let f := algebraMap R S
  let F := ModuleCat.extendScalars.{0,0,0} f
  let η : 𝟭 (ModuleCat.{0} R) ⟶ F ⋙ res := (ModuleCat.extendRestrictScalarsAdj f).unit
  let X := TopCat.toSSet.obj T
  let C := X.chainComplex RM
  let D := X.chainComplex SM
  let a : F.obj RM ⟶ SM := F.map ULift.moduleEquiv.toModuleIso.hom ≫
    (letI := f.toAlgebra; (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso.hom)
  have ha : η.app RM ≫ res.map a = coeff := by
    ext x
    simp only [ModuleCat.comp_apply, η, ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
      res, a, F]
    change f x.down * (1 : S) = f x.down
    exact mul_one _
  let b : (F.mapHomologicalComplex (.down ℕ)).obj C ⟶ D :=
    (SSet.chainComplexFunctorObjCompMapIso F RM).hom.app X ≫
      ((SSet.chainComplexFunctor (ModuleCat S)).map a).app X
  let d : C ⟶ (res.mapHomologicalComplex (.down ℕ)).obj D :=
    ((SSet.chainComplexFunctor (ModuleCat R)).map coeff).app X ≫
      (SSet.chainComplexFunctorObjCompMapIso res SM).inv.app X
  -- On each simplex the adjoint of the comparison acts by the coefficient map.
  have hd : (NatTrans.mapHomologicalComplex η (.down ℕ)).app C ≫
      (res.mapHomologicalComplex (.down ℕ)).map b = d := by
    apply HomologicalComplex.Hom.ext
    funext i
    change η.app (C.X i) ≫ res.map (b.f i) = d.f i
    apply SSet.chainComplex_hom_ext (X := X) (R := RM)
    intro x
    have hb : F.map (X.ιChainComplex (R := RM) x) ≫ b.f i =
        a ≫ X.ιChainComplex x := by
      dsimp only [b, HomologicalComplex.comp_f]
      rw [SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc,
        SSet.ιChainComplex_chainComplexFunctor_map_app_f]
    have hi : X.ιChainComplex (R := RM) x ≫ η.app (C.X i) =
        η.app RM ≫ res.map (F.map (X.ιChainComplex x)) := η.naturality _
    rw [← Category.assoc, hi, Category.assoc, ← res.map_comp, hb, res.map_comp,
      ← Category.assoc, ha]
    dsimp only [d, HomologicalComplex.comp_f]
    rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
      SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
  -- Naturality of the homology comparison carries that adjunction identity to homology.
  have hH : η.app (C.homology n) ≫
      res.map (((Stacks.HomologicalComplex.mapHomologyIso C) F n).inv ≫ HomologicalComplex.homologyMap b n) =
      HomologicalComplex.homologyMap d n ≫ ((Stacks.HomologicalComplex.mapHomologyIso D) res n).hom := by
    rw [res.map_comp, ← Iso.comp_inv_eq, Category.assoc, Category.assoc,
      Stacks.HomologicalComplex.map_homologyMap_comp_mapHomologyIso_inv,
      ← Category.assoc (res.map _), ← Stacks.HomologicalComplex.mapHomologyIso_comp_inv,
      Stacks.HomologicalComplex.app_comp_mapHomologyIso_inv_assoc, Stacks.HomologicalComplex.mapHomologyIso_id_inv,
      Category.id_comp, ← HomologicalComplex.homologyMap_comp, hd]
  have hmap : η.app HZ ≫ res.map (X.homologyExtendScalarsIso f n).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) n).map coeff).app T ≫
        (Functor.singularHomologyFunctorObjCompIso res SM n).inv.app T := by
    rw [SSet.homologyExtendScalarsIso_hom, Functor.singularHomologyFunctorObjCompIso_inv_app,
      Functor.singularChainComplexFunctorObjCompMapIso_inv_app,
      Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    dsimp only [b, d] at hH
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      Category.assoc] at hH
    exact hH
  have hone : e ((1 : S) ⊗ₜ[R] z) = h z := by
    change (X.homologyExtendScalarsIso f n).hom
      ((ModuleCat.extendScalarsAlgebraMapIso HZ).inv ((1 : S) ⊗ₜ[R] z)) = _
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    exact ConcreteCategory.congr_hom hmap z
  calc
    _ = e (s • ((1 : S) ⊗ₜ[R] z)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = s • e ((1 : S) ⊗ₜ[R] z) := e.map_smul _ _
    _ = _ := congrArg (fun t : ↑HQ => s • t) hone

end HodgeAtoms
