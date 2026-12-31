module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.cycle_value
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.top_projection

public section

open CategoryTheory

namespace HodgeAtoms

/-- A compatible presentation by a complex ending in degree n gives an
equivariant projection from the last term to degree-n cohomology. -/
theorem presentation_topProjection_equivariant
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F G : C ⥤ D) [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    (P A : DerivedCategory C ⥤ DerivedCategory D)
    (n : ℤ) (R : CochainComplex C ℤ) (u : R.X n ⟶ R.cycles n)
    (hu : u ≫ R.iCycles n = 𝟙 _)
    {K : DerivedCategory C} (b : DerivedCategory.Q.obj R ≅ K)
    (α : P.obj K ⟶ A.obj K)
    (f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R)
    (cP : P.obj (DerivedCategory.Q.obj R) ⟶ DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R))
    (cA : A.obj (DerivedCategory.Q.obj R) ⟶ DerivedCategory.Q.obj
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R))
    (hc : P.map b.hom ≫ α ≫ A.map b.inv ≫ cA = cP ≫ DerivedCategory.Q.map f) :
    let H := DerivedCategory.homologyFunctor C n
    let J := DerivedCategory.homologyFunctor D n
    let B := (DerivedCategory.homologyFunctorFactors C n).app R
    let U := DerivedCategory.homologyFunctorFactors D n
    ∀ (ep : H ⋙ F ≅ P ⋙ J) (ea : H ⋙ G ≅ A ⋙ J)
      (l : F.obj (H.obj K) ⟶ G.obj (H.obj K)),
      l ≫ ea.hom.app K = ep.hom.app K ≫ J.map α →
      ep.hom.app (DerivedCategory.Q.obj R) ≫ J.map cP ≫
        U.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) =
        F.map B.hom ≫ ((R.sc n).mapHomologyIso F).inv →
      ea.hom.app (DerivedCategory.Q.obj R) ≫ J.map cA ≫
        U.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) =
        G.map B.hom ≫ ((R.sc n).mapHomologyIso G).inv →
      let q := u ≫ R.homologyπ n ≫ B.inv ≫ H.map b.hom
      F.map q ≫ l = f.f n ≫ G.map q := by
  intro H J B U ep ea l hl hp ha
  let e : H.obj K ≅ R.homology n := H.mapIso b.symm ≪≫ B
  have hP : F.map e.hom ≫ ((R.sc n).mapHomologyIso F).inv =
      ep.hom.app K ≫ J.map (P.map b.inv) ≫ J.map cP ≫
        U.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) := by
    have h : F.map (H.map b.inv) ≫ ep.hom.app (DerivedCategory.Q.obj R) =
        ep.hom.app K ≫ J.map (P.map b.inv) := ep.hom.naturality b.inv
    change F.map (H.map b.inv ≫ B.hom) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, ← hp, ← Category.assoc, h, Category.assoc]
  have hA : G.map e.hom ≫ ((R.sc n).mapHomologyIso G).inv =
      ea.hom.app K ≫ J.map (A.map b.inv) ≫ J.map cA ≫
        U.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) := by
    have h : G.map (H.map b.inv) ≫ ea.hom.app (DerivedCategory.Q.obj R) =
        ea.hom.app K ≫ J.map (A.map b.inv) := ea.hom.naturality b.inv
    change G.map (H.map b.inv ≫ B.hom) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, ← ha, ← Category.assoc, h, Category.assoc]
  have hα : α ≫ A.map b.inv ≫ cA = P.map b.inv ≫ cP ≫ DerivedCategory.Q.map f := by
    rw [← hc, ← Category.assoc (P.map b.inv), ← Functor.map_comp, b.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hn : J.map (DerivedCategory.Q.map f) ≫
      U.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) =
      U.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R) ≫ HomologicalComplex.homologyMap f n :=
    DerivedCategory.homologyFunctorFactors_hom_naturality f n
  have hs : l ≫ G.map e.hom ≫ ((R.sc n).mapHomologyIso G).inv =
      F.map e.hom ≫ ((R.sc n).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap f n := by
    rw [hA, ← Category.assoc, hl, Category.assoc, ← Category.assoc (J.map α),
      ← Functor.map_comp, ← Category.assoc (J.map (α ≫ A.map b.inv)),
      ← Functor.map_comp, Category.assoc α, hα, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, hn, ← Category.assoc (F.map e.hom), hP]
    simp only [Category.assoc]
  exact topProjection_equivariant (R.sc n) F G u hu
    ((HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℤ) n).map f) e l hs

/-- The map from a single term used in the derived comparison induces the
projection used for a termwise linearization. -/
theorem presentation_topProjection_eq
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (n : ℤ) (R : CochainComplex C ℤ) (hd : R.d n (n + 1) = 0)
    {K : DerivedCategory C} (b : DerivedCategory.Q.obj R ≅ K)
    (j : (CochainComplex.singleFunctor C n).obj (R.X n) ⟶ R)
    (hj : j.f n = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (R.X n)).hom) :
    let H := DerivedCategory.homologyFunctor C n
    let B := (DerivedCategory.homologyFunctorFactors C n).app R
    ∃ u : R.X n ⟶ R.cycles n, u ≫ R.iCycles n = 𝟙 _ ∧
      (DerivedCategory.singleFunctorCompHomologyFunctorIso C n).inv.app (R.X n) ≫
        H.map (DerivedCategory.Q.map j) ≫ H.map b.hom =
      u ≫ R.homologyπ n ≫ B.inv ≫ H.map b.hom := by
  intro H B
  have hz : ∀ k, (ComplexShape.up ℤ).Rel n k → 𝟙 (R.X n) ≫ R.d n k = 0 := by
    intro k hk
    change n + 1 = k at hk
    rw [← hk, hd, Limits.comp_zero]
  have hj' : j = HomologicalComplex.mkHomFromSingle (𝟙 (R.X n)) hz := by
    apply HomologicalComplex.from_single_hom_ext
    exact hj.trans ((HomologicalComplex.mkHomFromSingle_f (𝟙 _) hz).trans
      (Category.comp_id _)).symm
  let u := R.liftCycles (𝟙 (R.X n)) (n + 1) (by simp) (hz _ (by simp))
  refine ⟨u, HomologicalComplex.liftCycles_i _ _ _ _ _, ?_⟩
  have hc : (DerivedCategory.singleFunctorCompHomologyFunctorIso C n).inv.app (R.X n) ≫
      H.map (DerivedCategory.Q.map j) ≫ B.hom = u ≫ R.homologyπ n := by
    rw [hj']
    exact singleHomology_map_mkHomFromSingle n (𝟙 (R.X n)) hz
  rw [← Category.assoc u, ← hc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms
