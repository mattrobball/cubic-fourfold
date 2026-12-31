module

public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection

public section
open CategoryTheory DerivedCategory Stacks.TopSingleProjection HomologicalComplex

namespace HodgeAtoms.Stack

universe w

/-- A degree-zero augmentation inducing an isomorphism on cohomology
represents every map killing boundaries when the outgoing differential vanishes. -/
theorem homologyToSingleFactor {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {X : CochainComplex E ℤ} (hX : X.d 0 1 = 0)
    {M N : E} (a : X ⟶ (CochainComplex.singleFunctor E 0).obj M)
    (ha : IsIso ((DerivedCategory.homologyFunctor E 0).map (Q.map a)))
    (f : X.X 0 ⟶ N) (hf : ∀ i, (ComplexShape.up ℤ).Rel i 0 → X.d i 0 ≫ f = 0) :
    ∃ t : M ⟶ N, f = a.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ t := by
  let H := DerivedCategory.homologyFunctor E 0
  let j := singleFunctorCompHomologyFunctorIso E 0
  let π := X.homologyπ 0 ≫ (homologyFunctorFactors E 0).inv.app X
  have h (G : E) (b : X ⟶ (CochainComplex.singleFunctor E 0).obj G) :
      π ≫ H.map (Q.map b) ≫ j.hom.app G =
        X.iCycles 0 ≫ b.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom := by
    have hb := homologyMap_QToSingle b
    dsimp only [π, H, j]
    unfold QToSingle at hb
    erw [hb, Category.assoc, Iso.inv_hom_id_app_assoc, homologyπ_naturality_assoc,
      homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
    rfl
  let b := mkHomToSingle f hf
  let u := asIso (H.map (Q.map a)) ≪≫ j.app M
  refine ⟨u.inv ≫ H.map (Q.map b) ≫ j.hom.app N, ?_⟩
  have := X.isIso_iCycles 0 1 (by simp) hX
  apply (cancel_epi (X.iCycles 0)).mp
  have ht := congrArg (fun z => z ≫ u.inv ≫ H.map (Q.map b) ≫ j.hom.app N) (h M a).symm
  change (_ ≫ _) ≫ _ = (π ≫ u.hom) ≫ _ at ht
  rw [Category.assoc π, Iso.hom_inv_id_assoc, h N b] at ht
  dsimp only [b] at ht
  rw [mkHomToSingle_f, Category.assoc f, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc] at ht
  exact ht.symm

end HodgeAtoms.Stack
