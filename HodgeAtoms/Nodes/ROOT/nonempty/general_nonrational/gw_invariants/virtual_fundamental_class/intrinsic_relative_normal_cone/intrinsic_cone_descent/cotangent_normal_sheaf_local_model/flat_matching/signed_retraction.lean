module
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGEResolutionTower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
public section
open CategoryTheory HomologicalComplex DerivedCategory
namespace HodgeAtoms.Stack
universe w

/-- The normalization of the homology class of a map into a truncated
complex makes it a section of the induced derived projection. -/
theorem exists_signedFactorRetraction {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M : E} {T : CochainComplex E ℤ}
    (b : Q.obj T ⟶ (DerivedCategory.singleFunctor E (-1)).obj M)
    (k : M ⟶ T.homology (-1))
    (g : (CochainComplex.singleFunctor E (-1)).obj M ⟶ T.truncGE (-1))
    (hg : (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).inv ≫
      homologyMap g (-1) = k ≫ homologyMap (T.πTruncGE (-1)) (-1))
    (hk : k ≫ (homologyFunctorFactors E (-1)).inv.app T ≫
      (DerivedCategory.homologyFunctor E (-1)).map b ≫
      (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M = 𝟙 M) :
    ∃ v : Q.obj (T.truncGE (-1)) ⟶ (DerivedCategory.singleFunctor E (-1)).obj M,
      Q.map (T.πTruncGE (-1)) ≫ v = b ∧ Q.map g ≫ v = 𝟙 _ := by
  let τ := DerivedCategory.TStructure.t (C := E)
  let S := (CochainComplex.singleFunctor E (-1)).obj M
  let D := (DerivedCategory.singleFunctor E (-1)).obj M
  let H := DerivedCategory.homologyFunctor E (-1)
  let σ := singleFunctorCompHomologyFunctorIso E (-1)
  let F := homologyFunctorFactors E (-1)
  let π := T.πTruncGE (-1)
  obtain ⟨e, he⟩ := Stacks.KInjectiveTower.exists_iso_truncGE_Q_obj T (-1)
  have : τ.IsGE D (-1) := by dsimp [D, τ]; infer_instance
  let v := e.inv ≫ τ.descTruncGE b (-1)
  have hv : Q.map π ≫ v = b := by
    dsimp only [π, v]
    rw [← he, Category.assoc, e.hom_inv_id_assoc, τ.π_descTruncGE]
  refine ⟨v, hv, ?_⟩
  have hσ : σ.inv.app M ≫ F.hom.app S =
      (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).inv := by
    apply (cancel_mono (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).hom).mp
    have hs : σ.hom.app M = F.hom.app S ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).hom := by
      simp [σ, F, S, DerivedCategory.singleFunctorCompHomologyFunctorIso]
    rw [Category.assoc, ← hs, Iso.inv_hom_id_app, Iso.inv_hom_id]
  have hn {A B : CochainComplex E ℤ} (f : A ⟶ B) :
      H.map (Q.map f) ≫ F.hom.app B = F.hom.app A ≫ homologyMap f (-1) :=
    F.hom.naturality f
  have eq : σ.inv.app M ≫ H.map (Q.map g) =
      k ≫ F.inv.app T ≫ H.map (Q.map π) := by
    apply (cancel_mono (F.hom.app (T.truncGE (-1)))).mp
    rw [Category.assoc, hn, ← Category.assoc, hσ, hg, Category.assoc, Category.assoc,
      hn, Iso.inv_hom_id_app_assoc]
  change (Q.map g ≫ v : D ⟶ D) = 𝟙 D
  apply (homologyToSingleAddEquiv D (-1) (by dsimp [D]; infer_instance) M).injective
  rw [homologyToSingleAddEquiv_apply, homologyToSingleAddEquiv_apply]
  apply (cancel_epi (σ.inv.app M)).mp
  change σ.inv.app M ≫ H.map (Q.map g ≫ v) ≫ σ.hom.app M =
    σ.inv.app M ≫ H.map (𝟙 D) ≫ σ.hom.app M
  rw [H.map_comp, ← Category.assoc, ← Category.assoc, eq]
  simp only [Category.assoc, ← H.map_comp, hv]
  refine hk.trans (Eq.symm ?_)
  change σ.inv.app M ≫ H.map (𝟙 D) ≫ σ.hom.app M = 𝟙 M
  rw [H.map_id D]
  exact (congrArg (fun x => σ.inv.app M ≫ x) (Category.id_comp (σ.hom.app M))).trans
    (Iso.inv_hom_id_app σ M)
end HodgeAtoms.Stack
