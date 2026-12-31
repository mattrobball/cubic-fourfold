module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import TauCeti.AlgebraicGeometry.LineBundle.Class
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

theorem qrrCover_tensorChain {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (x : X.toSchPseudofunctor.CoGrothendieck) {k : ℕ}
    (M : Fin (k+1) → SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (D : Fin k → SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (step : ∀ i : Fin k, Nonempty (M i.succ ≅ TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing X.toSchPseudofunctor) (M i.castSucc) (D i)))
    (L : InvertibleSheaf x.base) (N : Fin k → InvertibleSheaf x.base) :
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv
    (∃ E : StackFiniteLocallyFreeModule X, Nonempty (stackFiniteLocallyFree_toEtale E ≅
      R.obj (M 0)) ∧ Nonempty ((E.pullback x).obj ≅ L.obj)) →
    (∀ i, ∃ E : StackFiniteLocallyFreeModule X, Nonempty (stackFiniteLocallyFree_toEtale E ≅
      R.obj (D i)) ∧ Nonempty ((E.pullback x).obj ≅ (N i).obj)) →
    ∃ (E : StackFiniteLocallyFreeModule X) (K : InvertibleSheaf x.base),
      Nonempty (stackFiniteLocallyFree_toEtale E ≅ R.obj (M (Fin.last k))) ∧
      Nonempty ((E.pullback x).obj ≅ K.obj) ∧
      LineBundleClass.mk K = LineBundleClass.mk L * ∏ i, LineBundleClass.mk (N i) := by
  intro R hL hN
  let S := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
  have cancel : R ⋙ S = 𝟭 _ := by
    unfold R S
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have chain (j : Fin (k+1)) :
      ∃ (E : StackFiniteLocallyFreeModule X) (K : InvertibleSheaf x.base),
        Nonempty (stackFiniteLocallyFree_toEtale E ≅ R.obj (M j)) ∧
        Nonempty ((E.pullback x).obj ≅ K.obj) ∧
        LineBundleClass.mk K = LineBundleClass.mk L *
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), LineBundleClass.mk (N i) := by
    induction j using Fin.induction with
    | zero =>
      obtain ⟨E, h, g⟩ := hL
      exact ⟨E,L,h,g,by simp⟩
    | succ i ih =>
      obtain ⟨E,K,⟨e⟩,⟨a⟩,w⟩ := ih
      obtain ⟨F,⟨f⟩,⟨b⟩⟩ := hN i
      refine ⟨stackFiniteLocallyFree_tensor E F, InvertibleSheaf.tensorProduct K (N i), ?_, ?_, ?_⟩
      · have u := S.mapIso e
        have v := S.mapIso f
        rw [← Functor.comp_obj, cancel, Functor.id_obj] at u v
        refine ⟨(stackFiniteLocallyFree_toEtale_tensor hX E F).some ≪≫ R.mapIso
          (?_ ≪≫ (step i).some.symm)⟩
        exact TauCeti.SheafOfModules.tensorProductCongrLeft (structureSheafCommRing X.toSchPseudofunctor) u ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight (structureSheafCommRing X.toSchPseudofunctor) v
      · exact ⟨(Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree x.base).ι
          (E.pullback x) (F.pullback x)).symm ≪≫ MonoidalCategory.tensorIso a b ≪≫
          (InvertibleSheaf.tensorProductObjIso K (N i)).symm⟩
      · have hf : Finset.univ.filter (fun j : Fin k => j.val < i.succ.val) =
            insert i (Finset.univ.filter (fun j : Fin k => j.val < i.castSucc.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
            Fin.val_castSucc, Fin.ext_iff]
          omega
        rw [LineBundleClass.mk_tensorProduct, w, hf, Finset.prod_insert (by simp), mul_assoc,
          mul_comm _ (LineBundleClass.mk (N i))]
  have h := chain (Fin.last k)
  rw [Finset.filter_true_of_mem fun i _ => i.isLt] at h
  exact h

end HodgeAtoms
