module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

namespace HodgeAtoms

/-- The comparison of pullback of a tensor power with the tensor power of the
pullback is an isomorphism, since pullback of module sheaves is strong
monoidal. -/
instance isIso_pullbackTensorPowComparison {X Z : Scheme} (f : Z ⟶ X) (L : X.Modules)
    (d : ℕ) : IsIso (pullbackTensorPowComparison f L d) := by
  induction d with
  | zero =>
    rw [pullbackTensorPowComparison_zero]
    infer_instance
  | succ d ih =>
    haveI := ih
    rw [pullbackTensorPowComparison_succ]
    infer_instance

/-- The pullback tensor-power comparison is natural in the module. -/
theorem pullbackTensorPowComparison_natural {X Z : Scheme} (f : Z ⟶ X)
    {L M : X.Modules} (φ : L ⟶ M) (d : ℕ) :
    (pullback f).map (TauCeti.tensorPowMap φ d) ≫
        pullbackTensorPowComparison f M d =
      pullbackTensorPowComparison f L d ≫
        TauCeti.tensorPowMap ((pullback f).map φ) d := by
  induction d with
  | zero =>
    simp only [pullbackTensorPowComparison_zero, TauCeti.tensorPowMap_zero,
      Category.comp_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  | succ d ih =>
    rw [pullbackTensorPowComparison_succ f M d, pullbackTensorPowComparison_succ f L d,
      TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_succ,
      reassoc_of% (Functor.OplaxMonoidal.δ_natural (pullback f) φ
        (TauCeti.tensorPowMap φ d)).symm]
    simp only [Category.assoc, tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, ih]

/-- The pullback tensor-power comparison along a composite is the composite of
the comparisons along the factors, conjugated by the pullback composition
isomorphism. -/
theorem pullbackTensorPowComparison_comp {W Y Z : Scheme} (f : W ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (d : ℕ) :
    (pullbackComp f g).inv.app (TauCeti.tensorPow M d) ≫
        (pullback f).map (pullbackTensorPowComparison g M d) ≫
        pullbackTensorPowComparison f ((pullback g).obj M) d =
      pullbackTensorPowComparison (f ≫ g) M d ≫
        TauCeti.tensorPowMap ((pullbackComp f g).inv.app M) d := by
  induction d with
  | zero =>
    simp only [TauCeti.tensorPowMap_zero, Category.comp_id, TauCeti.tensorPow_zero,
      pullbackTensorPowComparison_zero, Scheme.Modules.pullback_η]
    exact pullbackObjUnitIso_comp f g
  | succ d ih =>
    have hδ : (pullbackComp f g).inv.app (M ⊗ TauCeti.tensorPow M d) ≫
        (pullback f).map (Functor.OplaxMonoidal.δ (pullback g) M
          (TauCeti.tensorPow M d)) ≫
        Functor.OplaxMonoidal.δ (pullback f) ((pullback g).obj M)
          ((pullback g).obj (TauCeti.tensorPow M d)) =
      Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M (TauCeti.tensorPow M d) ≫
        ((pullbackComp f g).inv.app M ⊗ₘ
          (pullbackComp f g).inv.app (TauCeti.tensorPow M d)) := by
      apply (cancel_epi ((pullbackComp f g).hom.app
        (M ⊗ TauCeti.tensorPow M d))).mp
      rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp,
        ← Category.assoc ((pullbackComp f g).hom.app (M ⊗ TauCeti.tensorPow M d))
          (Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M (TauCeti.tensorPow M d)),
        TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ]
      simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app,
        id_tensorHom_id, Category.comp_id]
      simp
    rw [pullbackTensorPowComparison_succ g M d,
      pullbackTensorPowComparison_succ f ((pullback g).obj M) d,
      pullbackTensorPowComparison_succ (f ≫ g) M d, TauCeti.tensorPowMap_succ]
    show (pullbackComp f g).inv.app (M ⊗ TauCeti.tensorPow M d) ≫
        (pullback f).map (Functor.OplaxMonoidal.δ (pullback g) M (TauCeti.tensorPow M d) ≫
          ((pullback g).obj M ◁ pullbackTensorPowComparison g M d)) ≫
        Functor.OplaxMonoidal.δ (pullback f) ((pullback g).obj M)
          (TauCeti.tensorPow ((pullback g).obj M) d) ≫
          ((pullback f).obj ((pullback g).obj M) ◁
            pullbackTensorPowComparison f ((pullback g).obj M) d) =
      (Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M (TauCeti.tensorPow M d) ≫
          ((pullback (f ≫ g)).obj M ◁ pullbackTensorPowComparison (f ≫ g) M d)) ≫
        ((pullbackComp f g).inv.app M ⊗ₘ
          TauCeti.tensorPowMap ((pullbackComp f g).inv.app M) d)
    simp only [Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [reassoc_of% (Functor.OplaxMonoidal.δ_natural_right (pullback f)
      ((pullback g).obj M) (pullbackTensorPowComparison g M d)).symm,
      reassoc_of% hδ]
    simp only [Category.assoc, ← whiskerLeft_comp, tensorHom_comp_whiskerLeft,
      whiskerLeft_comp_tensorHom, ih]

/-- The pullback tensor-power comparison along the identity, followed by the
tensor-power map of the identity pullback isomorphism, is the identity
pullback isomorphism on the tensor power. -/
theorem pullbackTensorPowComparison_id_hom {X : Scheme} (M : X.Modules) (d : ℕ) :
    pullbackTensorPowComparison (𝟙 X) M d ≫
        TauCeti.tensorPowMap ((pullbackId X).hom.app M) d =
      (pullbackId X).hom.app (TauCeti.tensorPow M d) := by
  induction d with
  | zero =>
    simp only [TauCeti.tensorPowMap_zero, Category.comp_id, TauCeti.tensorPow_zero,
      pullbackTensorPowComparison_zero, Scheme.Modules.pullback_η]
    exact pullbackObjUnitIso_id X
  | succ d ih =>
    rw [pullbackTensorPowComparison_succ, TauCeti.tensorPowMap_succ]
    simp only [TauCeti.tensorPow_succ, Category.assoc, whiskerLeft_comp_tensorHom, ih]
    exact pullback_id_δ X M (TauCeti.tensorPow M d)

/-- The identity pullback isomorphism on a tensor power, followed by the
comparison along the identity, is the tensor-power map of the inverse identity
pullback isomorphism. -/
theorem pullbackTensorPowComparison_id_inv {X : Scheme} (M : X.Modules) (d : ℕ) :
    (pullbackId X).inv.app (TauCeti.tensorPow M d) ≫
        pullbackTensorPowComparison (𝟙 X) M d =
      TauCeti.tensorPowMap ((pullbackId X).inv.app M) d := by
  haveI : IsIso (TauCeti.tensorPowMap ((pullbackId X).hom.app M) d) := by
    refine ⟨⟨TauCeti.tensorPowMap ((pullbackId X).inv.app M) d, ?_, ?_⟩⟩
    · rw [← TauCeti.tensorPowMap_comp, Iso.hom_inv_id_app, TauCeti.tensorPowMap_id]
    · rw [← TauCeti.tensorPowMap_comp, Iso.inv_hom_id_app, TauCeti.tensorPowMap_id]
  apply (cancel_mono (TauCeti.tensorPowMap ((pullbackId X).hom.app M) d)).mp
  simp only [Category.assoc, pullbackTensorPowComparison_id_hom,
    ← TauCeti.tensorPowMap_comp, Iso.inv_hom_id_app, TauCeti.tensorPowMap_id]
  rfl

end HodgeAtoms
