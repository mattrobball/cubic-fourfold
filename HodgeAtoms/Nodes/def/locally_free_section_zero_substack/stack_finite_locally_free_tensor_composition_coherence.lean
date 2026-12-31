module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_pullback_tensor_composition
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_pullback_tensor_naturality
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The composition cocycle law for the scheme-level transition isomorphisms of the tensor
product of two Cartesian finite locally free modules on a stack. -/
@[blueprint "stack_finite_locally_free_tensor_composition_coherence"]
theorem stackFiniteLocallyFree_tensor_composition_coherence {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z) :
    let pbTensor : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
        (FiniteLocallyFreeSheaf.pullback f).obj (A ⊗ B) ≅
          (FiniteLocallyFreeSheaf.pullback f).obj A ⊗ (FiniteLocallyFreeSheaf.pullback f).obj B :=
      fun {T' T} f A B =>
        letI : A.obj.IsQuasicoherent :=
          letI : A.obj.IsLocallyFree := A.property.1
          inferInstance
        ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (A ⊗ B)) ≪≫
            (Scheme.Modules.pullback f).mapIso
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).symm ≪≫
            asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj B.obj) ≪≫
            MonoidalCategory.tensorIso
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f A).symm)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm) ≪≫
            Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
              ((FiniteLocallyFreeSheaf.pullback f).obj A)
              ((FiniteLocallyFreeSheaf.pullback f).obj B))
    let trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y ⊗ N.pullback y) ≅
          M.pullback y' ⊗ N.pullback y' :=
      fun f => pbTensor f.base (M.pullback _) (N.pullback _) ≪≫
        MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f)
    ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
            (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f := by
  intro pbTensor trans y'' y' y f g
  have hM := stackFiniteLocallyFree_trans_comp M f g
  have hN := stackFiniteLocallyFree_trans_comp N f g
  have hPb := finiteLocallyFree_pullback_tensor_composition (a := f.base) (b := g.base)
    (A := M.pullback y) (B := N.pullback y)
  have hNat := finiteLocallyFree_pullback_tensor_naturality (f := f.base)
    (α := stackFiniteLocallyFree_trans M g) (β := stackFiniteLocallyFree_trans N g)
  have hcomp : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
      (Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback f) A B).symm =
        pbTensor f A B := by
    intro T' T f A B
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp [pbTensor]
    exact finiteLocallyFree_pullback_delta_hom f A B
  have hTT : MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M (f ≫ g))
      (stackFiniteLocallyFree_trans N (f ≫ g)) =
    ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ⊗ᵢ
      (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (N.pullback y)) ≪≫
      MonoidalCategory.tensorIso
        ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g))
        ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans N g)) ≪≫
      MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
        (stackFiniteLocallyFree_trans N f) := by
    rw [hM, hN]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, MonoidalCategory.tensorIso_hom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  have hSymm : ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ⊗ᵢ
      (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (N.pullback y)) =
    (MonoidalCategory.tensorIso
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y))).symm := by
    apply Iso.ext
    simp only [Iso.symm_hom, Iso.app_hom, Iso.app_inv, MonoidalCategory.tensorIso_hom,
      MonoidalCategory.tensorIso_inv]
  calc
    trans (f ≫ g)
      = pbTensor (f.base ≫ g.base) (M.pullback y) (N.pullback y) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M (f ≫ g))
            (stackFiniteLocallyFree_trans N (f ≫ g)) := rfl
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (pbTensor g.base (M.pullback y) (N.pullback y)) ≪≫
          pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)) ≪≫
          MonoidalCategory.tensorIso
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y)) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M (f ≫ g))
            (stackFiniteLocallyFree_trans N (f ≫ g))) := by
          have hPb' : pbTensor (f.base ≫ g.base) (M.pullback y) (N.pullback y) =
              ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
                (FiniteLocallyFreeSheaf.pullback f.base).mapIso (pbTensor g.base (M.pullback y) (N.pullback y)) ≪≫
                pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
                  ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)) ≪≫
                MonoidalCategory.tensorIso
                  ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
                  ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y))) := by
            simp only [hcomp] at hPb
            exact hPb
          rw [hPb']
          simp only [Iso.trans_assoc]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (pbTensor g.base (M.pullback y) (N.pullback y)) ≪≫
          pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)) ≪≫
          MonoidalCategory.tensorIso
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y)) ≪≫
          ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ⊗ᵢ
            (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (N.pullback y)) ≪≫
          MonoidalCategory.tensorIso
            ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g))
            ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans N g)) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
            (stackFiniteLocallyFree_trans N f)) := by
          rw [hTT]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (pbTensor g.base (M.pullback y) (N.pullback y)) ≪≫
          pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)) ≪≫
          MonoidalCategory.tensorIso
            ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g))
            ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans N g)) ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
            (stackFiniteLocallyFree_trans N f)) := by
          have hCancel : (MonoidalCategory.tensorIso
              ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y))) ≪≫
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ⊗ᵢ
              (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (N.pullback y)) =
            Iso.refl _ := by
            rw [hSymm]
            simp
          rw [← Iso.trans_assoc (MonoidalCategory.tensorIso
              ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).app (N.pullback y)))
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ⊗ᵢ
              (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (N.pullback y)) _]
          rw [hCancel]
          simp only [Iso.refl_trans]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (pbTensor g.base (M.pullback y) (N.pullback y)) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso
            (MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M g)
              (stackFiniteLocallyFree_trans N g)) ≪≫
          pbTensor f.base (M.pullback y') (N.pullback y') ≪≫
          MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
            (stackFiniteLocallyFree_trans N f)) := by
          have hNat' : pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)) ≪≫
            MonoidalCategory.tensorIso
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g))
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans N g)) =
            (FiniteLocallyFreeSheaf.pullback f.base).mapIso
              (MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M g)
                (stackFiniteLocallyFree_trans N g)) ≪≫ pbTensor f.base (M.pullback y') (N.pullback y') := hNat
          rw [← Iso.trans_assoc (pbTensor f.base ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullback g.base).obj (N.pullback y)))
            (MonoidalCategory.tensorIso
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g))
              ((FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans N g))) _]
          rw [hNat']
          simp only [Iso.trans_assoc]
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f := by
          simp only [trans, Functor.mapIso_trans, Iso.trans_assoc]

end HodgeAtoms.Stack
