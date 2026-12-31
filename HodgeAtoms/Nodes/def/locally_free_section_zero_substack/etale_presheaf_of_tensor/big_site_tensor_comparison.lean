module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_restrictOfTrans
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section TensorPullbackComparison

variable {S' S : AlgebraicGeometry.Scheme.{u}} (φ : S' ⟶ S)
  (A B : FiniteLocallyFreeSheaf S) (A' B' : FiniteLocallyFreeSheaf S')
  (α : (FiniteLocallyFreeSheaf.pullback φ).obj A ≅ A')
  (β : (FiniteLocallyFreeSheaf.pullback φ).obj B ≅ B')

noncomputable def pullbackTensorAux :
    (FiniteLocallyFreeSheaf.pullback φ).obj (A ⊗ B) ≅
      (FiniteLocallyFreeSheaf.pullback φ).obj A ⊗ (FiniteLocallyFreeSheaf.pullback φ).obj B :=
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree S')
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)) ≪≫
      (Scheme.Modules.pullback φ).mapIso
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) A.obj B.obj) ≪≫
      MonoidalCategory.tensorIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm) ≪≫
      Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S').ι
        ((FiniteLocallyFreeSheaf.pullback φ).obj A)
        ((FiniteLocallyFreeSheaf.pullback φ).obj B))

theorem tensorPullbackSectionsMu (a : A.obj.val.obj (op ⊤)) (b : B.obj.val.obj (op ⊤)) :
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)).symm ≫
        (pullbackTensorAux φ A B ≪≫ MonoidalCategory.tensorIso α β).hom.hom).app ⊤)
      (Scheme.Hom.pullbackSections φ (A ⊗ B).obj ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
          (a ⊗ₜ b))) =
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S'.Opens)) A'.obj B'.obj).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm ≫ α.hom.hom).app ⊤
          (Scheme.Hom.pullbackSections φ A.obj ⊤ a)) ⊗ₜ
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm ≫ β.hom.hom).app ⊤
          (Scheme.Hom.pullbackSections φ B.obj ⊤ b))) := by
  have hμt : ∀ {T : AlgebraicGeometry.Scheme.{u}} {P Q P' Q' : T.Modules} (f : P ⟶ P') (g : Q ⟶ Q')
      (p : P.val.obj (op ⊤)) (q : Q.val.obj (op ⊤)),
      (f ⊗ₘ g).app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : T.Opens)) P Q).hom
        (p ⊗ₜ q)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : T.Opens)) P' Q').hom
        ((f.app ⊤ p) ⊗ₜ (g.app ⊤ q)) := by
    intro T P Q P' Q' f g p q
    have h := Functor.LaxMonoidal.μ_natural (F := Scheme.Modules.sectionsFunctor (⊤ : T.Opens)) f g
    have h2 := congrArg (fun η => η.hom (p ⊗ₜ q)) h
    simp only [ConcreteCategory.comp_apply] at h2
    exact h2.symm
  have hδ : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) A.obj B.obj).app ⊤
        (Scheme.Hom.pullbackSections φ (A.obj ⊗ B.obj) ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
            (a ⊗ₜ b))) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S'.Opens))
        ((Scheme.Modules.pullback φ).obj A.obj) ((Scheme.Modules.pullback φ).obj B.obj)).hom
        ((Scheme.Hom.pullbackSections φ A.obj ⊤ a) ⊗ₜ
          (Scheme.Hom.pullbackSections φ B.obj ⊤ b)) :=
    Scheme.Hom.δ_app_pullbackSections_μ φ A.obj ⊤ B.obj a b
  have hc : ∀ t : ((Scheme.Modules.pullback φ).obj (A ⊗ B).obj).val.obj (op ⊤),
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B))).app ⊤
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)).symm).app ⊤ t) = t := by
    intro t
    have hcomp : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)).symm ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)) = 𝟙 _ := by
      simp
    have h2 := congrArg (fun η => η.app ⊤ t) hcomp
    simp only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h2
    exact h2
  have hnat' : ((Scheme.Modules.pullback φ).map
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv).app ⊤
        (Scheme.Hom.pullbackSections φ (A ⊗ B).obj ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
            (a ⊗ₜ b))) =
      Scheme.Hom.pullbackSections φ (A.obj ⊗ B.obj) ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
          (a ⊗ₜ b)) := by
    have h := Scheme.Hom.pullbackSections_naturality φ (A.obj ⊗ B.obj) ⊤
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
        (a ⊗ₜ b))
    have hidw : ((Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv).app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
          (a ⊗ₜ b)) =
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
          (a ⊗ₜ b)) := by
      have h2 : (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv = 𝟙 _ := rfl
      rw [h2]
      rfl
    rw [hidw] at h
    exact h
  have hμiso : (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S').ι
        ((FiniteLocallyFreeSheaf.pullback φ).obj A)
        ((FiniteLocallyFreeSheaf.pullback φ).obj B)).hom.app ⊤
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S'.Opens))
        ((FiniteLocallyFreeSheaf.pullback φ).obj A).obj
        ((FiniteLocallyFreeSheaf.pullback φ).obj B).obj).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm).app ⊤
            (Scheme.Hom.pullbackSections φ A.obj ⊤ a)) ⊗ₜ
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm).app ⊤
            (Scheme.Hom.pullbackSections φ B.obj ⊤ b)))) =
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S'.Opens))
      ((FiniteLocallyFreeSheaf.pullback φ).obj A).obj
      ((FiniteLocallyFreeSheaf.pullback φ).obj B).obj).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm).app ⊤
          (Scheme.Hom.pullbackSections φ A.obj ⊤ a)) ⊗ₜ
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm).app ⊤
          (Scheme.Hom.pullbackSections φ B.obj ⊤ b))) := by
    have hid : (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S').ι
        ((FiniteLocallyFreeSheaf.pullback φ).obj A)
        ((FiniteLocallyFreeSheaf.pullback φ).obj B)).hom = 𝟙 _ := rfl
    rw [hid]
    rfl
  have hpb : (pullbackTensorAux φ A B).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)) ≫
        (Scheme.Modules.pullback φ).map
          (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) A.obj B.obj ≫
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm) ⊗ₘ
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm)) ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S').ι
          ((FiniteLocallyFreeSheaf.pullback φ).obj A)
          ((FiniteLocallyFreeSheaf.pullback φ).obj B)).hom := rfl
  have htens : (MonoidalCategory.tensorIso α β).hom.hom = α.hom.hom ⊗ₘ β.hom.hom := rfl
  change (α.hom.hom ⊗ₘ β.hom.hom).app ⊤
      ((Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S').ι
          ((FiniteLocallyFreeSheaf.pullback φ).obj A)
          ((FiniteLocallyFreeSheaf.pullback φ).obj B)).hom.app ⊤
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm) ⊗ₘ
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm)).app ⊤
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) A.obj B.obj).app ⊤
            (((Scheme.Modules.pullback φ).map
                (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree S).ι A B).inv).app ⊤
              ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B))).app ⊤
                ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ (A ⊗ B)).symm).app ⊤
                  (Scheme.Hom.pullbackSections φ (A ⊗ B).obj ⊤
                    ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens))
                      A.obj B.obj).hom (a ⊗ₜ b))))))))) =
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S'.Opens)) A'.obj B'.obj).hom
      (((α.hom.hom).app ⊤ ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm).app ⊤
          (Scheme.Hom.pullbackSections φ A.obj ⊤ a)) ⊗ₜ
        ((β.hom.hom).app ⊤ ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm).app ⊤
          (Scheme.Hom.pullbackSections φ B.obj ⊤ b)))))
  have hc' := hc (Scheme.Hom.pullbackSections φ (A ⊗ B).obj ⊤
    ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : S.Opens)) A.obj B.obj).hom
      (a ⊗ₜ b)))
  have hμt1 := hμt (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm)
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm)
    (Scheme.Hom.pullbackSections φ A.obj ⊤ a) (Scheme.Hom.pullbackSections φ B.obj ⊤ b)
  have hμt2 := hμt α.hom.hom β.hom.hom
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ A).symm).app ⊤
      (Scheme.Hom.pullbackSections φ A.obj ⊤ a))
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj φ B).symm).app ⊤
      (Scheme.Hom.pullbackSections φ B.obj ⊤ b))
  rw [hc', hnat', hδ, hμt1, hμiso, hμt2]

end TensorPullbackComparison

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise tensor comparison on the big fppf site, where evaluation at affine
test schemes commutes with the tensor product of Cartesian finite locally free modules. -/
@[blueprint "big_site_cartesian_tensor_comparison"]
theorem stackFiniteLocallyFree_bigSiteTensorComparison {Y : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Y) :
    ∃ c : M.carrier.val ⊗ N.carrier.val ⟶ (stackFiniteLocallyFree_tensor M N).carrier.val,
      ∀ x : Y.toSchPseudofunctor.CoGrothendieck, IsAffine x.base → IsIso (c.app (op x)) := by
  have hαβ : ∀ (P : StackFiniteLocallyFreeModule Y) (x : Y.toSchPseudofunctor.CoGrothendieck)
      (s : (P.pullback x).obj.val.obj (op ⊤)),
      ((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).val.app (op ⊤)
        ((P.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))
          ((P.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
            (((Scheme.Modules.pullbackId x.base).inv.app (P.pullback x).obj).val.app (op ⊤) s))) = s := by
    intro P x s
    have h1 : ((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId x.base).inv.app (P.pullback x).obj).val.app (op ⊤) s) = s :=
      congrArg (fun η => (η.app (P.pullback x).obj).val.app (op ⊤) s)
        (Scheme.Modules.pullbackId x.base).inv_hom_id
    have h2 : ∀ t, (P.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))
        ((P.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) t) = t := fun t =>
      congrArg (fun η => (η.app (op (Over.mk (𝟙 x)))) t) (P.pullbackIso x).inv_hom_id
    rw [h2, h1]
  have hβα : ∀ (P : StackFiniteLocallyFreeModule Y) (x : Y.toSchPseudofunctor.CoGrothendieck)
      (t : P.carrier.val.obj (op x)),
      (P.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        (((Scheme.Modules.pullbackId x.base).inv.app (P.pullback x).obj).val.app (op ⊤)
          (((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).val.app (op ⊤)
            ((P.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t))) = t := by
    intro P x t
    have h1 : ∀ w, ((Scheme.Modules.pullbackId x.base).inv.app (P.pullback x).obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).val.app (op ⊤) w) = w := by
      intro w
      exact congrArg (fun η => (η.app (P.pullback x).obj).val.app (op ⊤) w)
        (Scheme.Modules.pullbackId x.base).hom_inv_id
    have h2 : ∀ t, (P.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
        ((P.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) t) = t := fun t =>
      congrArg (fun η => (η.app (op (Over.mk (𝟙 x)))) t) (P.pullbackIso x).hom_inv_id
    rw [h1, h2]
  have hαnat : ∀ (P : StackFiniteLocallyFreeModule Y) {y' y : Y.toSchPseudofunctor.CoGrothendieck}
      (f : y' ⟶ y) (t : P.carrier.val.obj (op y)),
      ((Scheme.Modules.pullbackId y'.base).hom.app (P.pullback y').obj).val.app (op ⊤)
        ((P.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
          (P.carrier.val.map (op f) t)) =
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans P f).hom.hom).app ⊤
        (f.base.pullbackSections (P.pullback y).obj ⊤
          (((Scheme.Modules.pullbackId y.base).hom.app (P.pullback y).obj).val.app (op ⊤)
            ((P.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t)))) := by
    intro P y' y f t
    have key := stackFiniteLocallyFree_carrierProjection_naturality P (op f)
      (((Scheme.Modules.pullbackId y.base).hom.app (P.pullback y).obj).val.app (op ⊤)
        ((P.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))
    rw [hβα P y t] at key
    have key2 := congrArg (fun u => ((Scheme.Modules.pullbackId y'.base).hom.app (P.pullback y').obj).val.app (op ⊤)
        ((P.pullbackIso y').hom.app (op (Over.mk (𝟙 y'))) u)) key
    simp only [hαβ] at key2
    exact key2.symm
  have hTmap : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (w : ((M.pullback y ⊗ N.pullback y).obj).val.obj (op ⊤)),
      (stackFiniteLocallyFree_tensor M N).carrier.val.map (op f) w =
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y ⊗ N.pullback y)).symm ≫
          (pullbackTensorAux f.base (M.pullback y) (N.pullback y) ≪≫
            MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
              (stackFiniteLocallyFree_trans N f)).hom.hom).app ⊤
        (f.base.pullbackSections (M.pullback y ⊗ N.pullback y).obj ⊤ w)) := by
    intro y' y f w
    rfl
  refine ⟨?_, ?_⟩
  · refine { app := (fun ⟨x⟩ => (MonoidalCategory.tensorHom
          (((M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
            ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).val.app (op ⊤)) :
            (show PresheafOfModulesOfCommRing
              ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
              from M.carrier.val).obj (op x) ⟶
            (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (M.pullback x).obj)
          (((N.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
            ((Scheme.Modules.pullbackId x.base).hom.app (N.pullback x).obj).val.app (op ⊤)) :
            (show PresheafOfModulesOfCommRing
              ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
              from N.carrier.val).obj (op x) ⟶
            (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (N.pullback x).obj) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens))
          (M.pullback x).obj (N.pullback x).obj :
        (M.carrier.val ⊗ N.carrier.val).obj (op x) ⟶
          (stackFiniteLocallyFree_tensor M N).carrier.val.obj (op x))),
              naturality := ?_ }
    intro X Y' f
    obtain ⟨y⟩ := X
    obtain ⟨y'⟩ := Y'
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    show (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : y'.base.Opens)) (M.pullback y').obj (N.pullback y').obj).hom (((Scheme.Modules.pullbackId y'.base).hom.app (M.pullback y').obj).val.app (op ⊤) ((M.pullbackIso y').hom.app (op (Over.mk (𝟙 y'))) ((M.carrier.val.map (op f.unop)) a)) ⊗ₜ ((Scheme.Modules.pullbackId y'.base).hom.app (N.pullback y').obj).val.app (op ⊤) ((N.pullbackIso y').hom.app (op (Over.mk (𝟙 y'))) ((N.carrier.val.map (op f.unop)) b))) =
      (stackFiniteLocallyFree_tensor M N).carrier.val.map (op f.unop)
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : y.base.Opens)) (M.pullback y).obj (N.pullback y).obj).hom (((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤) ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a) ⊗ₜ ((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤) ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) b)))
    rw [hαnat M f.unop a, hαnat N f.unop b,
      hTmap f.unop ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : y.base.Opens)) (M.pullback y).obj (N.pullback y).obj).hom (((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤) ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a) ⊗ₜ ((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤) ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) b))),
      tensorPullbackSectionsMu f.unop.base (M.pullback y) (N.pullback y) (M.pullback y') (N.pullback y')
        (stackFiniteLocallyFree_trans M f.unop) (stackFiniteLocallyFree_trans N f.unop)
        (((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).val.app (op ⊤) ((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a)) (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤) ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) b))]
  · intro x hx
    haveI : IsAffine x.base := hx
    have hαiso : ∀ P : StackFiniteLocallyFreeModule Y,
        IsIso (((P.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).val.app (op ⊤)) :
          P.carrier.val.obj (op x) ⟶ (P.pullback x).obj.val.obj (op ⊤)) := by
      intro P
      refine ⟨((Scheme.Modules.pullbackId x.base).inv.app (P.pullback x).obj).val.app (op ⊤) ≫
          (P.pullbackIso x).inv.app (op (Over.mk (𝟙 x))), ?_, ?_⟩
      · ext t
        exact hβα P x t
      · ext s
        exact hαβ P x s
    haveI hMα : IsIso (((M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from M.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (M.pullback x).obj) :=
      hαiso M
    haveI hNα : IsIso (((N.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (N.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from N.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (N.pullback x).obj) :=
      hαiso N
    haveI : IsIso (MonoidalCategory.tensorHom
        (((M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from M.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (M.pullback x).obj)
        (((N.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (N.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from N.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (N.pullback x).obj)) :=
      inferInstance
    haveI : (M.pullback x).obj.IsQuasicoherent := by
      haveI : (M.pullback x).obj.IsLocallyFree := (M.pullback x).property.1
      infer_instance
    haveI : (N.pullback x).obj.IsQuasicoherent := by
      haveI : (N.pullback x).obj.IsLocallyFree := (N.pullback x).property.1
      infer_instance
    have htop : IsAffineOpen (⊤ : x.base.Opens) :=
      AlgebraicGeometry.isAffineOpen_top x.base
    have hμbij := AlgebraicGeometry.Scheme.Modules.bijective_μ_sectionsFunctor
      (M.pullback x).obj (N.pullback x).obj htop
    haveI hμiso : IsIso (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens))
        (M.pullback x).obj (N.pullback x).obj) :=
      (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr hμbij
    show IsIso (MonoidalCategory.tensorHom
        (((M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (M.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from M.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (M.pullback x).obj)
        (((N.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
          ((Scheme.Modules.pullbackId x.base).hom.app (N.pullback x).obj).val.app (op ⊤)) :
          (show PresheafOfModulesOfCommRing
            ((Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor).op ⋙ Scheme.Γ)
            from N.carrier.val).obj (op x) ⟶
          (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens)).obj (N.pullback x).obj) ≫
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : x.base.Opens))
        (M.pullback x).obj (N.pullback x).obj)
    infer_instance

end HodgeAtoms.Stack
