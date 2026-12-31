module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomRegularSection
import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  _root_.AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w u₁ v₁

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)

/-- The tensor map on big-site sections over a slice object, for chart modules
`X` and `Y`: pullback along the chart morphism, tensor the pulled-back
sections, then apply the pullback tensor comparison. -/
private def realizationBigTensorApp :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    ∀ (X Y : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ),
      TensorProduct Γ((p.obj B.unop).left, ⊤)
          (↥((Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B)))
          (↥((Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B))) →ₗ[
        Γ((p.obj B.unop).left, ⊤)]
        ↥((Scheme.Modules.bigPresheaf (X ⊗ Y).obj).obj (p.op.obj B)) := by
  intro Q V p X Y B
  exact ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
      X.obj Y.obj).val.app (op ⊤)).hom ∘ₗ
    (Functor.LaxMonoidal.μ
      (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom

-- The sections tensor comparison commutes with a tensor of morphisms on
-- a pure tensor: evaluating `(f ⊗ₘ g)` on the image of `a ⊗ₜ b` in the
-- sections of `M ⊗ N` gives the image of `f a ⊗ₜ g b` in the sections of
-- `M' ⊗ N'`.
private theorem sectionsFunctor_app_tensorHom_μ {X : Scheme.{u}} (U : X.Opens)
    {M M' N N' : X.Modules} (f : M ⟶ M') (g : N ⟶ N')
    (a : Γ(M, U)) (b : Γ(N, U)) :
    ConcreteCategory.hom (Scheme.Modules.Hom.app (f ⊗ₘ g) U)
        (ConcreteCategory.hom (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N)
          (a ⊗ₜ b)) =
      ConcreteCategory.hom (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M' N')
        (ConcreteCategory.hom (Scheme.Modules.Hom.app f U) a ⊗ₜ
          ConcreteCategory.hom (Scheme.Modules.Hom.app g U) b) := by
  have hμnat := Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U) f g
  have h := ConcreteCategory.congr_hom hμnat (a ⊗ₜ b)
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.sectionsFunctor_map] at h
  exact h.symm

/-- Restriction on the big site commutes with the tensor map on sections:
restricting a pure tensor first and then tensoring equals tensoring first
and then restricting. -/
private theorem realizationBigTensorApp_natural :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    ∀ (X Y : QuasicoherentSheaf V) {B B' : (Over U)ᵒᵖ} (g : B ⟶ B')
      (s : (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B))
      (t : (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B)),
      Scheme.Modules.bigSectionsRestrict (X ⊗ Y).obj (p.map g.unop)
          (realizationBigTensorApp F U X Y B (s ⊗ₜ t)) =
        realizationBigTensorApp F U X Y B'
          ((Scheme.Modules.bigSectionsRestrict X.obj (p.map g.unop) s) ⊗ₜ
            (Scheme.Modules.bigSectionsRestrict Y.obj (p.map g.unop) t)) := by
  intro Q V p X Y B B' g s t
  -- Abbreviations for the maps at the two schemes.
  -- Element-level coercions for the two tensor comparisons.
  have hμh : ∀ z, ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
          X.obj Y.obj).val.app (op ⊤)).hom z =
        Scheme.Modules.Hom.app (Functor.LaxMonoidal.μ
          (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj) ⊤ z := fun _ => rfl
  have hμh' : ∀ z, ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom)
          X.obj Y.obj).val.app (op ⊤)).hom z =
        Scheme.Modules.Hom.app (Functor.LaxMonoidal.μ
          (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj) ⊤ z := fun _ => rfl
  -- Unfold the tensor maps on both sides.
  have hL : realizationBigTensorApp F U X Y B (s ⊗ₜ t) =
      ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
          X.obj Y.obj).val.app (op ⊤)).hom
        ((Functor.LaxMonoidal.μ
            (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom (s ⊗ₜ t)) :=
    rfl
  have hR : realizationBigTensorApp F U X Y B'
        ((Scheme.Modules.bigSectionsRestrict X.obj (p.map g.unop) s) ⊗ₜ
          (Scheme.Modules.bigSectionsRestrict Y.obj (p.map g.unop) t)) =
      ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom)
          X.obj Y.obj).val.app (op ⊤)).hom
        ((Functor.LaxMonoidal.μ
            (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B'.unop).left.Opens)) _ _).hom
          ((Scheme.Modules.bigSectionsRestrict X.obj (p.map g.unop) s) ⊗ₜ
            (Scheme.Modules.bigSectionsRestrict Y.obj (p.map g.unop) t))) := rfl
  rw [hL, hR, hμh, hμh']
  rw [Scheme.Modules.bigSectionsRestrict_apply (F := (X ⊗ Y).obj) (p.map g.unop) _]
  rw [Scheme.Modules.bigSectionsRestrict_apply (F := X.obj) (p.map g.unop) s]
  rw [Scheme.Modules.bigSectionsRestrict_apply (F := Y.obj) (p.map g.unop) t]
  -- Pull the sections of `μ` back through the pullback tensor comparison.
  have keyNat := (Scheme.Hom.pullbackSections_naturality (p.map g.unop).left
    ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj ⊗
      (Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj) ⊤
    (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj)
    ((Functor.LaxMonoidal.μ
      (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom (s ⊗ₜ t))).symm
  refine (Eq.trans (congrArg (fun z => ConcreteCategory.hom
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp (p.map g.unop).left
          (p.obj B.unop).hom).hom.app (X.obj ⊗ Y.obj) ≫
        (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app (X.obj ⊗ Y.obj)) ⊤) z) keyNat) ?_)
  -- The composition isomorphism of pullback is monoidal: rewrite the pullback
  -- of the tensor comparison through the two pullbacks.
  have hStep1 : (Scheme.Modules.pullback (p.map g.unop).left).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj) ≫
        (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app
          (X.obj ⊗ Y.obj) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p.map g.unop).left)
          (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
          (((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)) ≫
        ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj ⊗ₘ
          (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback ((p.map g.unop).left ≫
          (p.obj B.unop).hom)) X.obj Y.obj := by
    have key := Scheme.Modules.inv_δ_comp_pullbackComp_hom_app (p.map g.unop).left
      (p.obj B.unop).hom X.obj Y.obj
    simp only [Functor.Monoidal.inv_δ] at key
    calc (Scheme.Modules.pullback (p.map g.unop).left).map
            (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj) ≫
            (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app
              (X.obj ⊗ Y.obj)
        = (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p.map g.unop).left)
              (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
              (((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.map g.unop).left)
              (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
              (((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj))) ≫
            ((Scheme.Modules.pullback (p.map g.unop).left).map
              (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj) ≫
            (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app
              (X.obj ⊗ Y.obj)) := by
            rw [Functor.Monoidal.δ_μ, Category.id_comp]
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p.map g.unop).left)
            (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
            (((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)) ≫
          ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj ⊗ₘ
            (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pullback ((p.map g.unop).left ≫
            (p.obj B.unop).hom)) X.obj Y.obj := by
            rw [Category.assoc, key]
  have hStep2 : (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app (X.obj ⊗ Y.obj) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ((p.map g.unop).left ≫
          (p.obj B.unop).hom)) X.obj Y.obj ≫
        ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj ⊗ₘ
          (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj := by
    have key := Scheme.Modules.pullbackCongr_hom_app_comp_δ ((p.map g.unop).left ≫
        (p.obj B.unop).hom) (Over.w (p.map g.unop)) X.obj Y.obj
    calc (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app (X.obj ⊗ Y.obj)
        = (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app (X.obj ⊗ Y.obj) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj := by
          rw [Functor.Monoidal.δ_μ, Category.comp_id]
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ((p.map g.unop).left ≫
            (p.obj B.unop).hom)) X.obj Y.obj ≫
          ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj ⊗ₘ
            (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj := by
          rw [← Category.assoc, key, Category.assoc]
  -- The pullback of the sections tensor map, via `δ_app_pullbackSections_μ`.
  have hδapp : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p.map g.unop).left)
        (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
        (((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj))).app ⊤
      ((p.map g.unop).left.pullbackSections
        (((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj) ⊗
          ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)) ⊤
        ((Functor.LaxMonoidal.μ
          (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom (s ⊗ₜ t))) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor
          (⊤ : (p.obj B'.unop).left.Opens))
          ((Scheme.Modules.pullback (p.map g.unop).left).obj
            ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj))
          ((Scheme.Modules.pullback (p.map g.unop).left).obj
            ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj))
        ((p.map g.unop).left.pullbackSections
            ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj) ⊤ s ⊗ₜ
          (p.map g.unop).left.pullbackSections
            ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj) ⊤ t) := by
    have h := Scheme.Hom.δ_app_pullbackSections_μ (p.map g.unop).left
      ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj) (⊤ : (p.obj B.unop).left.Opens)
      ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj) s t
    exact h
  have hW0 := sectionsFunctor_app_tensorHom_μ (⊤ : (p.obj B'.unop).left.Opens)
    ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj :
      (Scheme.Modules.pullback (p.map g.unop).left).obj
          ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj) ⟶
        (Scheme.Modules.pullback ((p.map g.unop).left ≫ (p.obj B.unop).hom)).obj X.obj)
    ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj :
      (Scheme.Modules.pullback (p.map g.unop).left).obj
          ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj) ⟶
        (Scheme.Modules.pullback ((p.map g.unop).left ≫ (p.obj B.unop).hom)).obj Y.obj)
    ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj)
      ⊤ s)
    ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)
      ⊤ t)
  have hW' := sectionsFunctor_app_tensorHom_μ (⊤ : (p.obj B'.unop).left.Opens)
    ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj)
    ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj)
    (ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj) ⊤)
      ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj)
        ⊤ s))
    (ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj) ⊤)
      ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj)
        ⊤ t))
  -- Push the outer restriction's applications apart.
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have eτ : ∀ z, ((Scheme.Modules.pullbackComp (p.map g.unop).left
        (p.obj B.unop).hom).hom.app (X.obj ⊗ Y.obj)).app ⊤
        (((Scheme.Modules.pullback (p.map g.unop).left).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj)).app
            (Over.Hom.left (p.map g.unop) ⁻¹ᵁ ⊤) z) =
      ((((Scheme.Modules.pullback (p.map g.unop).left).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom) X.obj Y.obj)) ≫
        (Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app
          (X.obj ⊗ Y.obj)).app ⊤) z := fun _ => rfl
  rw [eτ, hStep1]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [hδapp]
  simp only [hStep2]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have e3 : ∀ w : Γ((Scheme.Modules.pullback ((p.map g.unop).left ≫ (p.obj B.unop).hom)).obj X.obj ⊗
        (Scheme.Modules.pullback ((p.map g.unop).left ≫ (p.obj B.unop).hom)).obj Y.obj, ⊤),
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ((p.map g.unop).left ≫
          (p.obj B.unop).hom)) X.obj Y.obj).app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback ((p.map g.unop).left ≫
          (p.obj B.unop).hom)) X.obj Y.obj).app ⊤ w) = w := by
    intro w
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Functor.Monoidal.μ_δ,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have e4 : ∀ x, ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj) ⊤)
      (ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj) ⊤)
        ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj
          X.obj) ⊤ x)) =
      ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app X.obj ≫
          (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj) ⊤)
          ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj
            X.obj) ⊤ x) := by
    intro _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have e5 : ∀ x, ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj) ⊤)
      (ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj) ⊤)
        ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj
          Y.obj) ⊤ x)) =
      ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp (p.map g.unop).left (p.obj B.unop).hom).hom.app Y.obj ≫
          (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj) ⊤)
          ((p.map g.unop).left.pullbackSections ((Scheme.Modules.pullback (p.obj B.unop).hom).obj
            Y.obj) ⊤ x) := by
    intro _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [e3]
  refine congrArg (fun z => ConcreteCategory.hom (Scheme.Modules.Hom.app
    (Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B'.unop).hom) X.obj Y.obj) ⊤) z) ?_
  exact ((congrArg (fun z => ConcreteCategory.hom (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app X.obj ⊗ₘ
        (Scheme.Modules.pullbackCongr (Over.w (p.map g.unop))).hom.app Y.obj) ⊤) z) hW0).trans
    hW').trans (by rw [e4 s, e5 t])
/-- The tensor comparison of a scheme morphism intertwines the tensor map
on big sections: pulling back a pure tensor along a chart map agrees with
tensoring the pulled-back sections. -/
private theorem realizationBigTensorApp_map :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    ∀ {X X' Y Y' : QuasicoherentSheaf V} (f : X ⟶ X') (h : Y ⟶ Y')
      (B : (Over U)ᵒᵖ)
      (s : (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B))
      (t : (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B)),
      ((Scheme.Modules.pullback (p.obj B.unop).hom).map (f ⊗ₘ h).hom).app ⊤
          (realizationBigTensorApp F U X Y B (s ⊗ₜ t)) =
        realizationBigTensorApp F U X' Y' B
          ((((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom).app ⊤ s) ⊗ₜ
            (((Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom).app ⊤ t)) := by
  intro Q V p X X' Y Y' f h B s t
  have hμ : ∀ z : Γ((Scheme.Modules.pullback (p.obj B.unop).hom).obj X.obj ⊗
        (Scheme.Modules.pullback (p.obj B.unop).hom).obj Y.obj, ⊤),
      ((Scheme.Modules.pullback (p.obj B.unop).hom).map (f.hom ⊗ₘ h.hom)).app ⊤
          (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
            X.obj Y.obj).app ⊤) z) =
        ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
            X'.obj Y'.obj).app ⊤)
          ((((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom ⊗ₘ
            (Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom)).app ⊤ z) := by
    intro z
    have hnat := Functor.LaxMonoidal.μ_natural
      (Scheme.Modules.pullback (p.obj B.unop).hom) f.hom h.hom
    have happ := ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) hnat) z
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using happ.symm
  have hsec : ((((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom ⊗ₘ
        (Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom).app ⊤)
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor
          (⊤ : (p.obj B.unop).left.Opens)) _ _).hom (s ⊗ₜ t))) =
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor
          (⊤ : (p.obj B.unop).left.Opens)) _ _).hom
        ((((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom).app ⊤ s) ⊗ₜ
          (((Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom).app ⊤ t))) := by
    have hnat := Functor.LaxMonoidal.μ_natural
      (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens))
      ((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom)
      ((Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom)
    have happ := ConcreteCategory.congr_hom hnat (s ⊗ₜ t)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
    exact happ.symm
  show (((Scheme.Modules.pullback (p.obj B.unop).hom).map (f.hom ⊗ₘ h.hom)).app ⊤)
        (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
          X.obj Y.obj).app ⊤)
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor
            (⊤ : (p.obj B.unop).left.Opens)) _ _).hom (s ⊗ₜ t))) =
      (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
          X'.obj Y'.obj).app ⊤)
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor
          (⊤ : (p.obj B.unop).left.Opens)) _ _).hom
          ((((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom).app ⊤ s) ⊗ₜ
            (((Scheme.Modules.pullback (p.obj B.unop).hom).map h.hom).app ⊤ t))))
  rw [hμ, hsec]

/-- The comparison of the realization is inverse to its inverse on
sections. -/
private theorem realizationComparison_hom_inv :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    ∀ (M : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ)
      (y : (((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
        Scheme.bigPresheafFunctor V ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}).obj M).obj B),
      (r.comparison.hom.app M).app B ((r.comparison.inv.app M).app B y) = y := by
  intro Q V p r M B y
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app r.comparison.inv_hom_id M) B) y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
  exact h

/-- Restriction of lifted big sections along a slice morphism is
restriction on the big site. -/
private theorem realizationComparison_map_apply :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    ∀ (M : QuasicoherentSheaf V) {B B' : (Over U)ᵒᵖ} (g : B ⟶ B')
      (x : (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B)),
      ((((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
        Scheme.bigPresheafFunctor V ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}).obj M).map g) (ULift.up x) =
        ULift.up (Scheme.Modules.bigSectionsRestrict M.obj (p.map g.unop) x) := by
  intro Q V p M B B' g x
  show ULift.up ((Scheme.Modules.bigPresheaf M.obj).map ((p.map g.unop).op) x) = _
  rw [Scheme.Modules.bigPresheaf_map_apply]

/-- The comparison identifies slice restriction with big-site
restriction. -/
private theorem realizationComparison_naturality_down :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    let r := flatSlice_vectorModuleRealizationBundle F site U
    ∀ (M : QuasicoherentSheaf V) {B B' : (Over U)ᵒᵖ} (g : B ⟶ B')
      (w : (G.obj M).val.obj B),
      ((r.comparison.hom.app M).app B' ((G.obj M).val.map g w)).down =
        Scheme.Modules.bigSectionsRestrict M.obj (p.map g.unop)
          (((r.comparison.hom.app M).app B w).down) := by
  intro Q V p W G r M B B' g w
  have hnat : (r.comparison.hom.app M).app B' ((G.obj M).val.map g w) =
      (((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
        Scheme.bigPresheafFunctor V ⋙
        PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ⋙
        (Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}).obj M).map g
        ((r.comparison.hom.app M).app B w) :=
    ConcreteCategory.congr_hom ((r.comparison.hom.app M).naturality g) w
  rw [hnat]
  conv_lhs => rw [← ULift.up_down ((r.comparison.hom.app M).app B w)]
  rw [realizationComparison_map_apply, ULift.up_down]

/-- The comparison identifies the action of a chart morphism with
pullback of big sections. -/
private theorem realizationComparison_map_down :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    let r := flatSlice_vectorModuleRealizationBundle F site U
    ∀ (M M' : QuasicoherentSheaf V) (f : M ⟶ M') (B : (Over U)ᵒᵖ)
      (w : (G.obj M).val.obj B),
      ((r.comparison.hom.app M').app B ((G.map f).val.app B w)).down =
        (((Scheme.Modules.pullback (p.obj B.unop).hom).map f.hom).app ⊤)
          (((r.comparison.hom.app M).app B w).down) := by
  intro Q V p W G r M M' f B w
  -- Naturality of the comparison isomorphism in the module variable `f : M ⟶ M'`.
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (r.comparison.hom.naturality f) B) w
  -- Push the two composites apart on both sides of the naturality square.
  have hL : (ConcreteCategory.hom
        (((r.functor ⋙ SheafOfModules.toSheaf W ⋙ sheafToPresheaf _ _).map f ≫
          r.comparison.hom.app M').app B)) w =
      (r.comparison.hom.app M').app B ((G.map f).val.app B w) := by
    rw [NatTrans.comp_app]
    rfl
  have hR : (ConcreteCategory.hom
        ((r.comparison.hom.app M ≫
          ((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
          Scheme.bigPresheafFunctor V ⋙ PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ⋙
          (Functor.whiskeringRight _ _ _).obj
            AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}).map f).app B)) w =
      (ConcreteCategory.hom
        ((((SheafOfModules.isQuasicoherent V.ringCatSheaf).ι ⋙
          Scheme.bigPresheafFunctor V ⋙ PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V).obj ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ⋙
          (Functor.whiskeringRight _ _ _).obj
            AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}).map f).app B))
        ((r.comparison.hom.app M).app B w) := by
    rw [NatTrans.comp_app]
    rfl
  rw [hL, hR] at hnat
  -- The right-hand side of the naturality square is the pullback of `f.hom`
  -- on big sections, read through the lift.
  rw [hnat]
  rfl
/-- The component of the presheaf tensor map at a slice object. -/
private def realizationPresheafTensorMapApp :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ (X Y : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ),
      ((G.obj X).val ⊗ (G.obj Y).val).obj B ⟶ (G.obj (X ⊗ Y)).val.obj B := by
  intro Q V p W G X Y B
  let r := flatSlice_vectorModuleRealizationBundle F site U
  have hε := realizationComparison_hom_inv F site U
  have hsmulInv : ∀ (M : QuasicoherentSheaf V) (a : W.obj.obj B)
      (z : (G.obj M).val.obj B),
      (r.comparison.inv.app M).app B (ULift.up
        ((show Γ((p.obj B.unop).left, ⊤) from
            (r.ringIso.hom.app B a).down) •
          (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from
            ((r.comparison.hom.app M).app B z).down))) = a • z := by
    intro M a z
    apply (ConcreteCategory.bijective_of_isIso
      ((r.comparison.hom.app M).app B)).injective
    rw [hε, r.comparison_smul]
  have hsmulUp : ∀ (M : QuasicoherentSheaf V) (a : W.obj.obj B)
      (w : (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B)),
      (r.comparison.inv.app M).app B (ULift.up
        ((show Γ((p.obj B.unop).left, ⊤) from
            (r.ringIso.hom.app B a).down) • w)) =
        a • (show (G.obj M).val.obj B from
          (r.comparison.inv.app M).app B (ULift.up w)) := by
    intro M a w
    have h := hsmulInv M a (show (G.obj M).val.obj B from
      (r.comparison.inv.app M).app B (ULift.up w))
    rwa [hε, ULift.up_down] at h
  have hdownSmul : ∀ (M : QuasicoherentSheaf V) (a : W.obj.obj B)
      (s : (G.obj M).val.obj B),
      ((r.comparison.hom.app M).app B (a • s)).down =
        (show Γ((p.obj B.unop).left, ⊤) from
            (r.ringIso.hom.app B a).down) •
          (show (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B) from
            ((r.comparison.hom.app M).app B s).down) :=
    fun M a s => congrArg ULift.down (r.comparison_smul M B a s)
  have hupAdd : ∀ (M : QuasicoherentSheaf V)
      (a b : (Scheme.Modules.bigPresheaf M.obj).obj (p.op.obj B)),
      ULift.up (a + b) = ULift.up a + ULift.up b :=
    fun M a b => rfl
  have hdownAdd : ∀ (M : QuasicoherentSheaf V) (s₁ s₂ : (G.obj M).val.obj B),
      ((r.comparison.hom.app M).app B (s₁ + s₂)).down =
        ((r.comparison.hom.app M).app B s₁).down +
          ((r.comparison.hom.app M).app B s₂).down := by
    intro M s₁ s₂
    rw [map_add]
    rfl
  exact ModuleCat.ofHom (TensorProduct.lift {
    toFun := fun s => {
      toFun := fun t => (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
        (realizationBigTensorApp F U X Y B
          ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
              ((r.comparison.hom.app X).app B s).down) ⊗ₜ
            (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
              ((r.comparison.hom.app Y).app B t).down))))
      map_add' := by
        intro t₁ t₂
        rw [hdownAdd, TensorProduct.tmul_add, map_add, hupAdd, map_add]
      map_smul' := by
        intro a t
        rw [hdownSmul, TensorProduct.tmul_smul, map_smul]
        exact hsmulUp (X ⊗ Y) a _ }
    map_add' := by
      intro s₁ s₂
      ext t
      simp only [LinearMap.add_apply]
      show (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B (s₁ + s₂)).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down)))) =
        (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B s₁).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down)))) +
        (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B s₂).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down))))
      rw [hdownAdd, TensorProduct.add_tmul, map_add, hupAdd, map_add]
    map_smul' := by
      intro a s
      ext t
      simp only [LinearMap.smul_apply]
      show (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B (a • s)).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down)))) =
        a • (show (G.obj (X ⊗ Y)).val.obj B from
          (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B s).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down)))))
      rw [hdownSmul]
      have hsmulT : ((show Γ((p.obj B.unop).left, ⊤) from
              (r.ringIso.hom.app B a).down) •
            (show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
              ((r.comparison.hom.app X).app B s).down)) ⊗ₜ[Γ((p.obj B.unop).left, ⊤)]
          (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
            ((r.comparison.hom.app Y).app B t).down) =
          (show Γ((p.obj B.unop).left, ⊤) from
              (r.ringIso.hom.app B a).down) •
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B s).down) ⊗ₜ[Γ((p.obj B.unop).left, ⊤)]
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B t).down)) :=
        (TensorProduct.smul_tmul' _ _ _).symm
      rw [hsmulT, map_smul]
      exact hsmulUp (X ⊗ Y) a _ })

/-- The presheaf-level tensor map for the realization: on sections over a
slice object, identify sections with big sections over the chart, tensor
them there, and transport back along the comparison. -/
private def realizationPresheafTensorMap :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ (X Y : QuasicoherentSheaf V),
      (G.obj X).val ⊗ (G.obj Y).val ⟶ (G.obj (X ⊗ Y)).val := by
  intro Q V p W G X Y
  let r := flatSlice_vectorModuleRealizationBundle F site U
  letI : ∀ B : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj B) := fun B =>
    inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj B))
  refine { app := fun B => realizationPresheafTensorMapApp F site U X Y B, naturality := ?_ }
  · intro B B' g
    ext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s t =>
      have h1 : ((G.obj X).val ⊗ (G.obj Y).val).map g (s ⊗ₜ t) =
          ((G.obj X).val.map g s) ⊗ₜ[↥(W.obj.obj B')] ((G.obj Y).val.map g t) := rfl
      have h2 : ∀ (B : (Over U)ᵒᵖ) (x : (G.obj X).val.obj B) (y : (G.obj Y).val.obj B),
          (realizationPresheafTensorMapApp F site U X Y B) (x ⊗ₜ[↥(W.obj.obj B)] y) =
            (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
              (realizationBigTensorApp F U X Y B
                ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                    ((r.comparison.hom.app X).app B x).down) ⊗ₜ
                  (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                    ((r.comparison.hom.app Y).app B y).down)))) := by
        intro B x y
        unfold realizationPresheafTensorMapApp
        exact TensorProduct.lift.tmul x y
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      show (realizationPresheafTensorMapApp F site U X Y B')
            (((G.obj X).val ⊗ (G.obj Y).val).map g (s ⊗ₜ t)) =
          (G.obj (X ⊗ Y)).val.map g
            ((realizationPresheafTensorMapApp F site U X Y B) (s ⊗ₜ[↥(W.obj.obj B)] t))
      rw [h1, h2, h2]
      apply (ConcreteCategory.bijective_of_isIso
        ((r.comparison.hom.app (X ⊗ Y)).app B')).injective
      apply ULift.down_injective
      have hrestr : ULift.down ((r.comparison.hom.app (X ⊗ Y)).app B'
            ((G.obj (X ⊗ Y)).val.map g ((r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
              (realizationBigTensorApp F U X Y B
                (((r.comparison.hom.app X).app B s).down ⊗ₜ
                  ((r.comparison.hom.app Y).app B t).down)))))) =
          Scheme.Modules.bigSectionsRestrict (X ⊗ Y).obj (p.map g.unop)
            (realizationBigTensorApp F U X Y B
              (((r.comparison.hom.app X).app B s).down ⊗ₜ
                ((r.comparison.hom.app Y).app B t).down)) := by
        rw [realizationComparison_naturality_down, realizationComparison_hom_inv,
          ULift.up_down]
      rw [realizationComparison_hom_inv, ULift.up_down, realizationComparison_naturality_down,
        realizationComparison_naturality_down, hrestr]
      exact (realizationBigTensorApp_natural F U X Y g _ _).symm

/-- The presheaf tensor map on a pure tensor of sections. -/
private theorem realizationPresheafTensorMap_app_tmul :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    let r := flatSlice_vectorModuleRealizationBundle F site U
    letI : ∀ B : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj B) := fun B =>
      inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj B))
    ∀ (X Y : QuasicoherentSheaf V) (B : (Over U)ᵒᵖ) (x : (G.obj X).val.obj B)
      (y : (G.obj Y).val.obj B),
      (realizationPresheafTensorMap F site U X Y).app B (x ⊗ₜ y) =
        (r.comparison.inv.app (X ⊗ Y)).app B (ULift.up
          (realizationBigTensorApp F U X Y B
            ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app X).app B x).down) ⊗ₜ
              (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                ((r.comparison.hom.app Y).app B y).down)))) := by
  intro Q V p W G r X Y B x y
  show (realizationPresheafTensorMapApp F site U X Y B) (x ⊗ₜ y) = _
  unfold realizationPresheafTensorMapApp
  exact TensorProduct.lift.tmul x y

/-- The tensor map of the realization, transported from presheaves to
sheaves along sheafification. -/
def realizationTensorHom :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ (X Y : QuasicoherentSheaf V), G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y) := by
  intro Q V W G X Y
  exact (SheafOfModules.tensorUnderlyingIso (G.obj X) (G.obj Y)).hom ≫
    (PresheafOfModules.sheafification (𝟙 W.obj)).map
      (realizationPresheafTensorMap F site U X Y) ≫
    (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X ⊗ Y))).hom

/-- The presheaf tensor map is natural in both chart modules. -/
private theorem realizationPresheafTensorMap_naturality :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ {X X' Y Y' : QuasicoherentSheaf V} (f : X ⟶ X') (h : Y ⟶ Y'),
      ((G.map f).val ⊗ₘ (G.map h).val) ≫
          realizationPresheafTensorMap F site U X' Y' =
        realizationPresheafTensorMap F site U X Y ≫ (G.map (f ⊗ₘ h)).val := by
  intro Q V W G X X' Y Y' f h
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
  letI : ∀ B : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj B) := fun B =>
    inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj B))
  apply PresheafOfModules.hom_ext
  intro B
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s t =>
    rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hth : ((G.map f).val ⊗ₘ (G.map h).val).app B (s ⊗ₜ t) =
        ((G.map f).val.app B s) ⊗ₜ ((G.map h).val.app B t) := rfl
    rw [hth]
    rw [realizationPresheafTensorMap_app_tmul F site U X' Y' B,
      realizationPresheafTensorMap_app_tmul F site U X Y B]
    apply (ConcreteCategory.bijective_of_isIso
      ((r.comparison.hom.app (X' ⊗ Y')).app B)).injective
    apply ULift.down_injective
    rw [realizationComparison_hom_inv F site U (X' ⊗ Y') B]
    rw [ULift.up_down]
    rw [realizationComparison_map_down F site U (X ⊗ Y) (X' ⊗ Y')
      (f ⊗ₘ h) B]
    rw [realizationComparison_hom_inv F site U (X ⊗ Y) B]
    rw [ULift.up_down]
    rw [realizationBigTensorApp_map F U f h B
      (((r.comparison.hom.app X).app B s).down)
      (((r.comparison.hom.app Y).app B t).down)]
    rw [realizationComparison_map_down F site U X X' f B s,
      realizationComparison_map_down F site U Y Y' h B t]
/-- The section of the realization of the tensor unit of chart modules which corresponds, over each
slice object, to the unit section `1` of the structure sheaf of the chart; see
`realizationUnitSection_comparison`. -/
def realizationUnitSection :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    (G.obj (𝟙_ (QuasicoherentSheaf V))).sections := by
  intro Q V W G
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
  let M0 : QuasicoherentSheaf V :=
    ⟨MonoidalCategoryStruct.tensorUnit V.Modules, by infer_instance⟩
  let E0 := r.functor.obj M0
  let secOf : ∀ B : (Over U)ᵒᵖ, (E0.val.obj B) :=
    fun B => (r.comparison.inv.app M0).app B
      (ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
        (1 : Γ((p.obj B.unop).left, ⊤))))
  have hcomp : ∀ X : (Over U)ᵒᵖ, (r.comparison.hom.app M0).app X (secOf X) =
      ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj X.unop).hom).inv.app ⊤
        (1 : Γ((p.obj X.unop).left, ⊤))) := by
    intro X
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app r.comparison.inv_hom_id M0) X)
      (ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj X.unop).hom).inv.app ⊤
        (1 : Γ((p.obj X.unop).left, ⊤))))
    show (r.comparison.hom.app M0).app X ((r.comparison.inv.app M0).app X
      (ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj X.unop).hom).inv.app ⊤
        (1 : Γ((p.obj X.unop).left, ⊤))))) = _
    simp only [ConcreteCategory.comp_apply, NatTrans.id_app] at h
    exact h
  have hsec : ∀ ⦃B B' : (Over U)ᵒᵖ⦄ (g : B ⟶ B'), E0.val.map g (secOf B) = secOf B' := by
    intro B B' g
    have hinj : Function.Injective ((r.comparison.hom.app M0).app B') :=
      (ConcreteCategory.bijective_of_isIso _).injective
    apply hinj
    have hnat := ConcreteCategory.congr_hom ((r.comparison.hom.app M0).naturality g) (secOf B)
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hcomp B] at hnat
    refine hnat.trans ?_
    show ULift.up (Scheme.Modules.bigSectionsRestrict _
      (p.map g.unop) ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
        (1 : Γ((p.obj B.unop).left, ⊤)))) =
      (r.comparison.hom.app M0).app B' (secOf B')
    rw [Scheme.Modules.bigSectionsRestrict_pullbackObjUnitIso_inv_one, hcomp B']
  exact E0.val.sectionsMk secOf hsec

/-- Under the comparison of sections on the slice with big sections on the chart, the unit
section corresponds to `1`. -/
theorem realizationUnitSection_comparison :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    ∀ B : (Over U)ᵒᵖ,
      (r.comparison.hom.app (𝟙_ (QuasicoherentSheaf V))).app B
          ((realizationUnitSection F site U).eval B) =
        ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
          (1 : Γ((p.obj B.unop).left, ⊤))) := by
  intro Q V p r B
  exact realizationComparison_hom_inv F site U _ B _

/-- Multiplication by the unit section is an isomorphism from the slice ring to the realization
of the tensor unit. -/
theorem realizationUnitSection_isIso :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    IsIso ((G.obj (𝟙_ (QuasicoherentSheaf V))).unitHomEquiv.symm
      (realizationUnitSection F site U)) := by
  intro Q V G
  let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
  let M0 : QuasicoherentSheaf V :=
    ⟨MonoidalCategoryStruct.tensorUnit V.Modules, by infer_instance⟩
  let E0 := r.functor.obj M0
  let sec : E0.sections := realizationUnitSection F site U
  let secOf : ∀ B : (Over U)ᵒᵖ, (E0.val.obj B) := fun B => sec.eval B
  have hcomp : ∀ X : (Over U)ᵒᵖ, (r.comparison.hom.app M0).app X (secOf X) =
      ULift.up ((Scheme.Modules.pullbackObjUnitIso (p.obj X.unop).hom).inv.app ⊤
        (1 : Γ((p.obj X.unop).left, ⊤))) := realizationUnitSection_comparison F site U
  let φ : SheafOfModules.unit W ⟶ E0 := E0.unitHomEquiv.symm sec
  have hφapp : ∀ (B : (Over U)ᵒᵖ) (a : W.obj.obj B),
      (φ.val.app B).hom a = a • secOf B :=
    fun B a => Stacks.SheafOfModules.unitHomEquiv_symm_val_app_apply E0 sec B a
  have hcompSmul : ∀ (B : (Over U)ᵒᵖ) (a : W.obj.obj B),
      (r.comparison.hom.app M0).app B (a • secOf B) =
        ULift.up ((show (Scheme.bigRingCatSheaf V).obj.obj (p.op.obj B)
            from (r.ringIso.hom.app B a).down) •
          (show (Scheme.Modules.bigPresheaf
              (MonoidalCategoryStruct.tensorUnit V.Modules)).obj (p.op.obj B)
            from ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
              (1 : Γ((p.obj B.unop).left, ⊤))))) := by
    intro B a
    have h := r.comparison_smul M0 B a (secOf B)
    rw [hcomp B] at h
    exact h
  have h1inv : ∀ B : (Over U)ᵒᵖ,
      (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
          ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
            (1 : Γ((p.obj B.unop).left, ⊤))) = (1 : Γ((p.obj B.unop).left, ⊤)) :=
    fun B => congr($((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv_hom_id).app ⊤
      (1 : Γ((p.obj B.unop).left, ⊤)))
  have hHomInvBig : ∀ (B : (Over U)ᵒᵖ)
      (α : (Scheme.bigRingCatSheaf V).obj.obj (p.op.obj B)),
      (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
          (α • (show (Scheme.Modules.bigPresheaf
              (MonoidalCategoryStruct.tensorUnit V.Modules)).obj (p.op.obj B)
            from ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
              (1 : Γ((p.obj B.unop).left, ⊤))))) =
        (show Γ((p.obj B.unop).left, ⊤) from α) := by
    intro B α
    show (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
        ((show Γ((p.obj B.unop).left, ⊤) from α) •
          ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
            (1 : Γ((p.obj B.unop).left, ⊤)))) = _
    rw [Scheme.Modules.Hom.app_smul, h1inv]
    simp
  have hbij : ∀ B : (Over U)ᵒᵖ, Function.Bijective (⇑(φ.val.app B).hom) := by
    intro B
    have hcompInj : Function.Injective ((r.comparison.hom.app M0).app B) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    have hhomInj : Function.Injective
        ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤) := by
      intro x y hxy
      have hx : (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
          ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤ x) = x :=
        congr($((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom_inv_id).app ⊤ x)
      have hy : (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).inv.app ⊤
          ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤ y) = y :=
        congr($((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom_inv_id).app ⊤ y)
      rw [← hx, ← hy, hxy]
    have hringInj : Function.Injective (r.ringIso.hom.app B) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    constructor
    · intro a a' haa
      have h1 := congrArg ((r.comparison.hom.app M0).app B) haa
      rw [hφapp, hφapp] at h1
      rw [hcompSmul, hcompSmul] at h1
      have h2 := ULift.up_injective h1
      have h3 := congrArg
        ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤) h2
      rw [hHomInvBig, hHomInvBig] at h3
      exact hringInj (ULift.down_injective h3)
    · intro y
      refine ⟨r.ringIso.inv.app B (ULift.up
        ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
          (((r.comparison.hom.app M0).app B y).down))), ?_⟩
      apply hcompInj
      rw [hφapp, hcompSmul]
      have hβ : (r.ringIso.hom.app B (r.ringIso.inv.app B (ULift.up
          ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
            (((r.comparison.hom.app M0).app B y).down))))).down =
          (Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
            (((r.comparison.hom.app M0).app B y).down) := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app r.ringIso.inv_hom_id B) (ULift.up
            ((Scheme.Modules.pullbackObjUnitIso (p.obj B.unop).hom).hom.app ⊤
              (((r.comparison.hom.app M0).app B y).down)))
        simp only [ConcreteCategory.comp_apply, NatTrans.id_app] at h
        exact congrArg ULift.down h
      rw [← ULift.up_down ((r.comparison.hom.app M0).app B y)]
      congr 1
      exact hhomInj (by rw [hHomInvBig]; exact hβ)
  exact Stacks.SheafOfModules.isIso_of_bijective_val_app φ hbij

/-- The realization of the tensor unit of chart modules is the tensor unit
on the slice: the inverse is multiplication by the unit section
`realizationUnitSection`. -/
def realizationUnitIso :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    G.obj (𝟙_ (QuasicoherentSheaf V)) ≅ 𝟙_ (SheafOfModules.{max 1 v u w} W) := by
  intro Q V W G
  haveI := realizationUnitSection_isIso F site U
  exact (asIso ((G.obj (𝟙_ (QuasicoherentSheaf V))).unitHomEquiv.symm
      (realizationUnitSection F site U))).symm ≪≫
    eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (site.structureSheafAsSmall.{v, u, w}.over U)).symm

/-- The inverse of the realization of the tensor unit is the map of modules attached to the unit
section. -/
theorem realizationUnitIso_inv :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    (realizationUnitIso F site U).inv =
      eqToHom (TauCeti.SheafOfModules.tensorUnit_eq
          (site.structureSheafAsSmall.{v, u, w}.over U)) ≫
        (G.obj (𝟙_ (QuasicoherentSheaf V))).unitHomEquiv.symm (realizationUnitSection F site U) := by
  intro Q V G
  rfl

/-- The inverse of the realization of the tensor unit sends a section `a` of the slice ring over
`B` to `a` times the unit section over `B`. -/
theorem realizationUnitIso_inv_app :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    ∀ (B : (Over U)ᵒᵖ) (a : W.obj.obj B),
      ((eqToHom (TauCeti.SheafOfModules.tensorUnit_eq
          (site.structureSheafAsSmall.{v, u, w}.over U)).symm ≫
        (realizationUnitIso F site U).inv).val.app B).hom a =
      a • (realizationUnitSection F site U).eval B := by
  intro Q V W B a
  rw [realizationUnitIso_inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact Stacks.SheafOfModules.unitHomEquiv_symm_val_app_apply _ _ B a

/-- The tensor map of the realization, described on sections: it is the sheafification of the map
of presheaves which on a pure tensor is the tensor of the corresponding pulled-back sections on
the chart. -/
theorem realizationTensorHom_eq :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let p : Over U ⥤ Over V := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let G := r.functor
    letI : ∀ B : (Over U)ᵒᵖ, CommRing ↥(W.obj.obj B) := fun B =>
      inferInstanceAs (CommRing ↥((site.structureSheafAsSmall.{v, u, w}.over U).obj.obj B))
    ∀ (X Y : QuasicoherentSheaf V),
      ∃ t : (G.obj X).val ⊗ (G.obj Y).val ⟶ (G.obj (X ⊗ Y)).val,
        realizationTensorHom F site U X Y =
          (SheafOfModules.tensorUnderlyingIso (G.obj X) (G.obj Y)).hom ≫
            (PresheafOfModules.sheafification (𝟙 W.obj)).map t ≫
            (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X ⊗ Y))).hom ∧
        ∀ (B : (Over U)ᵒᵖ) (x : (G.obj X).val.obj B) (y : (G.obj Y).val.obj B),
          (r.comparison.hom.app (X ⊗ Y)).app B (t.app B (x ⊗ₜ y)) =
            ULift.up ((((Functor.LaxMonoidal.μ (Scheme.Modules.pullback (p.obj B.unop).hom)
                X.obj Y.obj).val.app (op ⊤)).hom
              ((Functor.LaxMonoidal.μ
                  (Scheme.Modules.sectionsFunctor (⊤ : (p.obj B.unop).left.Opens)) _ _).hom
                ((show (Scheme.Modules.bigPresheaf X.obj).obj (p.op.obj B) from
                    ((r.comparison.hom.app X).app B x).down) ⊗ₜ
                  (show (Scheme.Modules.bigPresheaf Y.obj).obj (p.op.obj B) from
                    ((r.comparison.hom.app Y).app B y).down))))) := by
  intro Q V p W r G X Y
  refine ⟨realizationPresheafTensorMap F site U X Y, rfl, fun B x y => ?_⟩
  rw [realizationPresheafTensorMap_app_tmul, realizationComparison_hom_inv]
  rfl

/-- The evaluation pairing of a finite locally free sheaf with its dual,
transported to quasi-coherent sheaves on the chart. -/
private def realizationEvQC :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    ∀ M : FiniteLocallyFreeSheaf V,
      (FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual M) ⊗
          (FiniteLocallyFreeSheaf.toQuasicoherent V).obj M ⟶
        (FiniteLocallyFreeSheaf.toQuasicoherent V).obj
          (𝟙_ (FiniteLocallyFreeSheaf V)) := by
  intro Q V M
  exact ObjectProperty.homMk ((β_ ((ihom M.obj).obj (𝟙_ V.Modules)) M.obj).hom ≫
    (ihom.ev M.obj).app (𝟙_ V.Modules))

/-- The unit of finite locally free sheaves maps to the unit of
quasi-coherent sheaves under the inclusion. -/
private def realizationToQuasicoherentUnitIso :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    (FiniteLocallyFreeSheaf.toQuasicoherent V).obj (𝟙_ (FiniteLocallyFreeSheaf V)) ≅
      𝟙_ (QuasicoherentSheaf V) := by
  intro Q V
  exact ObjectProperty.isoMk _ (Iso.refl _)

/-- The evaluation pairing of the realization of a finite locally free
sheaf with the realization of its dual. -/
def realizationEvPairing :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ M : FiniteLocallyFreeSheaf V,
      G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
          (FiniteLocallyFreeSheaf.dual M)) ⊗
        G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M) ⟶
        𝟙_ (SheafOfModules.{max 1 v u w} W) := by
  intro Q V W G M
  exact realizationTensorHom F site U _ _ ≫ G.map (realizationEvQC F U M) ≫
    (G.mapIso (realizationToQuasicoherentUnitIso F U)).hom ≫
    (realizationUnitIso F site U).hom

/-- The evaluation pairing of the realization is the tensor map of the realization, then the
realization of the evaluation of the sheaf dual on the chart, then the unit comparison. -/
theorem realizationEvPairing_eq :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ (M : FiniteLocallyFreeSheaf V)
      (e : (FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dual M) ⊗
        (FiniteLocallyFreeSheaf.toQuasicoherent V).obj M ⟶ 𝟙_ (QuasicoherentSheaf V)),
      e.hom = (β_ ((ihom M.obj).obj (𝟙_ V.Modules)) M.obj).hom ≫
        (ihom.ev M.obj).app (𝟙_ V.Modules) →
      realizationEvPairing F site U M =
        realizationTensorHom F site U _ _ ≫ G.map e ≫ (realizationUnitIso F site U).hom := by
  intro Q V G M e he
  have h : e = realizationEvQC F U M ≫ (realizationToQuasicoherentUnitIso F U).hom := by
    apply ObjectProperty.hom_ext
    exact he.trans (Category.comp_id _).symm
  rw [h, Functor.map_comp, Category.assoc]
  rfl

/-- The tensor map of the realization is natural in both chart modules. -/
theorem realizationTensorHom_naturality :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ {X X' Y Y' : QuasicoherentSheaf V} (f : X ⟶ X') (h : Y ⟶ Y'),
      (G.map f ⊗ₘ G.map h) ≫ realizationTensorHom F site U X' Y' =
        realizationTensorHom F site U X Y ≫ G.map (f ⊗ₘ h) := by
  intro Q V W G X X' Y Y' f h
  calc (G.map f ⊗ₘ G.map h) ≫ realizationTensorHom F site U X' Y'
      = (SheafOfModules.tensorUnderlyingIso (G.obj X) (G.obj Y)).hom ≫
          (PresheafOfModules.sheafification (𝟙 W.obj)).map
            (((G.map f).val ⊗ₘ (G.map h).val) ≫
              realizationPresheafTensorMap F site U X' Y') ≫
          (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X' ⊗ Y'))).hom := by
        show (G.map f ⊗ₘ G.map h) ≫
            ((SheafOfModules.tensorUnderlyingIso (G.obj X') (G.obj Y')).hom ≫
              (PresheafOfModules.sheafification (𝟙 W.obj)).map
                (realizationPresheafTensorMap F site U X' Y') ≫
              (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X' ⊗ Y'))).hom) = _
        have hnat := SheafOfModules.tensorUnderlyingIso_naturality_assoc (G.map f) (G.map h)
          ((PresheafOfModules.sheafification (𝟙 W.obj)).map
            (realizationPresheafTensorMap F site U X' Y') ≫
            (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X' ⊗ Y'))).hom)
        rw [hnat, Functor.map_comp_assoc]
    _ = (SheafOfModules.tensorUnderlyingIso (G.obj X) (G.obj Y)).hom ≫
          (PresheafOfModules.sheafification (𝟙 W.obj)).map
            (realizationPresheafTensorMap F site U X Y) ≫
          (PresheafOfModules.sheafification (𝟙 W.obj)).map (G.map (f ⊗ₘ h)).val ≫
          (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X' ⊗ Y'))).hom := by
        rw [realizationPresheafTensorMap_naturality F site U f h, Functor.map_comp]
        rfl
    _ = (SheafOfModules.tensorUnderlyingIso (G.obj X) (G.obj Y)).hom ≫
          (PresheafOfModules.sheafification (𝟙 W.obj)).map
            (realizationPresheafTensorMap F site U X Y) ≫
          (TauCeti.SheafOfModules.sheafificationIso W (G.obj (X ⊗ Y))).hom ≫
          G.map (f ⊗ₘ h) := by
        have hnat := TauCeti.SheafOfModules.sheafificationIso_hom_naturality
          (G.map (f ⊗ₘ h))
        rw [hnat]
    _ = realizationTensorHom F site U X Y ≫ G.map (f ⊗ₘ h) := rfl

/-- Naturality of the chart evaluation pairing in the finite locally free
sheaf. -/
private theorem realizationEvQC_naturality :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    ∀ {M M' : FiniteLocallyFreeSheaf V} (φ : M ⟶ M'),
      ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
          (FiniteLocallyFreeSheaf.dualFunctor.map φ.op) ⊗ₘ
            𝟙 _) ≫
          realizationEvQC F U M =
        (𝟙 _ ⊗ₘ (FiniteLocallyFreeSheaf.toQuasicoherent V).map φ) ≫
          realizationEvQC F U M' := by
  intro Q V M M' φ
  apply ObjectProperty.hom_ext
  change ((MonoidalClosed.pre φ.hom).app (𝟙_ V.Modules) ⊗ₘ 𝟙 M.obj) ≫
      ((β_ ((ihom M.obj).obj (𝟙_ V.Modules)) M.obj).hom ≫
        (ihom.ev M.obj).app (𝟙_ V.Modules)) =
    (𝟙 ((ihom M'.obj).obj (𝟙_ V.Modules)) ⊗ₘ φ.hom) ≫
      ((β_ ((ihom M'.obj).obj (𝟙_ V.Modules)) M'.obj).hom ≫
        (ihom.ev M'.obj).app (𝟙_ V.Modules))
  rw [tensorHom_id, id_tensorHom]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev φ.hom (𝟙_ V.Modules),
    BraidedCategory.braiding_naturality_right_assoc]
/-- The realization of the dual of a finite locally free sheaf maps to
the internal hom from the realization of the sheaf into the unit, by
adjunction from the evaluation pairing. -/
def realizationDualMap :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ M : FiniteLocallyFreeSheaf V,
      G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
          (FiniteLocallyFreeSheaf.dual M)) ⟶
        (ihom (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))).obj
          (𝟙_ (SheafOfModules.{max 1 v u w} W)) := by
  intro Q V W G M
  exact ((ihom.adjunction (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))).homEquiv
    _ _) ((β_ (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))
      (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
        (FiniteLocallyFreeSheaf.dual M)))).hom ≫ realizationEvPairing F site U M)

/-- The dual realization map is determined by evaluation: evaluating after it is the evaluation
pairing of the realization, with the two factors exchanged. -/
theorem realizationDualMap_ev :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ M : FiniteLocallyFreeSheaf V,
      G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M) ◁ realizationDualMap F site U M ≫
          (ihom.ev (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))).app
            (𝟙_ (SheafOfModules.{max 1 v u w} W)) =
        (β_ (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))
          (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
            (FiniteLocallyFreeSheaf.dual M)))).hom ≫ realizationEvPairing F site U M := by
  intro Q V W G M
  rw [← MonoidalClosed.uncurry_eq]
  exact MonoidalClosed.uncurry_curry _

/-- In a braided monoidal closed category, if two maps `D : B ⟶ A ⟶[C] I` and
`D' : B' ⟶ A' ⟶[C] I` have evaluation pairings `P : B ⊗ A ⟶ I` and `P' : B' ⊗ A' ⟶ I`
that are intertwined by `d : B' ⟶ B` and `g : A ⟶ A'`, then `D` and `D'` are intertwined
by `d` and `MonoidalClosed.pre g`. -/
theorem braidedClosed_pre_app_eq
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]
    [MonoidalClosed C] {A A' B B' I : C}
    (g : A ⟶ A') (d : B' ⟶ B)
    (D : B ⟶ A ⟶[C] I) (D' : B' ⟶ A' ⟶[C] I)
    (P : B ⊗ A ⟶ I) (P' : B' ⊗ A' ⟶ I)
    (hD : A ◁ D ≫ (ihom.ev A).app I = (β_ A B).hom ≫ P)
    (hD' : A' ◁ D' ≫ (ihom.ev A').app I = (β_ A' B').hom ≫ P')
    (h : d ▷ A ≫ P = B' ◁ g ≫ P') :
    d ≫ D = D' ≫ (MonoidalClosed.pre g).app I := by
  apply MonoidalClosed.uncurry_injective
  have L : MonoidalClosed.uncurry (d ≫ D) = (β_ A B').hom ≫ d ▷ A ≫ P := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, hD,
      BraidedCategory.braiding_naturality_right_assoc]
  have R : MonoidalClosed.uncurry (D' ≫ (MonoidalClosed.pre g).app I) =
      (β_ A B').hom ≫ B' ◁ g ≫ P' := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev g I, MonoidalCategory.whisker_exchange_assoc, hD',
      BraidedCategory.braiding_naturality_left_assoc]
  rw [L, R, h]

/-- The evaluation pairing of the realization is natural in the finite locally free
sheaf: moving the realization of the dual morphism across the pairing agrees with
moving the realization of the morphism across it. -/
theorem realizationEvPairing_naturality :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ {M M' : FiniteLocallyFreeSheaf V} (φ : M ⟶ M'),
      G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
          (FiniteLocallyFreeSheaf.dualFunctor.map φ.op)) ▷
          G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M) ≫
        realizationEvPairing F site U M =
      G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
          (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))) ◁
          G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map φ) ≫
        realizationEvPairing F site U M' := by
  intro Q V W G M M' φ
  have key : ∀ N : FiniteLocallyFreeSheaf V, realizationEvPairing F site U N =
      realizationTensorHom F site U
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op N)))
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj N) ≫
      G.map (realizationEvQC F U N) ≫
      (G.mapIso (realizationToQuasicoherentUnitIso F U)).hom ≫
      (realizationUnitIso F site U).hom := fun N => rfl
  have h1 := realizationTensorHom_naturality F site U
    ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
      (FiniteLocallyFreeSheaf.dualFunctor.map φ.op))
    (𝟙 ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M))
  have h2 := realizationTensorHom_naturality F site U
    (𝟙 ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))))
    ((FiniteLocallyFreeSheaf.toQuasicoherent V).map φ)
  have h3 : ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
        (FiniteLocallyFreeSheaf.dualFunctor.map φ.op) ⊗ₘ 𝟙 ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)) ≫
        realizationEvQC F U M =
      (𝟙 ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
          (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))) ⊗ₘ
        (FiniteLocallyFreeSheaf.toQuasicoherent V).map φ) ≫
        realizationEvQC F U M' := realizationEvQC_naturality F U φ
  rw [key M, key M',
    ← MonoidalCategory.tensorHom_id
      (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
        (FiniteLocallyFreeSheaf.dualFunctor.map φ.op)))
      (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)),
    ← CategoryTheory.Functor.map_id G ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M),
    ← MonoidalCategory.id_tensorHom
      (G.obj ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
        (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))))
      (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map φ)),
    ← CategoryTheory.Functor.map_id G ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
      (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))),
    ← Category.assoc _ (realizationTensorHom F site U
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op M)))
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)) _, h1,
    Category.assoc (realizationTensorHom F site U
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op M')))
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)) _ _,
    ← Category.assoc (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
        (FiniteLocallyFreeSheaf.dualFunctor.map φ.op) ⊗ₘ 𝟙
          ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)))
      (G.map (realizationEvQC F U M)) _,
    ← Functor.map_comp, h3, Functor.map_comp,
    Category.assoc (G.map (𝟙 ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj
        (FiniteLocallyFreeSheaf.dualFunctor.obj (op M'))) ⊗ₘ
        (FiniteLocallyFreeSheaf.toQuasicoherent V).map φ))
      (G.map (realizationEvQC F U M')) _,
    ← Category.assoc (realizationTensorHom F site U
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op M')))
        ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj M)) _ _, ← h2,
    Category.assoc _ _ _]

/-- The dual realization map is natural in the finite locally free sheaf:
precomposing with the realized dual map agrees with postcomposing with
precomposition by the realized map. -/
@[blueprint "realization_dual_map_natural"]
theorem realizationDualMap_naturality :
    let Q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let W := ringCatSheaf (site.structureSheafAsSmall.{v, u, w}.over U)
    let G := (flatSlice_vectorModuleRealizationBundle F site U).functor
    ∀ {M M' : FiniteLocallyFreeSheaf V} (φ : M ⟶ M'),
      G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
          (FiniteLocallyFreeSheaf.dualFunctor.map φ.op)) ≫
          realizationDualMap F site U M =
        realizationDualMap F site U M' ≫
          (MonoidalClosed.pre (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map φ))).app
            (𝟙_ (SheafOfModules.{max 1 v u w} W)) := by
  intro Q V W G M M' φ
  exact braidedClosed_pre_app_eq (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map φ))
    (G.map ((FiniteLocallyFreeSheaf.toQuasicoherent V).map
      (FiniteLocallyFreeSheaf.dualFunctor.map φ.op)))
    (realizationDualMap F site U M) (realizationDualMap F site U M')
    (realizationEvPairing F site U M) (realizationEvPairing F site U M')
    (realizationDualMap_ev F site U M) (realizationDualMap_ev F site U M')
    (realizationEvPairing_naturality F site U φ)

end

end HodgeAtoms.Stack
