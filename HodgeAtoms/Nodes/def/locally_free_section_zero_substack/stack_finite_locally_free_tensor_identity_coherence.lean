module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The identity cocycle law for the scheme-level transition isomorphisms of the tensor product
of two Cartesian finite locally free modules on a stack. -/
@[blueprint "stack_finite_locally_free_tensor_identity_coherence"]
theorem stackFiniteLocallyFree_tensor_identity_coherence {Z : StackInGroupoids.{u}}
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
    ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      trans (𝟙 y) =
        (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y ⊗ N.pullback y) := by
  -- The identity law for a single Cartesian finite locally free module (the same argument as
  -- the identity comparison of `stackFiniteLocallyFree_trans` used in
  -- `stackFiniteLocallyFree_dual_trans_id`).
  have key : ∀ (P : StackFiniteLocallyFreeModule Z)
      (x : Z.toSchPseudofunctor.CoGrothendieck),
      stackFiniteLocallyFree_trans P (𝟙 x) =
        (FiniteLocallyFreeSheaf.pullbackId x.base).app (P.pullback x) := by
    intro P x
    apply Iso.ext
    apply (Scheme.Modules.isFiniteLocallyFree x.base).ι.map_injective
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    let V' : x.base.Opens := V.unop
    apply ModuleCat.hom_ext
    ext s
    let t : Γ((Scheme.Modules.pullback (𝟙 x.base)).obj (P.pullback x).obj, V') :=
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 x.base) (P.pullback x))).app V' s
    change (stackFiniteLocallyFree_transApp P (𝟙 x) V').hom t =
      (((FiniteLocallyFreeSheaf.pullbackId x.base).hom.app (P.pullback x)).hom).app V' s
    rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
    change (stackFiniteLocallyFree_transApp P (𝟙 x) V').hom t =
      ((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj).app V' t
    let βV := V'.ι.pullbackSectionsLE (P.pullback x).obj V' ⊤ (by simp)
    have hβV : Function.Bijective βV :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι (P.pullback x).obj V' ⊤ rfl
    apply hβV.1
    let y_V : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨V'.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V'.ι))).toFunctor.obj x.fiber⟩
    let j_V : y_V ⟶ x := ⟨V'.ι, 𝟙 _⟩
    have hLHS :
        βV ((stackFiniteLocallyFree_transApp P (𝟙 x) V').hom t) =
          ((P.pullbackIso x).hom.app (op (Over.mk j_V)))
            (((P.pullbackIso x).inv.app (op (Over.mk (j_V ≫ 𝟙 x))))
              (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t)) := by
      change βV ((Equiv.ofBijective βV hβV).symm _) = _
      exact (Equiv.ofBijective βV hβV).apply_symm_apply _
    rw [hLHS]
    let e_ov : Over.mk j_V ⟶ Over.mk (j_V ≫ 𝟙 x) := Over.homMk (𝟙 y_V) (by simp)
    have hnat := congrArg (fun φ => φ.hom (((P.pullbackIso x).inv.app (op (Over.mk (j_V ≫ 𝟙 x))))
      (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t)))
      ((P.pullbackIso x).hom.naturality e_ov.op)
    have hcancel := congrArg (fun η => (η.app (op (Over.mk (j_V ≫ 𝟙 x)))).hom
      (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t))
      (P.pullbackIso x).inv_hom_id
    have hLHS2 :
        ((P.pullbackIso x).hom.app (op (Over.mk j_V)))
            (((P.pullbackIso x).inv.app (op (Over.mk (j_V ≫ 𝟙 x))))
              (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t)) =
          Scheme.Modules.bigSectionsRestrict (P.pullback x).obj
            (Over.homMk (𝟙 V'.toScheme) (by simp) :
              Over.mk V'.ι ⟶ Over.mk (V'.ι ≫ 𝟙 x.base))
            (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t) := by
      have hmapid : ((PresheafOfModules.pushforward₀ (Over.forget x)
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj).obj
          P.carrier.val).map e_ov.op = 𝟙 _ := by
        change P.carrier.val.map (𝟙 (op y_V)) = 𝟙 _
        exact P.carrier.val.map_id (op y_V)
      have hnat' : ((P.pullbackIso x).hom.app (op (Over.mk j_V)))
            (((P.pullbackIso x).inv.app (op (Over.mk (j_V ≫ 𝟙 x))))
              (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t)) =
          Scheme.Modules.bigSectionsRestrict (P.pullback x).obj
            (Over.homMk (𝟙 V'.toScheme) (by simp) :
              Over.mk V'.ι ⟶ Over.mk (V'.ι ≫ 𝟙 x.base))
            (((P.pullbackIso x).hom.app (op (Over.mk (j_V ≫ 𝟙 x))))
              (((P.pullbackIso x).inv.app (op (Over.mk (j_V ≫ 𝟙 x))))
                (Scheme.Modules.bigSectionsRestrictLE (P.pullback x).obj V'.ι rfl V' ⊤ (by simp) t))) := by
        rw [hmapid] at hnat
        exact hnat
      exact hnat'.trans (congrArg _ hcancel)
    rw [hLHS2, Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE,
      Scheme.Modules.bigSectionsRestrictLE_comp]
    refine (Scheme.Modules.bigSectionsRestrictLE_congr (P.pullback x).obj
      (b' := V'.ι) (Category.id_comp _) _ V' ⊤ (by simp) t).trans ?_
    rw [Scheme.Modules.bigSectionsRestrictLE_apply, Scheme.Modules.pullbackComp_id_hom]
    exact Scheme.Hom.pullbackSectionsLE_naturality V'.ι _ V' ⊤ (by simp)
      ((Scheme.Modules.pullbackId x.base).hom.app (P.pullback x).obj) t
  have hT : ∀ {T : Scheme.{u}} (A B : FiniteLocallyFreeSheaf T),
      ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) (A ⊗ B)) ≪≫
          (Scheme.Modules.pullback (𝟙 T)).mapIso
            (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).symm ≪≫
          asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (𝟙 T)) A.obj B.obj) ≪≫
          MonoidalCategory.tensorIso
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) A).symm)
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) B).symm) ≪≫
          Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
            ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj A)
            ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj B) :
            (((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj (A ⊗ B)).obj ≅
              (((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj A) ⊗
                ((FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj B)).obj)) ≪≫
        MonoidalCategory.tensorIso ((FiniteLocallyFreeSheaf.pullbackId T).app A)
          ((FiniteLocallyFreeSheaf.pullbackId T).app B) =
      (FiniteLocallyFreeSheaf.pullbackId T).app (A ⊗ B) := by
    intro T A B
    apply Iso.ext
    apply ObjectProperty.hom_ext
    simp only [CategoryTheory.Iso.trans_hom, ObjectProperty.isoMk_hom,
      ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, CategoryTheory.Iso.app_hom,
      Functor.mapIso_hom, CategoryTheory.Iso.symm_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      ObjectProperty.ι_μ, ObjectProperty.ι_δ,
      MonoidalCategory.tensorIso_hom, asIso_hom, eqToIso.hom, Category.assoc]
    -- Strip the outer `.hom` of the tensor of the two identity comparisons
    -- (full-subcategory tensor of homs is `homMk` of the module-level tensor).
    have hstrip : ∀ {X Y X' Y' : FiniteLocallyFreeSheaf T} (f : X ⟶ Y) (g : X' ⟶ Y'),
        (MonoidalCategory.tensorHom f g).hom = f.hom ⊗ₘ g.hom := fun _ _ => rfl
    rw [hstrip]
    simp only [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
    -- `map (𝟙 _)` is `𝟙 _` (the identity instance differs; use `erw`).
    erw [CategoryTheory.Functor.map_id]
    -- Fuse the two `eqToHom ≫ hom` tensor factors into one, then cancel identities.
    simp only [← Category.assoc, Category.id_comp,
      ← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    erw [Category.id_comp]
    simp only [← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [Scheme.Modules.pullback_id_δ]
    rfl
  intro pbTensor trans y
  change pbTensor (𝟙 y.base) (M.pullback y) (N.pullback y) ≪≫
      MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M (𝟙 y))
        (stackFiniteLocallyFree_trans N (𝟙 y)) =
    (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y ⊗ N.pullback y)
  rw [key M y, key N y]
  exact hT (M.pullback y) (N.pullback y)

end HodgeAtoms.Stack
