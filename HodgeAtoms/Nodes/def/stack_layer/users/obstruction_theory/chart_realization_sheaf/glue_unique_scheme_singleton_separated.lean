module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FlatFamilyReflection

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Separatedness of the big presheaf of an arbitrary module along a single flat surjective
morphism of schemes over `Z`: two sections of the pullback of `N` to the target that have the
same restriction to the source are equal. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_singleton_separated"]
theorem chartRealization_glueUniqueSchemeSingletonSeparated {Z : Scheme.{u}} (N : Z.Modules)
    {T T' : Over Z} (f : T' ⟶ T) [Flat f.left] [Surjective f.left]
    (s₁ s₂ : (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat.{u}).obj (Opposite.op T))
    (h : (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat.{u}).map f.op s₁ =
      (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat.{u}).map f.op s₂) :
    s₁ = s₂ := by
  -- Transport sections along the identification of the big presheaf with homs from the unit.
  let φ₁ : (Scheme.Modules.pullback T.hom).obj (MonoidalCategoryStruct.tensorUnit Z.Modules) ⟶
      (Scheme.Modules.pullback T.hom).obj N :=
    (Scheme.Modules.bigPresheafCompForgetIso N).hom.app (Opposite.op T) s₁
  let φ₂ : (Scheme.Modules.pullback T.hom).obj (MonoidalCategoryStruct.tensorUnit Z.Modules) ⟶
      (Scheme.Modules.pullback T.hom).obj N :=
    (Scheme.Modules.bigPresheafCompForgetIso N).hom.app (Opposite.op T) s₂
  -- The common restriction says the pullbacks of φ₁ and φ₂ along f.left agree.
  have hpullHom :
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
        φ₁ f.left T'.hom T'.hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
        φ₂ f.left T'.hom T'.hom := by
    have hrest : Scheme.Modules.bigSectionsRestrict N f s₁ =
        Scheme.Modules.bigSectionsRestrict N f s₂ :=
      (Scheme.Modules.bigPresheaf_presheaf_comp_forget_map_apply N f s₁).symm.trans
        (h.trans (Scheme.Modules.bigPresheaf_presheaf_comp_forget_map_apply N f s₂))
    have hEquiv :
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
          (Scheme.Modules.bigSectionsEquiv N T s₁) f.left T'.hom T'.hom =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
          (Scheme.Modules.bigSectionsEquiv N T s₂) f.left T'.hom T'.hom :=
      (Scheme.Modules.bigSectionsEquiv_bigSectionsRestrict N f s₁).symm.trans
        ((congrArg (Scheme.Modules.bigSectionsEquiv N T') hrest).trans
          (Scheme.Modules.bigSectionsEquiv_bigSectionsRestrict N f s₂))
    have hφ1 : Scheme.Modules.bigSectionsEquiv N T s₁ = φ₁ :=
      (Scheme.Modules.bigPresheafCompForgetIso_hom_app N T s₁).symm
    have hφ2 : Scheme.Modules.bigSectionsEquiv N T s₂ = φ₂ :=
      (Scheme.Modules.bigPresheafCompForgetIso_hom_app N T s₂).symm
    exact (congrArg (fun ψ =>
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
          ψ f.left T'.hom T'.hom) hφ1).symm.trans
      (hEquiv.trans (congrArg (fun ψ =>
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
          ψ f.left T'.hom T'.hom) hφ2))
  have hcomp :
      (Scheme.Modules.pullbackCongr (Over.w f)).inv.app
          (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
        (Scheme.Modules.pullbackComp f.left T.hom).inv.app
          (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
        (Scheme.Modules.pullback f.left).map φ₁ ≫
        (Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
        (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N =
      (Scheme.Modules.pullbackCongr (Over.w f)).inv.app
          (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
        (Scheme.Modules.pullbackComp f.left T.hom).inv.app
          (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
        (Scheme.Modules.pullback f.left).map φ₂ ≫
        (Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
        (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N := by
    rw [← TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom,
      ← TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom]
    exact hpullHom
  have hmap : (Scheme.Modules.pullback f.left).map φ₁ =
      (Scheme.Modules.pullback f.left).map φ₂ := by
    let L := (Scheme.Modules.pullbackCongr (Over.w f)).inv.app
        (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
      (Scheme.Modules.pullbackComp f.left T.hom).inv.app
        (MonoidalCategoryStruct.tensorUnit Z.Modules)
    let R := (Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N
    have hLR : L ≫ (Scheme.Modules.pullback f.left).map φ₁ ≫ R =
        L ≫ (Scheme.Modules.pullback f.left).map φ₂ ≫ R := by
      simpa only [L, R, Category.assoc] using hcomp
    exact (cancel_mono R).mp ((cancel_epi L).mp hLR)
  have hpull : (Scheme.Modules.pullback f.left).map (φ₁ - φ₂) = 0 := by
    rw [CategoryTheory.Functor.map_sub, hmap, sub_self]
  -- The kernel inclusion of φ₁ - φ₂ pulls back to an isomorphism along the one flat
  -- surjection f.left, so it is an isomorphism.
  have hiso : IsIso (Limits.kernel.ι (φ₁ - φ₂)) := by
    have : ∀ i : Unit, Flat ((fun _ : Unit => f.left) i) := fun _ => inferInstance
    refine Stacks.Descent.isIso_of_forall_isIso_pullback (fun _ : Unit => f.left) ?_
      (Limits.kernel.ι (φ₁ - φ₂)) ?_
    · intro s
      obtain ⟨x, hx⟩ := f.left.surjective s
      exact ⟨(), x, hx⟩
    · intro _
      have : Limits.PreservesFiniteLimits (Scheme.Modules.pullback f.left) :=
        Stacks.AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat f.left
      have e := Limits.PreservesKernel.iso_inv_ι (Scheme.Modules.pullback f.left) (φ₁ - φ₂)
      have key : IsIso (Limits.kernel.ι
          ((Scheme.Modules.pullback f.left).map (φ₁ - φ₂))) := by
        have ekey : Limits.kernel.ι ((Scheme.Modules.pullback f.left).map (φ₁ - φ₂)) =
            (Limits.kernelIsoOfEq hpull).hom ≫ Limits.kernel.ι (0 : _ ⟶ _) :=
          (Limits.kernelIsoOfEq_hom_comp_ι hpull).symm
        rw [ekey]
        infer_instance
      have := key
      have hmapι : (Scheme.Modules.pullback f.left).map (Limits.kernel.ι (φ₁ - φ₂)) =
          (Limits.PreservesKernel.iso (Scheme.Modules.pullback f.left) (φ₁ - φ₂)).hom ≫
            Limits.kernel.ι ((Scheme.Modules.pullback f.left).map (φ₁ - φ₂)) := by
        rw [← e]; simp
      rw [hmapι]
      infer_instance
  have hδ0 : φ₁ - φ₂ = 0 := by
    have := hiso
    refine (cancel_epi (Limits.kernel.ι (φ₁ - φ₂))).mp ?_
    rw [Limits.kernel.condition, Limits.comp_zero]
  have hφ : φ₁ = φ₂ := sub_eq_zero.mp hδ0
  exact (Scheme.Modules.bigSectionsEquiv N T).injective
    ((Scheme.Modules.bigPresheafCompForgetIso_hom_app N T s₁).symm.trans
      (hφ.trans (Scheme.Modules.bigPresheafCompForgetIso_hom_app N T s₂)))

end HodgeAtoms.Stack
