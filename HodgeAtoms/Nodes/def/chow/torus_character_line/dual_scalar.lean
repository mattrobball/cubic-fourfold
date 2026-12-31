module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_tensor_carrier
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.dual_biprod
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

/-! # The scalar action of vertical arrows on a dual bundle -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory Scheme.Modules Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Tensoring multiplication by a global function on the second factor with the first factor is
multiplication by that function on the tensor product. -/
theorem whiskerLeft_smul_globalSection {X : Scheme.{u}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    M ◁ globalSectionsSmul N r = globalSectionsSmul (M ⊗ N) r := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  have hnat := (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget X.ringCatSheaf) (𝟙 M)
    (globalSectionsSmul N r)).symm
  rw [id_tensorHom] at hnat
  refine hnat.trans ?_
  refine PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  have hsm : ∀ (K : X.Modules) (t : Γ(X, ⊤)) (z : K.val.obj U),
      ((SheafOfModules.forget _).map (globalSectionsSmul K t)).app U z =
        X.presheaf.map (TopologicalSpace.Opens.leTop U.unop).op t • z := by
    intro K t z
    exact congrArg (fun (φ : Γ(K, U.unop) ⟶ Γ(K, U.unop)) => φ z)
      (globalSectionsSmul_app K t U.unop)
  change (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U
      (x ⊗ₜ ((SheafOfModules.forget _).map (globalSectionsSmul N r)).app U y) =
    ((SheafOfModules.forget _).map (globalSectionsSmul (M ⊗ N) r)).app U
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ y))
  let s : X.sheaf.obj.obj U := (X.presheaf.map (TopologicalSpace.Opens.leTop U.unop).op) r
  rw [hsm N r y, hsm (M ⊗ N) r _]
  change (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ (s • y)) =
    s • (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ y)
  rw [TensorProduct.tmul_smul,
    map_smul ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U).hom]

/-- Tensoring multiplication by a global function on the first factor with the second factor is
multiplication by that function on the tensor product. -/
theorem whiskerRight_smul_globalSection {X : Scheme.{u}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    globalSectionsSmul M r ▷ N = globalSectionsSmul (M ⊗ N) r := by
  apply (cancel_mono (β_ M N).hom).mp
  rw [BraidedCategory.braiding_naturality_left, whiskerLeft_smul_globalSection,
    globalSectionsSmul_naturality]

/-- The dual of multiplication by a global function on a sheaf of modules is multiplication by
that function on the dual. -/
theorem dual_smul_globalSection {X : Scheme.{u}} (M : X.Modules) (r : Γ(X, ⊤)) :
    (MonoidalClosed.pre (globalSectionsSmul M r)).app (𝟙_ X.Modules) =
      globalSectionsSmul ((ihom M).obj (𝟙_ X.Modules)) r := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
    MonoidalClosed.id_tensor_pre_app_comp_ev]
  exact (congrArg (· ≫ (ihom.ev M).app (𝟙_ X.Modules))
    ((whiskerRight_smul_globalSection M ((ihom M).obj (𝟙_ X.Modules)) r).trans
      (whiskerLeft_smul_globalSection M ((ihom M).obj (𝟙_ X.Modules)) r).symm))

/-- If two isomorphisms from `P` to `E` differ by multiplication by a unit `r`, then the inverses
of their duals differ by multiplication by the inverse of `r`. -/
theorem dualIso_symm_smul {X : Scheme.{u}} {P E Q : FiniteLocallyFreeSheaf X} (c : Q ≅ P.dual)
    (τ τ₀ : P ≅ E) (r : Γ(X, ⊤)ˣ)
    (h : τ.hom.hom = τ₀.hom.hom ≫ globalSectionsSmul E.obj r.val) :
    (c ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso τ.op).symm).hom.hom =
      (c ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso τ₀.op).symm).hom.hom ≫
        globalSectionsSmul E.dual.obj (r⁻¹).val := by
  let s : E ⟶ E := ObjectProperty.homMk (globalSectionsSmul E.obj (r⁻¹).val)
  have hr : globalSectionsSmul E.obj r.val ≫ globalSectionsSmul E.obj (r⁻¹).val = 𝟙 _ := by
    rw [← globalSectionsSmul_mul, Units.inv_mul, globalSectionsSmul_one]
  have hτ : τ.inv = s ≫ τ₀.inv := by
    apply (cancel_epi τ.hom).mp
    rw [τ.hom_inv_id]
    apply ObjectProperty.hom_ext
    have h₀ := congrArg (fun f => f.hom) τ₀.hom_inv_id
    simp only [ObjectProperty.FullSubcategory.comp_hom] at h₀ ⊢
    rw [h, Category.assoc, ← Category.assoc (globalSectionsSmul E.obj r.val)]
    refine h₀.symm.trans (congrArg (τ₀.hom.hom ≫ ·) ?_)
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ τ₀.inv.hom) hr.symm)
  have hd : (FiniteLocallyFreeSheaf.dualFunctor.map s.op).hom =
      globalSectionsSmul E.dual.obj (r⁻¹).val :=
    (congrArg (fun f => f.hom) (homMk_pre_eq_dualFunctor_map s).symm).trans
      (dual_smul_globalSection E.obj (r⁻¹).val)
  have hm : FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op =
      FiniteLocallyFreeSheaf.dualFunctor.map τ₀.inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map s.op := by
    rw [hτ, op_comp, Functor.map_comp]
  change (c.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op).hom =
    (c.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map τ₀.inv.op).hom ≫ _
  rw [hm, ← hd]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

/-- An arrow over the identity acts by `s` on a bundle exactly when its transition isomorphism is
that of the identity arrow followed by multiplication by `s`. -/
theorem bigJFixed_scalar_action_iff_trans {A : StackInGroupoids.{u}}
    (K : StackFiniteLocallyFreeModule A) {z : A.toSchPseudofunctor.CoGrothendieck}
    (f : z.fiber ⟶ (A.toSchPseudofunctor.map (𝟙 z.base).op.toLoc).toFunctor.obj z.fiber)
    (s : Γ(z.base, ⊤)) :
    bigJFixed_scalar_action K (⟨𝟙 _, f⟩ : z ⟶ z) rfl s ↔
      (stackFiniteLocallyFree_trans K (⟨𝟙 _, f⟩ : z ⟶ z)).hom.hom =
        (stackFiniteLocallyFree_trans K (𝟙 z)).hom.hom ≫ globalSectionsSmul (K.pullback z).obj s := by
  let a : z ⟶ z := ⟨𝟙 _, f⟩
  change bigJFixed_scalar_action K a rfl s ↔ (stackFiniteLocallyFree_trans K a).hom.hom = _
  rw [← cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 z.base) (K.pullback z)).symm),
    ← Category.assoc]
  unfold bigJFixed_scalar_action
  rw [← bigJFixed_transition_hom K a _ rfl, ← bigJFixed_transition_hom K (𝟙 z) _ rfl]
  have hc : pullbackCongr (rfl : 𝟙 z.base = 𝟙 z.base) = Iso.refl _ := by
    apply Iso.ext
    simp [pullbackCongr]
  change _ ↔ (pullbackCongr (rfl : 𝟙 z.base = 𝟙 z.base)).hom.app _ ≫ _ =
    ((pullbackCongr (rfl : 𝟙 z.base = 𝟙 z.base)).hom.app _ ≫ _) ≫ _
  rw [hc, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.id_comp]
  rfl

end HodgeAtoms
