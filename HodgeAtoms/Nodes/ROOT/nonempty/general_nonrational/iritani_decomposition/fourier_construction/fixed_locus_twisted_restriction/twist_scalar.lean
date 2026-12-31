module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory Scheme.Modules Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

theorem bigJFixed_pull_scalar {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (L : StackFiniteLocallyFreeModule B) {z : A.toSchPseudofunctor.CoGrothendieck}
    (a : z ⟶ z) (ha : a.base = 𝟙 z.base) (r : Γ(z.base, ⊤))
    (h : bigJFixed_scalar_action L ((Pseudofunctor.CoGrothendieck.map p).map a) ha r) :
    bigJFixed_scalar_action (stackFiniteLocallyFree_pullback p L) a ha r := by
  obtain ⟨b, f⟩ := a
  change b = 𝟙 _ at ha
  subst b
  unfold bigJFixed_scalar_action at *
  rw [bigJFixed_transition_id] at h ⊢
  have hh := bigJFixed_transition_hom (stackFiniteLocallyFree_pullback p L)
    (show z ⟶ z from ⟨𝟙 _, f⟩) (𝟙 _) rfl
  rw [stackFiniteLocallyFree_trans_pullback] at hh
  refine (cancel_epi ((pullbackCongr (rfl : 𝟙 z.base = 𝟙 z.base)).hom.app
    ((stackFiniteLocallyFree_pullback p L).pullback z).obj)).mp (hh.trans ?_)
  refine (bigJFixed_transition_hom L ((Pseudofunctor.CoGrothendieck.map p).map
    (show z ⟶ z from ⟨𝟙 _, f⟩)) (𝟙 _) rfl).symm.trans ?_
  rw [h]
  rfl

theorem bigJFixed_twist_scalar {A : StackInGroupoids.{u}}
    (L N : StackFiniteLocallyFreeModule A) {z : A.toSchPseudofunctor.CoGrothendieck}
    (a : z ⟶ z) (ha : a.base = 𝟙 z.base) (r : Γ(z.base, ⊤))
    (h : bigJFixed_scalar_action L a ha 1) (k : bigJFixed_scalar_action N a ha r) :
    bigJFixed_scalar_action (stackFiniteLocallyFree_tensor L N) a ha r := by
  have whisk {X : Scheme.{u}} (M N : X.Modules) (r : Γ(X, ⊤)) :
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
  obtain ⟨b, f⟩ := a
  change b = 𝟙 _ at ha
  subst b
  let a : z ⟶ z := ⟨𝟙 _, f⟩
  have raw (K : StackFiniteLocallyFreeModule A) (s : Γ(z.base, ⊤)) :
      bigJFixed_scalar_action K a rfl s ↔
      (stackFiniteLocallyFree_trans K a).hom.hom =
        (stackFiniteLocallyFree_trans K (𝟙 z)).hom.hom ≫ globalSectionsSmul (K.pullback z).obj s := by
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
  apply (raw _ _).mpr
  have hL := (raw L _).mp h
  have hN := (raw N _).mp k
  rw [globalSectionsSmul_one, Category.comp_id] at hL
  rw [stackFiniteLocallyFree_trans_tensor, stackFiniteLocallyFree_trans_tensor]
  let c := (stackProjectiveBundlePullbackTensorIso (𝟙 z.base) (L.pullback z) (N.pullback z)).hom.hom
  change c ≫ ((stackFiniteLocallyFree_trans L a).hom.hom ⊗ₘ
    (stackFiniteLocallyFree_trans N a).hom.hom) =
    (c ≫ ((stackFiniteLocallyFree_trans L (𝟙 z)).hom.hom ⊗ₘ
      (stackFiniteLocallyFree_trans N (𝟙 z)).hom.hom)) ≫
      globalSectionsSmul ((L.pullback z).obj ⊗ (N.pullback z).obj) r
  rw [hL, hN, Category.assoc, ← whisk, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

end HodgeAtoms
