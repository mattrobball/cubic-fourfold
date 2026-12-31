module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat_hom

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pullback compatibility of `finiteLocallyFree_dualTensorIso`: dualizing the pullback
tensor comparison and then the dual-of-tensor comparison equals pulling back the
dual-of-tensor comparison and then the pullback tensor comparisons of the duals. -/
theorem finiteLocallyFree_dualTensorIso_pullback {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E₁ E₂ : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).symm ≪≫
        finiteLocallyFree_dualTensorIso ((FiniteLocallyFreeSheaf.pullback g).obj E₁)
          ((FiniteLocallyFreeSheaf.pullback g).obj E₂) =
      (FiniteLocallyFreeSheaf.pullback g).mapIso (finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual ≪≫
        (FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ⊗ᵢ
          FiniteLocallyFreeSheaf.pullbackDualIso g E₂) := by
  set_option backward.isDefEq.respectTransparency false in
  (
    apply Iso.ext
    apply ObjectProperty.hom_ext
    have hN := finiteLocallyFree_dualTensorIso_naturality g E₁ E₂
    have hX := stackProjectiveBundlePullbackTensorIso_symm g E₁ E₂
    dsimp only at hN
    rw [← hX] at hN
    change (Scheme.Modules.pullback g).map
          ((finiteLocallyFree_dualTensorIso E₁ E₂).hom.hom ≫
            (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
              E₁.dual E₂.dual).inv) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E₁.dual.obj E₂.dual.obj ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E₁.dual).symm ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso g E₁).hom.hom) ⊗ₘ
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E₂.dual).symm ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso g E₂).hom.hom)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (E₁ ⊗ E₂).dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂)).hom.hom ≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).symm.hom).hom ≫
          (finiteLocallyFree_dualTensorIso ((FiniteLocallyFreeSheaf.pullback g).obj E₁)
            ((FiniteLocallyFreeSheaf.pullback g).obj E₂)).hom.hom ≫
          (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
            ((FiniteLocallyFreeSheaf.pullback g).obj E₁).dual
            ((FiniteLocallyFreeSheaf.pullback g).obj E₂).dual).inv at hN
    simp only [Functor.Monoidal.μIso_inv, ObjectProperty.ι_δ] at hN
    have hcancel : ∀ {X Y Z : T'.Modules} (h : X = Y) (f : Y ⟶ Z),
        eqToHom h.symm ≫ eqToHom h ≫ f = f := by
      rintro X Y Z h f
      cases h
      simp
    apply (cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g (E₁ ⊗ E₂).dual).symm)).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_inv,
      CategoryTheory.ObjectProperty.FullSubcategory.comp_hom, MonoidalCategory.tensorIso_hom,
      ObjectProperty.tensorHom_def, ObjectProperty.homMk_hom, ObjectProperty.ι_δ,
      ObjectProperty.ι_μ, ObjectProperty.ι_obj,
      Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.dualFunctor_map_hom, stackProjectiveBundlePullbackTensorIso_hom_hom,
      MonoidalCategory.tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, Category.assoc,
      eqToHom_trans,
      eqToHom_refl, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      hcancel] at hN ⊢
    rw [← hN])

/-- The pullback square for the dual-of-tensor comparison as an equation of isomorphisms
of finite locally free sheaves: given isomorphisms `τ : E ≅ E₁ ⊗ E₂` on `T` and
`τ' : E' ≅ E₁' ⊗ E₂'` on `T'` and pullback comparisons `d, d₁, d₂` compatible with them,
the induced isomorphisms `E^∨ ≅ E₁^∨ ⊗ E₂^∨` and `E'^∨ ≅ E₁'^∨ ⊗ E₂'^∨` commute with the
dual pullback comparisons. -/
theorem dualTensorIso_pullback_square_flf {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E E₁ E₂ : FiniteLocallyFreeSheaf T} {E' E₁' E₂' : FiniteLocallyFreeSheaf T'}
    (τ : E ≅ E₁ ⊗ E₂) (τ' : E' ≅ E₁' ⊗ E₂')
    (d : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E₁ ≅ E₁')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj E₂ ≅ E₂')
    (hτ : d ≪≫ τ' = (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
      stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)) :
    FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso τ'.op).symm ≪≫
        finiteLocallyFree_dualTensorIso E₁' E₂' =
      (FiniteLocallyFreeSheaf.pullback g).mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso τ.op).symm ≪≫
            finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual ≪≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm) ⊗ᵢ
          (FiniteLocallyFreeSheaf.pullbackDualIso g E₂ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm)) := by
  obtain rfl : τ' = d.symm ≪≫ (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
      stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂) := by
    rw [← hτ, Iso.symm_self_id_assoc]
  have h2b : ∀ {Z : FiniteLocallyFreeSheaf T'}
      (h : ((FiniteLocallyFreeSheaf.pullback g).obj E₁).dual ⊗
        ((FiniteLocallyFreeSheaf.pullback g).obj E₂).dual ⟶ Z),
      (FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map
              (stackProjectiveBundlePullbackTensorIso g E₁ E₂).inv.op ≫
            ((finiteLocallyFree_dualTensorIso ((FiniteLocallyFreeSheaf.pullback g).obj E₁)
              ((FiniteLocallyFreeSheaf.pullback g).obj E₂)).hom ≫ h)) =
        ((FiniteLocallyFreeSheaf.pullback g).mapIso
            (finiteLocallyFree_dualTensorIso E₁ E₂)).hom ≫
          ((stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual).hom ≫
            ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ⊗ᵢ
              FiniteLocallyFreeSheaf.pullbackDualIso g E₂).hom ≫ h)) := by
    intro Z h
    have h2 := congrArg (· ≫ h)
      (congrArg Iso.hom (finiteLocallyFree_dualTensorIso_pullback g E₁ E₂))
    simp only [Iso.trans_hom, Category.assoc] at h2
    exact h2
  ext1
  have hP : (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback g).map τ.inv).op =
      (FiniteLocallyFreeSheaf.pullback g).map
          (FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂)).hom :=
    (FiniteLocallyFreeSheaf.pullbackDualIso_naturality g τ.inv).symm
  have hH : FiniteLocallyFreeSheaf.dualFunctor.map (d₁.inv ⊗ₘ d₂.inv).op ≫
        (finiteLocallyFree_dualTensorIso E₁' E₂').hom =
      (finiteLocallyFree_dualTensorIso (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₁)))
        (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₂)))).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op ⊗ₘ
          FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op) :=
    finiteLocallyFree_dualTensorIso_naturality_hom d₁.inv d₂.inv
  have hΦ : (FiniteLocallyFreeSheaf.dualFunctor.mapIso
        (d.symm ≪≫ (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
          stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)).op).symm.hom =
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback g).mapIso τ).inv).op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).symm.hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (d₁.inv ⊗ₘ d₂.inv).op := by
    simp only [Iso.op_trans, Functor.mapIso_trans, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom,
      Iso.op_inv, MonoidalCategory.tensorIso_inv, Category.assoc]
  have hFLF : (FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (d.symm ≪≫ (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
            stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)).op).symm.hom ≫
        (finiteLocallyFree_dualTensorIso E₁' E₂').hom =
      (FiniteLocallyFreeSheaf.pullback g).map
          (FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso g (E₁ ⊗ E₂)).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).symm.hom ≫
        (finiteLocallyFree_dualTensorIso (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₁)))
          (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₂)))).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op ⊗ₘ
          FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op) := by
    rw [hΦ]
    simp only [Iso.symm_hom]
    rw [Category.assoc (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback g).mapIso τ).inv).op ≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).inv ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (d₁.inv ⊗ₘ d₂.inv).op)
        (finiteLocallyFree_dualTensorIso E₁' E₂').hom,
      Category.assoc (FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback g).mapIso τ).inv).op)
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).inv ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (d₁.inv ⊗ₘ d₂.inv).op)
        (finiteLocallyFree_dualTensorIso E₁' E₂').hom,
      Category.assoc (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (stackProjectiveBundlePullbackTensorIso g E₁ E₂).op).inv
        (FiniteLocallyFreeSheaf.dualFunctor.map (d₁.inv ⊗ₘ d₂.inv).op)
        (finiteLocallyFree_dualTensorIso E₁' E₂').hom]
    refine (congrArg _ (Iso.inv_hom_id_assoc _ _)).trans ?_
    simp only [Functor.mapIso_inv, Iso.op_inv, MonoidalCategory.tensorIso_inv]
    rw [hH]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackProjectiveBundlePullbackTensorIso g E₁ E₂).inv.op ≫
        (finiteLocallyFree_dualTensorIso (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₁)))
          (unop (op ((FiniteLocallyFreeSheaf.pullback g).obj E₂)))).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op ⊗ₘ
          FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op))) hP).trans ?_
    exact Category.assoc _ _ _
  have hRHS : ((FiniteLocallyFreeSheaf.pullback g).mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso τ.op).symm ≪≫
            finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual ≪≫
        ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm) ⊗ᵢ
          (FiniteLocallyFreeSheaf.pullbackDualIso g E₂ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm))).hom =
      (FiniteLocallyFreeSheaf.pullback g).map
            (FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op) ≫
          ((FiniteLocallyFreeSheaf.pullback g).mapIso
              (finiteLocallyFree_dualTensorIso E₁ E₂)).hom ≫
            (stackProjectiveBundlePullbackTensorIso g E₁.dual E₂.dual).hom ≫
            ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁).hom ⊗ₘ
                (FiniteLocallyFreeSheaf.pullbackDualIso g E₂).hom) ≫
              (FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op ⊗ₘ
                FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op) := by
    simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv,
      Functor.map_comp, MonoidalCategory.tensorIso_hom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    rw [show ((FiniteLocallyFreeSheaf.dualFunctor.mapIso τ.op).symm ≪≫
          finiteLocallyFree_dualTensorIso E₁ E₂).hom =
        FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op ≫
          (finiteLocallyFree_dualTensorIso E₁ E₂).hom from rfl,
      CategoryTheory.Functor.map_comp (FiniteLocallyFreeSheaf.pullback g)
        (FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op)
        (finiteLocallyFree_dualTensorIso E₁ E₂).hom,
      show ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm).hom ⊗ₘ
          (FiniteLocallyFreeSheaf.pullbackDualIso g E₂ ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm).hom) =
        ((FiniteLocallyFreeSheaf.pullbackDualIso g E₁).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op) ⊗ₘ
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E₂).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op) from rfl,
      (MonoidalCategory.tensorHom_comp_tensorHom (FiniteLocallyFreeSheaf.pullbackDualIso g E₁).hom
        (FiniteLocallyFreeSheaf.pullbackDualIso g E₂).hom
        (FiniteLocallyFreeSheaf.dualFunctor.map d₁.inv.op)
        (FiniteLocallyFreeSheaf.dualFunctor.map d₂.inv.op)).symm]
    simp only [Category.assoc]
    rfl
  rw [hRHS]
  exact hFLF.trans (congrArg (fun x => (FiniteLocallyFreeSheaf.pullback g).map
    (FiniteLocallyFreeSheaf.dualFunctor.map τ.inv.op) ≫ x) (h2b _))

/-- Pullback square for the dual-of-tensor comparison: given isomorphisms
`τ : E ≅ E₁ ⊗ E₂` on `T` and `τ' : E' ≅ E₁' ⊗ E₂'` on `T'` and pullback comparisons
`d, d₁, d₂` compatible with them, the induced module isomorphisms
`E^∨ ≅ E₁^∨ ⊗ E₂^∨` and `E'^∨ ≅ E₁'^∨ ⊗ E₂'^∨` commute with the dual pullback comparisons. -/
theorem dualTensorIso_pullback_square {T' T : Scheme.{u}} (g : T' ⟶ T)
    {E E₁ E₂ : FiniteLocallyFreeSheaf T} {E' E₁' E₂' : FiniteLocallyFreeSheaf T'}
    (τ : E ≅ E₁ ⊗ E₂) (τ' : E' ≅ E₁' ⊗ E₂')
    (d : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    (d₁ : (FiniteLocallyFreeSheaf.pullback g).obj E₁ ≅ E₁')
    (d₂ : (FiniteLocallyFreeSheaf.pullback g).obj E₂ ≅ E₂')
    (hτ : d ≪≫ τ' = (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
      stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)) :
    ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso d.op).symm)).hom ≫
      ((Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso τ'.op).symm ≪≫
            finiteLocallyFree_dualTensorIso E₁' E₂') ≪≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
          E₁'.dual E₂'.dual).symm).hom =
    (Scheme.Modules.pullback g).map
        ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso τ.op).symm ≪≫
            finiteLocallyFree_dualTensorIso E₁ E₂) ≪≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι
          E₁.dual E₂.dual).symm).hom ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E₁.dual.obj E₂.dual.obj ≫
      (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E₁.dual)).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso g E₁ ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₁.op).symm)).hom ⊗ₘ
        ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E₂.dual)).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso g E₂ ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso d₂.op).symm)).hom) := by
  set_option backward.isDefEq.respectTransparency false in
  (
    obtain rfl : τ' = d.symm ≪≫ (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂) := by
      rw [← hτ, Iso.symm_self_id_assoc]
    have h2c := dualTensorIso_pullback_square_flf g τ
      (d.symm ≪≫ (FiniteLocallyFreeSheaf.pullback g).mapIso τ ≪≫
        stackProjectiveBundlePullbackTensorIso g E₁ E₂ ≪≫ (d₁ ⊗ᵢ d₂)) d d₁ d₂ (by simp)
    have h := congrArg (fun i => i.hom.hom) h2c
    have h' := congrArg
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≫ ·) h
    have hcancel : ∀ {X Y Z : T'.Modules} (h : X = Y) (f : Y ⟶ Z),
        eqToHom h.symm ≫ eqToHom h ≫ f = f := by
      rintro X Y Z h f
      cases h
      simp
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map, Iso.symm_hom, eqToIso.hom,
      eqToIso.inv, Functor.Monoidal.μIso_inv, stackProjectiveBundlePullbackTensorIso_hom_hom,
      ObjectProperty.tensorHom_def, ObjectProperty.homMk_hom, ObjectProperty.ι_δ,
      ObjectProperty.ι_μ, ObjectProperty.ι_obj,
      Functor.Monoidal.μIso_hom, CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom,
      MonoidalCategory.tensorIso_hom, ← MonoidalCategory.tensorHom_comp_tensorHom,
      CategoryTheory.Functor.map_id,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hcancel] at h' ⊢
    exact h')

end HodgeAtoms.Stack
