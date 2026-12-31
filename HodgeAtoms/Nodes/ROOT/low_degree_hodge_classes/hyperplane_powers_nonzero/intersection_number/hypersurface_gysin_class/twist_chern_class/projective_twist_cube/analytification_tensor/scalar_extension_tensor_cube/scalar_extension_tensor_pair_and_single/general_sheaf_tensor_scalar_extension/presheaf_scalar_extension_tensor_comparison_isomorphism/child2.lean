module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_left_exact_of_flat
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory MonoidalCategory

universe u

/-- For presheaves of modules over presheaves of commutative rings, the oplax tensor
comparison of the scalar-extension pullback adjunction is an isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.analytification_tensor.scalar_extension_tensor_cube.scalar_extension_tensor_pair_and_single.general_sheaf_tensor_scalar_extension.presheaf_scalar_extension_tensor_comparison_isomorphism.child2"]
theorem presheaf_scalar_extension_tensor_comparison_is_iso
    {C : Type u} [SmallCategory C]
    (R₁ R₂ : Cᵒᵖ ⥤ CommRingCat.{u}) (φ : R₁ ⟶ R₂)
    (F G : PresheafOfModulesOfCommRing.{u} R₁) :
    let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
      (F := 𝟭 C) (R := R₂) (S := R₁) φ
    letI := adj.leftAdjointOplaxMonoidal
    IsIso (CategoryTheory.Functor.OplaxMonoidal.δ
      (PresheafOfModulesOfCommRing.pullback (F := 𝟭 C) (R := R₂) (S := R₁) φ) F G) := by
  dsimp only
  let φ₀ : (R₁ ⋙ forget₂ CommRingCat RingCat.{u}) ⟶
      (𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u} :=
    Functor.whiskerRight φ (forget₂ CommRingCat RingCat.{u})
  let adj₁ := PresheafOfModules.pullbackPushforwardAdjunction φ₀
  let adj₂ := CategoryTheory.Sheaf.ScalarExtensionPresheaf.adj φ₀
  let e := Adjunction.leftAdjointUniq adj₁ adj₂
  letI : (CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).OplaxMonoidal :=
    adj₂.leftAdjointOplaxMonoidal
  let δ₂ := Functor.OplaxMonoidal.δ
    (CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀) F G
  let g := (CategoryTheory.Sheaf.ScalarExtensionPresheaf.unitMap φ₀ F ⊗ₘ
      CategoryTheory.Sheaf.ScalarExtensionPresheaf.unitMap φ₀ G) ≫
    Functor.LaxMonoidal.μ (PresheafOfModules.pushforward φ₀)
      ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F)
      ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)
  have hcomp (U : Cᵒᵖ) :
      (letI : CommRing ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
          inferInstanceAs (CommRing (R₁.obj U))
       letI : CommRing ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
          inferInstanceAs (CommRing (R₂.obj U))
       letI : CommRing (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
          inferInstanceAs (CommRing (R₂.obj U))
       letI : Algebra ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
           (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
          RingHom.toAlgebra (φ₀.app U).hom
       δ₂.app U = Functor.OplaxMonoidal.δ
         (ModuleCat.extendScalars (φ₀.app U).hom) (F.obj U) (G.obj U)) := by
    letI : CommRing ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      inferInstanceAs (CommRing (R₁.obj U))
    letI : CommRing ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      inferInstanceAs (CommRing (R₂.obj U))
    letI : CommRing (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      inferInstanceAs (CommRing (R₂.obj U))
    letI : CommRing ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.target φ₀).obj U) :=
      inferInstanceAs (CommRing (R₂.obj U))
    letI : Algebra (R₁.obj U) ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      RingHom.toAlgebra (φ.app U).hom
    letI : Algebra (R₁.obj U) (R₂.obj U) := RingHom.toAlgebra (φ.app U).hom
    letI : Algebra ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) (R₂.obj U) :=
      RingHom.toAlgebra (φ₀.app U).hom
    letI : Algebra ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      RingHom.toAlgebra (φ₀.app U).hom
    letI : Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) := inferInstance
    letI : Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) := inferInstance
    letI : Module (R₁.obj U) (F.obj U) := by
      change Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) (F.obj U)
      infer_instance
    letI : Module (R₁.obj U) (G.obj U) := by
      change Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) (G.obj U)
      infer_instance
    letI : Module (R₁.obj U)
        (((PresheafOfModules.pushforward φ₀).obj
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G))).obj U) := by
      change Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) _
      infer_instance
    letI : Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F).obj U) := by
      change Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.target φ₀ ⊗ F).presheaf.obj U)
      exact CategoryTheory.Sheaf.ScalarExtensionPresheaf.tensorModule φ₀ F U
    letI : Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G).obj U) := by
      change Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.target φ₀ ⊗ G).presheaf.obj U)
      exact CategoryTheory.Sheaf.ScalarExtensionPresheaf.tensorModule φ₀ G U
    letI : Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).obj U) := inferInstance
    letI : Module (R₂.obj U)
        (((PresheafOfModules.pushforward φ₀).obj
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G))).obj U) := by
      change Module (R₂.obj U)
        ((((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).obj U)
      infer_instance
    letI : Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (((PresheafOfModules.pushforward φ₀).obj
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G))).obj U) := by
      change Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).obj U)
      infer_instance
    haveI : IsScalarTower ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (((PresheafOfModules.pushforward φ₀).obj
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G))).obj U) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    haveI : IsScalarTower ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (R₂.obj U)
        (((PresheafOfModules.pushforward φ₀).obj
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F) ⊗
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G))).obj U) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    letI := CategoryTheory.Sheaf.ScalarExtensionPresheaf.tensorModule φ₀ F U
    letI := CategoryTheory.Sheaf.ScalarExtensionPresheaf.tensorModule φ₀ G U
    letI : Module (R₂.obj U) (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F).obj U) := by
      change Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) _
      infer_instance
    letI : Module (R₂.obj U) (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G).obj U) := by
      change Module ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) _
      infer_instance
    have hg (m : F.obj U) (n : G.obj U) :
        (g.app U).hom
            (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n) =
          (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ F
            (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) m) ⊗ₜ[
              (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
            (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ G
              (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) n) := by
      have hpush (x : ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F).obj U)
          (y : ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G).obj U) :
          ((Functor.LaxMonoidal.μ (PresheafOfModules.pushforward φ₀)
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F)
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).app U).hom
              (x ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] y) =
            x ⊗ₜ[(R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] y := by
        change (Functor.LaxMonoidal.μ
          (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 C) φ)
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F)
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).app' U
            (x ⊗ₜ[R₁.obj U] y) = x ⊗ₜ[R₂.obj U] y
        exact TauCeti.PresheafOfModules.pushforward_μ_app_tmul
          (F := 𝟭 C) (α := φ) _ _ U x y
      change ((Functor.LaxMonoidal.μ (PresheafOfModules.pushforward φ₀)
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F)
          ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G)).app U).hom
          (((CategoryTheory.Sheaf.ScalarExtensionPresheaf.unitMap φ₀ F).app U).hom m ⊗ₜ[
            (R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
            ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.unitMap φ₀ G).app U).hom n) =
            (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ F
              (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) m) ⊗ₜ[
                (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
              (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ G
                (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) n)
      simp only [CategoryTheory.Sheaf.ScalarExtensionPresheaf.unitMap]
      exact hpush _ _
    let B : ModuleCat ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      (ModuleCat.restrictScalars (φ₀.app U).hom).obj
        (ModuleCat.of (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
          (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U))
    let V : ModuleCat ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) := (F ⊗ G).obj U
    letI : Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) B := B.isModule
    letI : Module ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) V := V.isModule
    let oneB : B := show B from
      (1 : ((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
    let t : V →ₗ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
        TensorProduct ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) B V :=
      TensorProduct.mk ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) B V oneB
    let W := ((CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj F ⊗
      (CategoryTheory.Sheaf.ScalarExtensionPresheaf.ext φ₀).obj G).obj U
    let lhs : V →+ W :=
      (ConcreteCategory.hom (δ₂.app U)).toAddMonoidHom.comp t.toAddMonoidHom
    let rhs : V →+ W :=
      (ModuleCat.Hom.hom
        (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (φ₀.app U).hom)
          (F.obj U) (G.obj U))).toAddMonoidHom.comp t.toAddMonoidHom
    apply ModuleCat.ExtendScalars.hom_ext
    intro z
    change lhs z = rhs z
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      change lhs (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n) =
        rhs (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n)
      change (LinearMap.liftBaseChange ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
          ((g.app U).hom)
          ((1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) ⊗ₜ[
            (R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
            (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n))) =
        (ModuleCat.Hom.hom
          (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (φ₀.app U).hom)
            (F.obj U) (G.obj U)))
          ((1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) ⊗ₜ[
            (R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
            (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n))
      have hbase := LinearMap.liftBaseChange_one_tmul
        ((R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) ((g.app U).hom)
        (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n)
      rw [hbase, hg]
      change
        (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ F
          (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) m) ⊗ₜ[
            (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
          (CategoryTheory.Sheaf.ScalarExtensionPresheaf.tm φ₀ G
            (1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) n) =
        (ModuleCat.Hom.hom
          (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars (φ₀.app U).hom)
            (F.obj U) (G.obj U)))
          ((1 : (R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) ⊗ₜ[
            (R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U]
            (m ⊗ₜ[(R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U] n))
      exact (ModuleCat.extendScalars_δ_tmul (φ₀.app U).hom (F.obj U) (G.obj U) m n).symm
    | add x y hx hy =>
      calc
        lhs (x + y) = lhs x + lhs y := lhs.map_add _ _
        _ = rhs x + rhs y := by rw [hx, hy]
        _ = rhs (x + y) := (rhs.map_add _ _).symm
  letI : (PresheafOfModules.pullback φ₀).OplaxMonoidal := adj₁.leftAdjointOplaxMonoidal
  let δ₁ := Functor.OplaxMonoidal.δ (PresheafOfModules.pullback φ₀) F G
  have heδ :
      e.hom.app (F ⊗ G) ≫ δ₂ =
        δ₁ ≫ (e.hom.app F ⊗ₘ e.hom.app G) := by
    apply (adj₁.homEquiv _ _).injective
    change adj₁.unit.app (F ⊗ G) ≫
        (PresheafOfModules.pushforward φ₀).map (e.hom.app (F ⊗ G) ≫ δ₂) =
      adj₁.unit.app (F ⊗ G) ≫
        (PresheafOfModules.pushforward φ₀).map
          (δ₁ ≫ (e.hom.app F ⊗ₘ e.hom.app G))
    simp only [Functor.map_comp, Category.assoc]
    have hu : adj₁.unit.app (F ⊗ G) ≫
        (PresheafOfModules.pushforward φ₀).map (e.hom.app (F ⊗ G)) =
        adj₂.unit.app (F ⊗ G) := by
      simpa only [e] using
        (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ (F ⊗ G))
    change adj₁.unit.app (F ⊗ G) ≫
        (PresheafOfModules.pushforward φ₀).map (e.hom.app (F ⊗ G)) ≫
        (PresheafOfModules.pushforward φ₀).map δ₂ = _
    calc
      adj₁.unit.app (F ⊗ G) ≫
          (PresheafOfModules.pushforward φ₀).map (e.hom.app (F ⊗ G)) ≫
          (PresheafOfModules.pushforward φ₀).map δ₂ =
        adj₂.unit.app (F ⊗ G) ≫ (PresheafOfModules.pushforward φ₀).map δ₂ := by
          exact congrArg (fun q => q ≫ (PresheafOfModules.pushforward φ₀).map δ₂) hu
      _ = adj₁.unit.app (F ⊗ G) ≫
          (PresheafOfModules.pushforward φ₀).map δ₁ ≫
          (PresheafOfModules.pushforward φ₀).map (e.hom.app F ⊗ₘ e.hom.app G) := by
        change (adj₂.homEquiv _ _ δ₂) =
          (adj₁.homEquiv _ _ δ₁) ≫
            (PresheafOfModules.pushforward φ₀).map (e.hom.app F ⊗ₘ e.hom.app G)
        simp [δ₁, δ₂, Adjunction.leftAdjointOplaxMonoidal_δ,
          Functor.LaxMonoidal.μ_natural]
        have huF : adj₁.unit.app F ≫
            (PresheafOfModules.pushforward φ₀).map (e.hom.app F) = adj₂.unit.app F := by
          simpa only [e] using (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F)
        have huG : adj₁.unit.app G ≫
            (PresheafOfModules.pushforward φ₀).map (e.hom.app G) = adj₂.unit.app G := by
          simpa only [e] using (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ G)
        rw [← huF, ← huG, ← tensorHom_comp_tensorHom, Category.assoc,
          Functor.LaxMonoidal.μ_natural]
  let _ := e
  let _ := hcomp
  let _ := heδ
  have hδ₂app (U : Cᵒᵖ) : IsIso (δ₂.app U) := by
    letI : CommRing ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      inferInstanceAs (CommRing (R₁.obj U))
    letI : CommRing (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      inferInstanceAs (CommRing (R₂.obj U))
    letI : Algebra ((R₁ ⋙ forget₂ CommRingCat RingCat.{u}).obj U)
        (((𝟭 C).op ⋙ R₂ ⋙ forget₂ CommRingCat RingCat.{u}).obj U) :=
      RingHom.toAlgebra (φ₀.app U).hom
    letI mon : (ModuleCat.extendScalars (φ₀.app U).hom).Monoidal := inferInstance
    letI : (ModuleCat.extendScalars (φ₀.app U).hom).OplaxMonoidal := mon.toOplaxMonoidal
    rw [hcomp U]
    exact (Functor.Monoidal.μIso (ModuleCat.extendScalars (φ₀.app U).hom)
      (F.obj U) (G.obj U)).isIso_inv
  have hδ₂ : IsIso δ₂ := by
    let δ₂iso := PresheafOfModules.isoMk
      (fun U => asIso (δ₂.app U))
      (fun {_ _} f => δ₂.naturality f)
    have hδ₂iso : δ₂iso.hom = δ₂ := by
      ext U
      rfl
    rw [← hδ₂iso]
    exact δ₂iso.isIso_hom
  have hp : IsIso (e.hom.app F ⊗ₘ e.hom.app G) := by infer_instance
  have hcompIso : IsIso (δ₁ ≫ (e.hom.app F ⊗ₘ e.hom.app G)) := by
    rw [← heδ]
    infer_instance
  have hδ₁ : IsIso δ₁ := by
    have hfactor : δ₁ =
        (δ₁ ≫ (e.hom.app F ⊗ₘ e.hom.app G)) ≫
          inv (e.hom.app F ⊗ₘ e.hom.app G) := by simp [Category.assoc]
    rw [hfactor]
    infer_instance
  simpa [δ₁] using hδ₁
end
