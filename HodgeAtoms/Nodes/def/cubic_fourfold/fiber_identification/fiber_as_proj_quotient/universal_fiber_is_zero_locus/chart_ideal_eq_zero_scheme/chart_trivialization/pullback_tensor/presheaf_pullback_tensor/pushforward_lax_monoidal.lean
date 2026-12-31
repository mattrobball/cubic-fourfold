module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.AlgebraicGeometry.Modules.Presheaf

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a morphism of schemes `g : Y ⟶ X`, the pushforward `g^p_*` of presheaves of modules
along `φ_g : 𝒪_X ⟶ (g⁻¹)ᵒᵖ ⋙ 𝒪_Y` (the underlying presheaf map of `g.toRingCatSheafHom`) is lax
monoidal for the sectionwise tensor products, with unit `𝒪_X ⟶ g^p_* 𝒪_Y` given by `φ_g` on
sections and tensor maps `g^p_* M ⊗ g^p_* N ⟶ g^p_* (M ⊗ N)` given on sections over `U` by
`m ⊗ n ↦ m ⊗ n`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pushforward_lax_monoidal"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor.pushforward_lax_monoidal»
    {X Y : Scheme.{u}} (g : Y ⟶ X) :
    ∃ L : (PresheafOfModules.pushforward.{u}
        (F := TopologicalSpace.Opens.map g.base)
        (R := Y.presheaf ⋙ forget₂ CommRingCat RingCat)
        (S := X.presheaf ⋙ forget₂ CommRingCat RingCat)
        g.toRingCatSheafHom.hom).LaxMonoidal,
      (∀ (U : (TopologicalSpace.Opens X)ᵒᵖ) (r : X.presheaf.obj U),
        (L.ε.app U).hom r = (g.toRingCatSheafHom.hom.app U).hom r) ∧
      ∀ (M N : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
        (U : (TopologicalSpace.Opens X)ᵒᵖ)
        (m : M.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
        (n : N.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop))),
        (L.μ M N).app U (m ⊗ₜ[X.presheaf.obj U] n) =
          (m ⊗ₜ[Y.presheaf.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop))] n) := by
  refine ⟨{
    ε :=
      { app U := ModuleCat.ofHom
          (X := (PresheafOfModules.unit (X.presheaf ⋙ forget₂ CommRingCat RingCat)).obj U)
          (Y := ((PresheafOfModules.pushforward.{u}
            (F := TopologicalSpace.Opens.map g.base)
            (R := Y.presheaf ⋙ forget₂ CommRingCat RingCat)
            (S := X.presheaf ⋙ forget₂ CommRingCat RingCat)
            g.toRingCatSheafHom.hom).obj
              (PresheafOfModules.unit (Y.presheaf ⋙ forget₂ CommRingCat RingCat))).obj U)
          { toFun := fun r ↦ (g.toRingCatSheafHom.hom.app U).hom r
            map_add' := fun a b ↦ map_add _ a b
            map_smul' := fun a b ↦ (g.toRingCatSheafHom.hom.app U).hom.map_mul a b }
        naturality := fun {U V} f ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦
          congrArg (fun h ↦ RingCat.Hom.hom h r) (g.toRingCatSheafHom.hom.naturality f)) }
    μ M N :=
      { app U := ModuleCat.MonoidalCategory.tensorLift (fun m n ↦ m ⊗ₜ n)
          (fun _ _ _ ↦ TensorProduct.add_tmul _ _ _)
          (fun a m n ↦
            (TensorProduct.smul_tmul'
              (R := Y.presheaf.obj
                (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (R' := Y.presheaf.obj
                (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (M := M.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (N := N.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              ((g.toRingCatSheafHom.hom.app U).hom a) m n).symm)
          (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _)
          (fun a m n ↦
            TensorProduct.tmul_smul
              (R := Y.presheaf.obj
                (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (R' := Y.presheaf.obj
                (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (M := M.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              (N := N.obj (op ((TopologicalSpace.Opens.map g.base).obj U.unop)))
              ((g.toRingCatSheafHom.hom.app U).hom a) m n)
        naturality := fun {U V} f ↦
          ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl) }
    μ_natural_left := fun f X' ↦ by
      ext1 U
      exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl)
    μ_natural_right := fun X' f ↦ by
      ext1 U
      exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl)
    associativity := fun M N P ↦ by
      ext1 U
      exact ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ ↦ rfl)
    left_unitality := fun M ↦ by
      ext1 U
      exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl)
    right_unitality := fun M ↦ by
      ext1 U
      exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl) }, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
