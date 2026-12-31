module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_map_transport_exists
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

private theorem overTransport_cokernel_of_comparison
    {Acat Bcat Dcat : Type*} [Category Acat] [Category Bcat] [Category Dcat]
    [Abelian Acat] [Abelian Bcat]
    (U : Acat ⥤ Dcat) (V : Bcat ⥤ Dcat)
    [PreservesLimitsOfShape WalkingParallelPair U]
    [PreservesLimitsOfShape WalkingParallelPair V]
    [U.PreservesEpimorphisms] [V.ReflectsEpimorphisms]
    (S : ShortComplex Acat) (T : ShortComplex Bcat)
    (e₁ : U.obj S.X₁ ≅ V.obj T.X₁) (e₂ : U.obj S.X₂ ≅ V.obj T.X₂)
    (e₃ : U.obj S.X₃ ≅ V.obj T.X₃)
    (hf : U.map S.f ≫ e₂.hom = e₁.hom ≫ V.map T.f)
    (hg : U.map S.g ≫ e₃.hom = e₂.hom ≫ V.map T.g)
    (h0 : U.map (0 : S.X₂ ⟶ S.X₃) ≫ e₃.hom = e₂.hom ≫ V.map (0 : T.X₂ ⟶ T.X₃))
    (hS : Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))) :
    Nonempty (IsColimit (CokernelCofork.ofπ T.g T.zero)) := by
  obtain ⟨hScol⟩ := hS
  obtain ⟨hSexact, hEpiSg⟩ := S.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨hScol⟩
  haveI : Epi S.g := hEpiSg
  haveI : Epi (U.map S.g) := Functor.map_epi U S.g
  haveI : Epi (U.map S.g ≫ e₃.hom) := inferInstance
  have hEpiVTg : Epi (V.map T.g) := epi_of_epi_fac hg.symm
  have hEpiTg : Epi T.g := Functor.epi_of_epi_map V hEpiVTg
  have hwS : kernel.ι S.g ≫ S.g = kernel.ι S.g ≫ (0 : S.X₂ ⟶ S.X₃) := by simp
  have hUfork : IsLimit (Fork.ofι (U.map (kernel.ι S.g))
        (by simp only [← U.map_comp, hwS]) :
      Fork (U.map S.g) (U.map (0 : S.X₂ ⟶ S.X₃))) :=
    isLimitForkMapOfIsLimit U hwS (kernelIsKernel S.g)
  have hwT : kernel.ι T.g ≫ T.g = kernel.ι T.g ≫ (0 : T.X₂ ⟶ T.X₃) := by simp
  have hVfork : IsLimit (Fork.ofι (V.map (kernel.ι T.g))
        (by simp only [← V.map_comp, hwT]) :
      Fork (V.map T.g) (V.map (0 : T.X₂ ⟶ T.X₃))) :=
    isLimitForkMapOfIsLimit V hwT (kernelIsKernel T.g)
  have hwU' : (U.map (kernel.ι S.g) ≫ e₂.hom) ≫ V.map T.g =
      (U.map (kernel.ι S.g) ≫ e₂.hom) ≫ V.map (0 : T.X₂ ⟶ T.X₃) := by
    rw [Category.assoc, Category.assoc, ← hg, ← h0, ← Category.assoc, ← Category.assoc,
      ← U.map_comp, ← U.map_comp, kernel.condition, comp_zero]
  have hUfork' : IsLimit (Fork.ofι (U.map (kernel.ι S.g) ≫ e₂.hom) hwU' :
      Fork (V.map T.g) (V.map (0 : T.X₂ ⟶ T.X₃))) :=
    Fork.isLimitEquivOfIsos _ _ e₂ e₃ (Iso.refl _) hg.symm h0.symm (by simp) hUfork
  set θ := hUfork'.conePointUniqueUpToIso hVfork with hθdef
  have hθ : θ.hom ≫ V.map (kernel.ι T.g) = U.map (kernel.ι S.g) ≫ e₂.hom := by
    have h := IsLimit.conePointUniqueUpToIso_hom_comp hUfork' hVfork
      WalkingParallelPair.zero
    simpa using h
  have hEpiLiftS : Epi (kernel.lift S.g S.f S.zero) :=
    S.exact_iff_epi_kernel_lift.mp hSexact
  haveI : Epi (kernel.lift S.g S.f S.zero) := hEpiLiftS
  haveI : Epi (U.map (kernel.lift S.g S.f S.zero)) := Functor.map_epi U _
  have hΦ : U.map (kernel.lift S.g S.f S.zero) ≫ θ.hom =
      e₁.hom ≫ V.map (kernel.lift T.g T.f T.zero) := by
    apply Fork.IsLimit.hom_ext hVfork
    simp only [Fork.ι_ofι]
    rw [Category.assoc, hθ, ← Category.assoc, ← U.map_comp, kernel.lift_ι, hf,
      Category.assoc, ← V.map_comp, kernel.lift_ι]
  haveI : Epi (U.map (kernel.lift S.g S.f S.zero) ≫ θ.hom) := inferInstance
  have hEpiVLiftT : Epi (V.map (kernel.lift T.g T.f T.zero)) :=
    epi_of_epi_fac hΦ.symm
  have hEpiLiftT : Epi (kernel.lift T.g T.f T.zero) :=
    Functor.epi_of_epi_map V hEpiVLiftT
  have hTexact : T.Exact := T.exact_iff_epi_kernel_lift.mpr hEpiLiftT
  exact T.exact_and_epi_g_iff_g_is_cokernel.mp ⟨hTexact, hEpiTg⟩

@[blueprint "module_inverse_image_over_map_transport_cokernel"]
theorem moduleInverseImage_over_mapTransport_cokernel
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
    (α₁ : M₁.over X ⟶ M₂.over X) (α₂ : M₂.over X ⟶ M₃.over X)
    (h0 : α₁ ≫ α₂ = 0)
    (hcol : IsColimit (CokernelCofork.ofπ α₂ h0)) :
    ∃ h0' : overTransportMap f R p α₁ ≫ overTransportMap f R p α₂ = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (overTransportMap f R p α₂) h0')) := by
  obtain ⟨U, V, e, hUlim, hVlim, hUepi, hVrefl, hnat⟩ :=
    overTransportMap_equalizerComparison f R p
  haveI := hUlim
  haveI := hVlim
  haveI := hUepi
  haveI := hVrefl
  have h0' : overTransportMap f R p α₁ ≫ overTransportMap f R p α₂ = 0 := by
    rw [← overTransportMap_comp f R p α₁ α₂, h0]
    exact overTransportMap_zero f R p
  refine ⟨h0', ?_⟩
  have h0eq : U.map (0 : M₂.over X ⟶ M₃.over X) ≫ (e M₃).hom =
      (e M₂).hom ≫ V.map (0 : (((moduleInverseImage f R).obj M₂).over Y) ⟶
        (((moduleInverseImage f R).obj M₃).over Y)) := by
    have h := hnat (0 : M₂.over X ⟶ M₃.over X)
    rw [overTransportMap_zero f R p] at h
    exact h
  refine overTransport_cokernel_of_comparison U V
    (ShortComplex.mk α₁ α₂ (by exact h0))
    (ShortComplex.mk (overTransportMap f R p α₁) (overTransportMap f R p α₂) (by exact h0'))
    (e M₁) (e M₂) (e M₃) ?_ ?_ ?_ ?_
  · exact hnat α₁
  · exact hnat α₂
  · exact h0eq
  · exact ⟨hcol⟩

end CategoryTheory.Sheaf
