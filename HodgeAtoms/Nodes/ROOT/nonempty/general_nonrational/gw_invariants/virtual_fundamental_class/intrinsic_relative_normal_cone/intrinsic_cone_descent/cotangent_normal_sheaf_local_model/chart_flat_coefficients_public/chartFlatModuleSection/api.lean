module

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection
import Mathlib.CategoryTheory.HomCongr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The comparison of represented tests makes evaluation of direct image
sections a bijection, even for modules without a flatness hypothesis. -/
theorem chartFlatModuleSection_bijective
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (B : C) (W : D)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf T))
    : Function.Bijective (chartFlatModuleSection R T v B W relative M) := by
  let F := ((SheafOfModules.toSheaf (ringCatSheaf T)) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let d := eqToIso (Sheaf.moduleDirectImage_comp_underlying v)
  let e₀ := ((sheafToPresheaf J (Type w)).mapIso (d.app M)).app (op B)
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv v.geometric F B
  let e₁ := Iso.homCongr relative (Iso.refl F)
  let e₂ := (sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj W) F
  let e₃ := yonedaEquiv (X := W) (F := F.obj)
  let E := e₀.toEquiv.trans (e.trans (e₁.trans (e₂.trans e₃)))
  have h : chartFlatModuleSection R T v B W relative M = E := by
    funext x
    exact (he (e₀.hom x) W (relative.inv.hom.app (op W)
      ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W)))).symm
  rw [h]
  exact E.bijective

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- A flat test presenting an open sees precisely the native sections on that open. -/
theorem chartNativeFlatOpenSection_bijective {U U' : Scheme.{0}} (h : U' = U) (W : Over U')
    (N : QuasicoherentSheaf U) (V : U.Opens) (o : IsOpenImmersion W.hom)
    (range : HEq W.hom.opensRange V) :
    Function.Bijective (chartNativeFlatOpenSection h W N V o range) := by
  subst U'
  have he : W.hom ''ᵁ ⊤ = V := W.hom.image_top_eq_opensRange.trans (eq_of_heq range)
  subst V
  let P : U.Modules := N.obj
  have hf : chartNativeFlatOpenSection rfl W N _ o range =
      ((Scheme.Modules.restrictFunctorIsoPullback W.hom).hom.app P).app ⊤ ∘
        (P.restrictAppIso W.hom ⊤).inv := by
    funext s
    rw [chartNativeFlatOpenSection_rfl W N _ o range s (by simp)]
    exact (P.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv W.hom ⊤ s).symm
  rw [hf]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

end HodgeAtoms.Stack
