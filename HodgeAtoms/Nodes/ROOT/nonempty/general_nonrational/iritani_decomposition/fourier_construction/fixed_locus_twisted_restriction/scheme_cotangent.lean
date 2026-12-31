module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.base_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- For a scheme `D` over `Spec ℂ`, the sheaf of relative differentials of the
scheme stack of `D` over `Spec ℂ` is, when quasi-coherent, isomorphic to the
étale realization of the scheme module of relative differentials of `D` over ℂ. -/
theorem bigJFixed_scheme_cotangent (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of ℂ))] :
    let Ω := dmBaseDifferentials (schemeStack_isDeligneMumford D)
      (schemeStackMap (D ↘ Spec (CommRingCat.of ℂ)))
    SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack D).toSchPseudofunctor)) Ω →
    Nonempty ((normalChartEtaleModule D).obj (D.relativeDifferentials ℂ) ≅ Ω) := by
  intro Ω hqc
  letI : ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).U.Over
      (Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (D.Over (Spec (CommRingCat.of ℂ)))
  have hN : (((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).U
      |>.relativeDifferentials ℂ).IsQuasicoherent :=
    inferInstanceAs (D.relativeDifferentials ℂ).IsQuasicoherent
  have hext : ∀ {S : Scheme.{0}} {F : SchPseudofunctor.{0}}
      (α β : F.StrongTrans (schemeStack S).toSchPseudofunctor),
      (∀ b, α.app b = β.app b) → α = β := by
    intro S F α β h
    obtain ⟨a₁, n₁, _, _, _⟩ := α
    obtain ⟨a₂, n₂, _, _, _⟩ := β
    obtain rfl : a₁ = a₂ := funext h
    obtain rfl : @n₁ = @n₂ := by
      funext b c v
      apply Iso.ext
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rfl
  have htoX : ((schemeEtaleComparisonFunctor D).obj
        (Scheme.Etale.mk (𝟙 D))).toX =
      Pseudofunctor.StrongTrans.id (schemeStack D).toSchPseudofunctor := by
    dsimp only [SchemeChartEtaleObjectData.toX]
    refine hext _ _ fun b => ?_
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => rfl) fun x y φ => ?_
    exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
  have hj : (((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).U
        ↘ Spec (CommRingCat.of ℂ)) ≫ 𝟙 (Spec (CommRingCat.of ℂ)) =
      schemeChartToBase ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D)))
        (schemeStackMap (D ↘ Spec (CommRingCat.of ℂ))) := by
    rw [Category.comp_id]
    apply yoneda.map_injective
    simp only [schemeChartToBase]
    rw [yoneda.map_preimage, htoX]
    have hid : (Pseudofunctor.StrongTrans.id (schemeStack D).toSchPseudofunctor).vcomp
          (schemeStackMap (D ↘ Spec (CommRingCat.of ℂ))) =
        schemeStackMap (D ↘ Spec (CommRingCat.of ℂ)) := by
      refine hext _ _ fun b => ?_
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun x => rfl) fun x y φ => ?_
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rw [hid]
    exact (congrArg yoneda.map
      (preimage_homOfStrongTrans_schemeStackMap (D ↘ Spec (CommRingCat.of ℂ))).symm).trans
      (yoneda.map_preimage (homOfStrongTrans (schemeStackMap (D ↘ Spec (CommRingCat.of ℂ)))))
  obtain ⟨e, -⟩ := exists_dmBaseDifferentials_chartIso
    (schemeStackMap (D ↘ Spec (CommRingCat.of ℂ)))
    (schemeStack_isDeligneMumford D)
    ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D)))
    (𝟙 (Spec (CommRingCat.of ℂ))) hj hN
  have he : (relativeChartRestriction
        ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).object).obj Ω ≅
      etaleModuleRealization
        ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).object.V D
        ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).chart.hom
        (D.relativeDifferentials ℂ) inferInstance := e
  exact normalChartEtaleModule_iso_of_relativeChartRestriction_iso D
    (D.relativeDifferentials ℂ) inferInstance Ω hqc he

end HodgeAtoms
