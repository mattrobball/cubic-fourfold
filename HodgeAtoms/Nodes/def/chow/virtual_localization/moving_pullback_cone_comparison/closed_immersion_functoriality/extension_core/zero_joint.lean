module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_component
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedConormalModule
import StacksFrontier.AlgebraicGeometry.AffineOpenSectionsBaseChange.Basic
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "δ(" Q "," f ")" => dualPullbackIsoOfIso ((f).base)
  _ _ (stackFiniteLocallyFree_trans Q f)

theorem coneSpecialization_zeroJoint {U V W T : Scheme.{u}}
    (i : U ⟶ T) (j : V ⟶ T) (k : W ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion k]
    (a : U ⟶ V) (b : U ⟶ W) (s : i ≫ 𝟙 T = a ≫ j) (t : i ≫ 𝟙 T = b ≫ k)
    (h : ∀ (S : Scheme.{u}) (f : S ⟶ T), (∃ g, g ≫ j = f) → (∃ g, g ≫ k = f) →
      ∃ g, g ≫ i = f) :
    ∀ (Z : U.Modules) (p q : i.conormal.obj ⟶ Z),
    conormalSquareMap s ≫ p = conormalSquareMap s ≫ q →
    conormalSquareMap t ≫ p = conormalSquareMap t ≫ q → p = q := by
  intro Z p q hj hk
  have sj : j.ker ≤ i.ker := by simpa [← s] using a.le_ker_comp j
  have sk : k.ker ≤ i.ker := by simpa [← t] using b.le_ker_comp k
  have eq : i.ker = j.ker ⊔ k.ker := by
    let L := j.ker ⊔ k.ker
    have aux (f : L.subscheme ⟶ T) (hf : f = L.subschemeι) :
        ∃ g, g ≫ i = f := by
      subst f
      apply h
      · exact ⟨AlgebraicGeometry.IsClosedImmersion.lift j L.subschemeι
          (by rw [L.ker_subschemeι]; exact le_sup_left), AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _⟩
      · exact ⟨AlgebraicGeometry.IsClosedImmersion.lift k L.subschemeι
          (by rw [L.ker_subschemeι]; exact le_sup_right), AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _⟩
    obtain ⟨g, hg⟩ := aux _ rfl
    exact le_antisymm (show i.ker ≤ L by
      simpa only [hg, L.ker_subschemeι] using g.le_ker_comp i) (sup_le sj sk)
  let P := i.conormalObjIsoPullbackKer.inv ≫ p
  let Q := i.conormalObjIsoPullbackKer.inv ≫ q
  have agree {V : Scheme.{u}} {j : V ⟶ T} [AlgebraicGeometry.IsClosedImmersion j]
      {a : U ⟶ V} (s : i ≫ 𝟙 T = a ≫ j)
      (hs : conormalSquareMap s ≫ p = conormalSquareMap s ≫ q)
      (O : T.Opens) (r : Γ(T,O)) (hr : r ∈ j.ker.sections O) (hi : r ∈ i.ker.sections O) :
      Scheme.Modules.Hom.app P (i ⁻¹ᵁ O) (i.pullbackSections i.ker.sheaf O (i.ker.sectionMk r hi)) =
      Scheme.Modules.Hom.app Q (i ⁻¹ᵁ O) (i.pullbackSections i.ker.sheaf O (i.ker.sectionMk r hi)) := by
    have ho : i ⁻¹ᵁ O ≤ a ⁻¹ᵁ (j ⁻¹ᵁ O) := by
      change i ⁻¹ᵁ O ≤ (a ≫ j) ⁻¹ᵁ O
      rw [← s, Category.comp_id]
    have he := conormalSquareMap_app_pullbackSectionsLE s O O le_rfl
      (j.ker.sectionMk r hr) (i.ker.sectionMk r hi) (by
        change Scheme.Modules.Hom.app i.ker.sheafι O (i.ker.sectionMk r hi) =
          (Scheme.Hom.appLE (𝟙 T) O O le_rfl) (Scheme.Modules.Hom.app j.ker.sheafι O (j.ker.sectionMk r hr))
        rw [i.ker.sheafι_app_sectionMk, j.ker.sheafι_app_sectionMk]
        simp [Scheme.Hom.appLE]
        exact (ConcreteCategory.congr_hom (T.presheaf.map_id (Opposite.op O)) r).symm) (i ⁻¹ᵁ O) ho le_rfl
    rw [Scheme.Hom.pullbackSectionsLE_self] at he
    let y := i.pullbackSections i.ker.sheaf O (i.ker.sectionMk r hi)
    change Scheme.Modules.Hom.app p (i ⁻¹ᵁ O) (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ O) y) =
      Scheme.Modules.Hom.app q (i ⁻¹ᵁ O) (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ O) y)
    unfold y
    rw [← he]
    exact ConcreteCategory.congr_hom (congrArg (fun v => Scheme.Modules.Hom.app v (i ⁻¹ᵁ O)) hs) _
  refine (cancel_epi i.conormalObjIsoPullbackKer.inv).mp ?_
  change P = Q
  apply ((pullbackPushforwardAdjunction i).homEquiv _ _).injective
  apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_val_app_affineOpens
  intro O
  have test (x : Γ(i.ker.sheaf, O.val)) :
      Scheme.Modules.Hom.app P (i ⁻¹ᵁ O.val) (i.pullbackSections i.ker.sheaf O.val x) =
      Scheme.Modules.Hom.app Q (i ⁻¹ᵁ O.val) (i.pullbackSections i.ker.sheaf O.val x) := by
    have hx := i.ker.sheafι_app_mem O.val x
    have sum : i.ker.sections O.val = j.ker.sections O.val ⊔ k.ker.sections O.val := by
      rw [i.ker.sections_eq_ideal O, j.ker.sections_eq_ideal O, k.ker.sections_eq_ideal O, eq,
        Scheme.IdealSheafData.ideal_sup]
      rfl
    rw [sum] at hx
    obtain ⟨r, hr, u, hu, he⟩ := Submodule.mem_sup.mp hx
    have hir := Scheme.IdealSheafData.sections_mono sj O.val hr
    have hiu := Scheme.IdealSheafData.sections_mono sk O.val hu
    have ex : x = i.ker.sectionMk r hir + i.ker.sectionMk u hiu := by
      apply i.ker.sheafι_app_injective
      rw [map_add, i.ker.sheafι_app_sectionMk, i.ker.sheafι_app_sectionMk]
      exact he.symm
    rw [ex, map_add, map_add, map_add, agree s hj _ r hr hir, agree t hk _ u hu hiu]
  ext x
  let x₀ : Γ(i.ker.sheaf, O.val) := x
  change Scheme.Modules.Hom.app (((pullbackPushforwardAdjunction i).homEquiv _ _) P) O.val x =
    Scheme.Modules.Hom.app (((pullbackPushforwardAdjunction i).homEquiv _ _) Q) O.val x
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app]
  have hx := test x₀
  rw [Scheme.Hom.pullbackSections_apply] at hx
  exact (ConcreteCategory.comp_apply _ _ x₀).trans (hx.trans (ConcreteCategory.comp_apply _ _ x₀).symm)
end HodgeAtoms
