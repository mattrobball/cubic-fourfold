module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartTransportModuleObj
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.test_sections
public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphic test of the same open represents the same native section. -/
theorem markedNativeTest {U : Scheme.{0}} {P Q : Over U} (i : Q ≅ P)
    (N : QuasicoherentSheaf U) (W : U.Opens) (o : IsOpenImmersion P.hom)
    (r : HEq P.hom.opensRange W) :
    ∃ (u : IsOpenImmersion Q.hom) (v : HEq Q.hom.opensRange W),
      ∀ s : N.obj.val.obj (op W),
        bigSectionsRestrict N.obj i.hom (chartNativeFlatOpenSection rfl P N W o r s) =
          chartNativeFlatOpenSection rfl Q N W u v s := by
  have h := Over.w i.hom
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget U).map i.hom))
  have u : IsOpenImmersion Q.hom := by rw [← h]; infer_instance
  have v : HEq Q.hom.opensRange W := by
    have e : Q.hom.opensRange = P.hom.opensRange := by
      exact (show Q.hom.opensRange = (i.hom.left ≫ P.hom).opensRange by
        congr 1; exact h.symm).trans (Scheme.Hom.opensRange_comp_of_isIso _ _)
    exact (heq_of_eq e).trans r
  refine ⟨u, v, fun s => ?_⟩
  have hs := chartNativeFlatOpenSection_restrict i.hom N (le_refl W) o u r v s
  have hid : homOfLE (le_refl W) = 𝟙 W := Subsingleton.elim _ _
  rw [bigPresheaf_map_apply, hid, op_id, CategoryTheory.Functor.map_id] at hs
  exact hs

end HodgeAtoms.Stack
