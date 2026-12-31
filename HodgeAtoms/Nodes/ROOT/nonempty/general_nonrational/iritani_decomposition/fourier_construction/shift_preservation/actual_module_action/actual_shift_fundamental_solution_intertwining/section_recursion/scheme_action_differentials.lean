module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import Mathlib.CategoryTheory.Monoidal.Grp

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The two differential maps used to restrict a marked evaluation over
a group scheme, computed on the represented product. -/
theorem schemeActionRelativeDifferentials {S : Scheme.{0}} (G Y : Over S)
    [GrpObj G] [ModObj G Y] :
    let hY := schemeStack_isDeligneMumford Y.left
    let hP := schemeStack_isDeligneMumford (G ⊗ Y).left
    let y := schemeStackMap Y.hom
    let u := schemeStackMap (fst G Y).left
    let p := schemeStackMap (snd G Y).left
    let a := schemeStackMap γ[G, Y].left
    let Ω := dmBaseDifferentials hY y
    let Ω' := dmBaseDifferentials hP u
    ∃ (d : (dmModulePullback p hY hP).obj Ω ≅ Ω')
      (e : (dmModulePullback a hY hP).obj Ω ≅ Ω'),
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hY
        (schemeStack_isDeligneMumford G.left) hP y u p d.hom ∧
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hY
        (schemeStack_isDeligneMumford G.left) hP y u a e.hom := by
  intro hY hP y u p a Ω Ω'
  let φ := lift (fst G Y) γ[G, Y]
  have hγ : γ[G, Y] = fst G Y • snd G Y := by simp [Hom.smul_def]
  have : IsIso φ := by
    refine ⟨lift (fst G Y) ((fst G Y)⁻¹ • snd G Y), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp [φ]
      · simp [φ, ModObj.comp_smul, GrpObj.comp_inv, hγ, smul_smul]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [φ]
      · unfold φ
        rw [Category.assoc, lift_snd, hγ]
        simp [ModObj.comp_smul, smul_smul]
  have h : IsPullback (fst G Y).left γ[G, Y].left G.hom Y.hom := by
    refine IsPullback.of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
      ((Over.forget S).mapIso (asIso φ)) ?_ ?_
    · exact congrArg Over.Hom.left (lift_fst (fst G Y) γ[G, Y])
    · exact congrArg Over.Hom.left (lift_snd (fst G Y) γ[G, Y])
  have hs := schemeStack_isDeligneMumford S
  have hg := schemeStack_isDeligneMumford G.left
  obtain ⟨d, hd⟩ := (dmRelativeDifferentialBaseChange hs hY hg hP y u
    (schemeStackMap G.hom) p
    (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback G.hom Y.hom).flip)).exists
  obtain ⟨e, he⟩ := (dmRelativeDifferentialBaseChange hs hY hg hP y u
    (schemeStackMap G.hom) a (schemePullbackIsTwoCartesian h.flip)).exists
  exact ⟨d, e, hd, he⟩

end HodgeAtoms
