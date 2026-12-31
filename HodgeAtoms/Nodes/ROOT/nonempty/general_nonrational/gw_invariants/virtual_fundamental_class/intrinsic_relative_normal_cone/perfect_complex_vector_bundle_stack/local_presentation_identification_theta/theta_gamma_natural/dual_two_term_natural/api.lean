module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.pre_arrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import all TauCeti.Algebra.Homology.CochainComplex.ScaleDifferential
import all Mathlib.Algebra.Homology.CochainComplexOpposite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Naturality of the identification of the signed dual of a two-term complex with
the transpose of its differential. -/
theorem sheafCochainDualTwoTermIsoNatural
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    {P Q : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (g : P ⟶ Q)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i))
    (hQ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (Q.X i)) :
    (sheafCochainDual R).map g.op ≫
        (sheafCochainDualTwoTermIso R P hP).hom =
      (sheafCochainDualTwoTermIso R Q hQ).hom ≫
        (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
          (Arrow.homMk
            (f := Arrow.mk ((MonoidalClosed.pre (Q.d (-1) 0)).app
              (SheafOfModules.unit (ringCatSheaf R))))
            (g := Arrow.mk ((MonoidalClosed.pre (P.d (-1) 0)).app
              (SheafOfModules.unit (ringCatSheaf R))))
            ((MonoidalClosed.pre (g.f 0)).app (SheafOfModules.unit (ringCatSheaf R)))
            ((MonoidalClosed.pre (g.f (-1))).app (SheafOfModules.unit (ringCatSheaf R)))
            (by
              have h := congrArg (fun t => MonoidalClosed.pre t) (g.comm (-1) 0)
              simp only [MonoidalClosed.pre_map] at h
              exact congrArg (fun τ => τ.app (SheafOfModules.unit (ringCatSheaf R))) h.symm)) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let s : Arrow.mk ((MonoidalClosed.pre (Q.d (-1) 0)).app
        (SheafOfModules.unit (ringCatSheaf R)))
      ⟶ Arrow.mk ((MonoidalClosed.pre (P.d (-1) 0)).app
        (SheafOfModules.unit (ringCatSheaf R))) :=
    Arrow.homMk
      ((MonoidalClosed.pre (g.f 0)).app (SheafOfModules.unit (ringCatSheaf R)))
      ((MonoidalClosed.pre (g.f (-1))).app (SheafOfModules.unit (ringCatSheaf R)))
      (by
        have h := congrArg (fun t => MonoidalClosed.pre t) (g.comm (-1) 0)
        simp only [MonoidalClosed.pre_map] at h
        exact congrArg (fun τ => τ.app (SheafOfModules.unit (ringCatSheaf R))) h.symm)
  change (sheafCochainDual R).map g.op ≫
      (sheafCochainDualTwoTermIso R P hP).hom =
    (sheafCochainDualTwoTermIso R Q hQ).hom ≫
      (cochainDoubleFunctor A 0).map s
  have hs_left : s.left =
      (MonoidalClosed.pre (g.f 0)).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  have hs_right : s.right =
      (MonoidalClosed.pre (g.f (-1))).app (SheafOfModules.unit (ringCatSheaf R)) := rfl
  let d0P : ((sheafCochainDual R).obj (op P)).X 0 ≅
      (MonoidalClosed.internalHom.obj (op (P.X 0))).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 0
  let d0Q : ((sheafCochainDual R).obj (op Q)).X 0 ≅
      (MonoidalClosed.internalHom.obj (op (Q.X 0))).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 0
  let d1P : ((sheafCochainDual R).obj (op P)).X 1 ≅
      (MonoidalClosed.internalHom.obj (op (P.X (-1)))).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 1
  let d1Q : ((sheafCochainDual R).obj (op Q)).X 1 ≅
      (MonoidalClosed.internalHom.obj (op (Q.X (-1)))).obj (SheafOfModules.unit (ringCatSheaf R)) :=
    CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 1
  apply HomologicalComplex.to_double_hom_ext
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    rw [sheafCochainDualTwoTermIso_hom_f_zero R Q hQ,
      sheafCochainDualTwoTermIso_hom_f_zero R P hP]
    rw [cochainDoubleFunctor_map_f0_mk 0 s]
    have hmap0 :
        ((sheafCochainDual R).map g.op).f 0 ≫ d0P.hom =
          d0Q.hom ≫ (MonoidalClosed.pre (g.f 0)).app
            (SheafOfModules.unit (ringCatSheaf R)) := by
      have h := sheafCochainDual_map_degree R g 0
      simp at h
      exact h
    rw [← Category.assoc, hmap0, hs_left]
    simp only [d0Q, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    rw [sheafCochainDualTwoTermIso_hom_f_one R Q hQ,
      sheafCochainDualTwoTermIso_hom_f_one R P hP]
    rw [cochainDoubleFunctor_map_f1_zero_mk s]
    have hmap1 :
        ((sheafCochainDual R).map g.op).f 1 ≫ d1P.hom =
          d1Q.hom ≫ (MonoidalClosed.pre (g.f (-1))).app
            (SheafOfModules.unit (ringCatSheaf R)) := by
      have h := sheafCochainDual_map_degree R g (-1)
      simp at h
      exact h
    rw [Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    rw [← Category.assoc, hmap1, hs_right]
    simp only [d1Q, Category.assoc, Iso.inv_hom_id_assoc]

end HodgeAtoms
