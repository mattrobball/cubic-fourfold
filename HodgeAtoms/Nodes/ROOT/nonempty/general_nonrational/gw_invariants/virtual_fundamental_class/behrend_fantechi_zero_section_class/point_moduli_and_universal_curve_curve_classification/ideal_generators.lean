module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public section
open CategoryTheory AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- An isomorphism between two ideal sheaves takes the function one, off the support of the
second, to a generator of the first. -/
theorem section_eq_mul_generator_of_iso {X : Scheme.{u}} {I J : X.IdealSheafData}
    (e : I.sheaf ≅ J.sheaf) (U : X.Opens) (hU : U ≤ J.support.compl) (s : Γ(X, U))
    (hs : s ∈ I.sections U) :
    s = HMul.hMul (α := Γ(X, U)) (β := Γ(X, U)) (γ := Γ(X, U))
      (Scheme.Modules.Hom.app J.sheafι U (e.hom.app U (I.sectionMk s hs)))
      (Scheme.Modules.Hom.app I.sheafι U (e.inv.app U
        (J.sectionMk 1 ((J.one_mem_sections_iff_le_support_compl U).2 hU)))) := by
  let r : Γ(X, U) := Scheme.Modules.Hom.app J.sheafι U (e.hom.app U (I.sectionMk s hs))
  have h1 : (1 : Γ(X, U)) ∈ J.sections U := (J.one_mem_sections_iff_le_support_compl U).2 hU
  have hr : r • J.sectionMk 1 h1 = e.hom.app U (I.sectionMk s hs) := by
    apply J.sheafι_app_injective U
    rw [J.smul_sectionMk, J.sheafι_app_sectionMk, mul_one]
  have hs' : I.sectionMk s hs = r • e.inv.app U (J.sectionMk 1 h1) := by
    rw [← Scheme.Modules.Hom.app_smul, hr, ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
    rfl
  have := congrArg (Scheme.Modules.Hom.app I.sheafι U) hs'
  rw [I.sheafι_app_sectionMk] at this
  exact this.trans (Scheme.Modules.Hom.app_smul _ _ _)

/-- An isomorphism between two ideal sheaves gives a generator of each off the support of the
other, and the two generators are inverse to each other off both supports. -/
theorem exists_inverse_generators {X : Scheme.{u}} {I J : X.IdealSheafData}
    (e : I.sheaf ≅ J.sheaf) :
    ∃ t ∈ I.sections J.support.compl, ∃ w ∈ J.sections I.support.compl,
      X.presheaf.map (homOfLE (inf_le_left : J.support.compl ⊓ I.support.compl ≤ _)).op t *
        X.presheaf.map (homOfLE (inf_le_right : J.support.compl ⊓ I.support.compl ≤ _)).op w = 1 ∧
      (∀ (U : X.Opens) (h : U ≤ J.support.compl), ∀ s ∈ I.sections U,
        ∃ r, s = r * X.presheaf.map (homOfLE h).op t) ∧
      ∀ (U : X.Opens) (h : U ≤ I.support.compl), ∀ s ∈ J.sections U,
        ∃ r, s = r * X.presheaf.map (homOfLE h).op w := by
  have key {I J : X.IdealSheafData} (e : I.sheaf ≅ J.sheaf) {U V : X.Opens} (h : U ≤ V)
      (hV : V ≤ J.support.compl) :
      X.presheaf.map (homOfLE h).op (Scheme.Modules.Hom.app I.sheafι V
        (e.inv.app V (J.sectionMk 1 ((J.one_mem_sections_iff_le_support_compl V).2 hV)))) =
      Scheme.Modules.Hom.app I.sheafι U
        (e.inv.app U (J.sectionMk 1
          ((J.one_mem_sections_iff_le_support_compl U).2 (h.trans hV)))) := by
    rw [← I.sheafι_app_map]
    congr 1
    have n := ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality (homOfLE h).op)
      (J.sectionMk 1 ((J.one_mem_sections_iff_le_support_compl V).2 hV))
    refine n.symm.trans ?_
    change e.inv.app U (J.sheaf.presheaf.map (homOfLE h).op _) = _
    congr 1
    apply J.sheafι_app_injective U
    rw [J.sheafι_app_map, J.sheafι_app_sectionMk, J.sheafι_app_sectionMk, map_one]
  refine ⟨_, I.sheafι_app_mem _ (e.inv.app _ (J.sectionMk 1
      ((J.one_mem_sections_iff_le_support_compl _).2 le_rfl))), _,
    J.sheafι_app_mem _ (e.hom.app _ (I.sectionMk 1
      ((I.one_mem_sections_iff_le_support_compl _).2 le_rfl))), ?_, ?_, ?_⟩
  · refine (congrArg₂ (fun a b : Γ(X, J.support.compl ⊓ I.support.compl) => a * b)
      (key e inf_le_left le_rfl) (key e.symm inf_le_right le_rfl)).trans ?_
    have h1 : (1 : Γ(X, J.support.compl ⊓ I.support.compl)) ∈
        I.sections (J.support.compl ⊓ I.support.compl) :=
      (I.one_mem_sections_iff_le_support_compl _).2 inf_le_right
    exact (mul_comm _ _).trans (section_eq_mul_generator_of_iso e
      (J.support.compl ⊓ I.support.compl) inf_le_left 1 h1).symm
  · intro U h s hs
    let r : Γ(X, U) := Scheme.Modules.Hom.app J.sheafι U (e.hom.app U (I.sectionMk s hs))
    exact ⟨r, (section_eq_mul_generator_of_iso e U h s hs).trans
      (congrArg (fun a : Γ(X, U) => r * a) (key e h le_rfl).symm)⟩
  · intro U h s hs
    let r : Γ(X, U) := Scheme.Modules.Hom.app I.sheafι U (e.symm.hom.app U (J.sectionMk s hs))
    exact ⟨r, (section_eq_mul_generator_of_iso e.symm U h s hs).trans
      (congrArg (fun a : Γ(X, U) => r * a) (key e.symm h le_rfl).symm)⟩
end HodgeAtoms
