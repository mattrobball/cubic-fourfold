module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.def.stack_layer.pseudofunctor_shrink_homs

public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false in
/-- The underlying scheme automorphism has finite order when the
corresponding vertical endomorphism of a pointed family does. -/
theorem bigJFixed_curve_period {n : ℕ} {B : Scheme.{0}} (z : Family n B)
    {C : Scheme.{0}} (φ : C ⟶ C)
    (e : yoneda.obj C ≅ (familyOf z).space.left.obj)
    (a : z ⟶ ((markedCurveStack n).map (𝟙 (⟨op B⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ))).toFunctor.obj z)
    (h : IsOfFinOrder (End.of (a ≫ ((markedCurveStack n).mapId ⟨op B⟩).hom.toNatTrans.app z)))
    (q : e.hom ≫ (familyHom a).left.hom ≫ pullback.fst (familyOf z).space.hom.hom
      (yoneda.map (𝟙 B)) ≫ e.inv = yoneda.map φ) : IsOfFinOrder (End.of φ) := by
  let m := End.of (a ≫ ((markedCurveStack n).mapId ⟨op B⟩).hom.toNatTrans.app z)
  have hu : (familyHom (((markedCurveStack n).mapId ⟨op B⟩).hom.toNatTrans.app z)).left.hom =
      pullback.fst (familyOf z).space.hom.hom (yoneda.map (𝟙 B)) := by
    unfold familyHom
    erw [shrinkHoms_inverse_map_functor_map]
    rfl
  have he : yoneda.map φ ≫ e.hom = e.hom ≫ (familyHom m.asHom).left.hom := by
    rw [← q,Category.assoc,Category.assoc,Category.assoc,e.inv_hom_id,Category.comp_id]
    dsimp only [m,End.of]
    rw [familyHom_comp]
    erw [← hu]
    rfl
  obtain ⟨r,hr,hrm⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hp (i : ℕ) : yoneda.map ((End.of φ)^i).asHom ≫ e.hom =
      e.hom ≫ (familyHom (m^i).asHom).left.hom := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero]
      change yoneda.map (𝟙 C) ≫ e.hom = e.hom ≫ (familyHom (𝟙 z)).left.hom
      rw [yoneda.map_id,Category.id_comp,familyHom_id]
      exact (Category.comp_id _).symm
    | succ i ih =>
      rw [pow_succ,pow_succ]
      change yoneda.map (φ ≫ ((End.of φ)^i).asHom) ≫ e.hom =
        e.hom ≫ (familyHom (m.asHom ≫ (m^i).asHom)).left.hom
      rw [Functor.map_comp,Category.assoc,ih,← Category.assoc,he,Category.assoc,familyHom_comp m.asHom (m^i).asHom]
      rfl
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,End.ext (yoneda.map_injective ((cancel_mono e.hom).mp ?_))⟩
  change m ^ r = 1 at hrm
  rw [hp,hrm]
  simpa only [pow_zero] using (hp 0).symm
end HodgeAtoms
