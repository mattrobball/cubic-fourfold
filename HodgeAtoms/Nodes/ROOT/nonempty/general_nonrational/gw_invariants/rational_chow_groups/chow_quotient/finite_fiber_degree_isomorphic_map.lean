module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso
import Hironaka.Scheme.Smooth.ExceptionalBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "stack_finite_fiber_degree_isomorphic_map"]
theorem finitePointFiberDegree_isomorphic_map {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}}
    {p p' : StackInGroupoids.Hom S X}
    {r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X}
    (hp : Nonempty
      ((show S.toSchPseudofunctor ⟶ X.toSchPseudofunctor from p) ≅
        (show S.toSchPseudofunctor ⟶ X.toSchPseudofunctor from p'))) :
    finitePointFiberDegree p r = finitePointFiberDegree p' r := by
  classical
  rcases hp with ⟨hp⟩
  unfold finitePointFiberDegree
  have hiff :
      (∃ (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ↔
      (∃ (R : SpaceRep p' r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) := by
    constructor
    · rintro ⟨R, T, e, hfin⟩
      let P : BaseHomProperty.{u} := fun {Z : SchemePresheaf.{u}}
          {B : Scheme.{u}} (g : Z ⟶ yoneda.obj B) =>
        ∃ (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ Z),
          IsFinite (yoneda.preimage (e'.hom ≫ g))
      obtain ⟨R', hfin'⟩ := SpaceRep.iso_congr (P := P) hp R ⟨T, e, hfin⟩
      exact ⟨R', hfin'⟩
    · rintro ⟨R, T, e, hfin⟩
      let P : BaseHomProperty.{u} := fun {Z : SchemePresheaf.{u}}
          {B : Scheme.{u}} (g : Z ⟶ yoneda.obj B) =>
        ∃ (T' : Scheme.{u}) (e' : yoneda.obj T' ≅ Z),
          IsFinite (yoneda.preimage (e'.hom ≫ g))
      obtain ⟨R', hfin'⟩ := SpaceRep.iso_congr (P := P) hp.symm R ⟨T, e, hfin⟩
      exact ⟨R', hfin'⟩
  by_cases h₁ : ∃ (R : SpaceRep p r) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  · by_cases h₂ : ∃ (R : SpaceRep p' r) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
    · let R₁ := h₁.choose
      let T₁ := h₁.choose_spec.choose
      let e₁ := h₁.choose_spec.choose_spec.choose
      let R₂ := h₂.choose
      let T₂ := h₂.choose_spec.choose
      let e₂ := h₂.choose_spec.choose_spec.choose
      have hfin₁ : IsFinite (yoneda.preimage (e₁.hom ≫ R₁.toBase)) :=
        h₁.choose_spec.choose_spec.choose_spec
      have hfin₂ : IsFinite (yoneda.preimage (e₂.hom ≫ R₂.toBase)) :=
        h₂.choose_spec.choose_spec.choose_spec
      let d₁ := (yoneda.preimage (e₁.hom ≫ R₁.toBase)).finrank
        (IsLocalRing.closedPoint F)
      let P : BaseHomProperty.{u} := fun {Z : SchemePresheaf.{u}}
          {B : Scheme.{u}} (g : Z ⟶ yoneda.obj B) =>
        ∃ (hB : B = Spec (CommRingCat.of F)) (T' : Scheme.{u})
          (e' : yoneda.obj T' ≅ Z),
          IsFinite (yoneda.preimage
            (e'.hom ≫ g ≫ eqToHom (congrArg yoneda.obj hB))) ∧
            (yoneda.preimage (e'.hom ≫ g ≫ eqToHom (congrArg yoneda.obj hB))).finrank
              (IsLocalRing.closedPoint F) = d₁
      have hP : P R₁.toBase := by
        refine ⟨rfl, T₁, e₁, hfin₁, ?_⟩
        simp [d₁]
      obtain ⟨R₁', ⟨hB, T₁', e₁', hfin₁', hrank₁⟩⟩ :=
        SpaceRep.iso_congr (P := P) hp R₁ hP
      cases hB
      simp only [eqToHom_refl, Category.comp_id] at hfin₁' hrank₁
      obtain ⟨isoR, hisoR⟩ := space_representation_iso_over_base R₁' R₂
      let isoY : yoneda.obj T₁' ≅ yoneda.obj T₂ := e₁' ≪≫ isoR ≪≫ e₂.symm
      let isoT : T₁' ≅ T₂ := yoneda.preimageIso isoY
      let g₁ : T₁' ⟶ Spec (CommRingCat.of F) :=
        yoneda.preimage (e₁'.hom ≫ R₁'.toBase)
      let g₂ : T₂ ⟶ Spec (CommRingCat.of F) :=
        yoneda.preimage (e₂.hom ≫ R₂.toBase)
      have hcomm : isoT.hom ≫ g₂ = g₁ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
        have hisoT : yoneda.map isoT.hom = isoY.hom := yoneda.map_preimage isoY.hom
        rw [hisoT]
        dsimp only [isoY]
        erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, hisoR]
      have hFlat₂ : Flat g₂ := AlgebraicGeometry.flat_of_field g₂
      have hOverIso : Nonempty (Over.mk g₁ ≅ Over.mk g₂) :=
        ⟨Over.isoMk isoT hcomm⟩
      have : IsFinite (Over.mk g₂).hom := hfin₂
      have : Flat (Over.mk g₂).hom := hFlat₂
      have hrank₂ := congrFun (TauCeti.finrank_eq_of_nonempty_iso_over hOverIso)
        (IsLocalRing.closedPoint F)
      simp only [dif_pos h₁, dif_pos h₂]
      change d₁ = (yoneda.preimage (e₂.hom ≫ R₂.toBase)).finrank
        (IsLocalRing.closedPoint F)
      calc
        d₁ = g₁.finrank (IsLocalRing.closedPoint F) := hrank₁.symm
        _ = g₂.finrank (IsLocalRing.closedPoint F) := hrank₂
        _ = (yoneda.preimage (e₂.hom ≫ R₂.toBase)).finrank
            (IsLocalRing.closedPoint F) := rfl
    · exact False.elim (h₂ (hiff.1 h₁))
  · by_cases h₂ : ∃ (R : SpaceRep p' r) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
    · exact False.elim (h₁ (hiff.2 h₂))
    · simp [h₁, h₂]

end HodgeAtoms.Stack
