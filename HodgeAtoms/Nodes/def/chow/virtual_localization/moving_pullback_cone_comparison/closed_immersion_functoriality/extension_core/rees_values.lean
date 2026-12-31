module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_lift

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)
set_option backward.isDefEq.respectTransparency false in
/-- In the marked affine chart, pullback of base functions and conormal evaluations
gives their degree-zero and degree-one symbols in the prescribed coordinates. -/
theorem coneSpecialization_reesValues {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] {R A : Type} [CommRing R] [CommRing A]
    (f : Γ(Q, ⊤) →+* R) (J : Ideal R) (hf : IT j ≤ J.comap f)
    (l : Spec (.of J.AssociatedGraded) ⟶ (Over.mk j.normalConeToBase).left)
    (hl : l ≫ normalConeAmbientComparison j =
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f hf)) ≫
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered j.ker)).cover.f
          ⟨⊤, isAffineOpen_top Q⟩)
    (a : (Over.mk j.normalConeToBase).left ⟶ Spec (.of A)) :
    let C := Over.mk j.normalConeToBase
    let sec := fun x : ↥((IT j) ^ 1) => j.ker.sectionMk (x : Γ(Q, ⊤))
      ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
        ((pow_one (IT j)).le x.property))
    ∃ d : A →+* J.AssociatedGraded, Spec.map (CommRingCat.ofHom d) = l ≫ a ∧
      (∀ (y : A) (b : Γ(Q, ⊤)), a.appTop ((Scheme.ΓSpecIso (.of A)).inv y) =
        (C.hom ≫ j).appTop b → d y = algebraMap R J.AssociatedGraded (f b)) ∧
      (∀ (y : A) (x : ↥((IT j) ^ 1)), a.appTop ((Scheme.ΓSpecIso (.of A)).inv y) =
        normalConeSectionValue j C (𝟙 C) (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSections j.ker.sheaf ⊤ (sec x))) →
        ∃ h, d y = Ideal.AssociatedGraded.mk J 1 ⟨f x, h⟩) := by
  intro C sec

  let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered j.ker)
  let W : Q.AffineZariskiSite := ⟨⊤, isAffineOpen_top Q⟩
  let e := HodgeAtoms.normalConeAmbientGluingIso j
  have eval : ∀ (T : Over Z) (c : T ⟶ Over.mk j.normalConeToBase)
      (χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded)),
      c.left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W →
      ∀ x, normalConeSectionValue j T c (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec x))) =
        χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    intro T c χ hc x
    have h := (isNormalConeDegreeOneEmbedding_canonical j).chart_eval T c
      ⟨⊤, isAffineOpen_top Q⟩ χ hc x
    dsimp only at h
    rw [normalConeCanonicalDegreeOne_app, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [normalConeSectionValue_def, conePointSectionValue_eq]
    rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply] at h
    let v := relativeSpecSymmetricAlgebraPullbackHomEquiv j.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ Z).map j.normalConeToNormalSheafOver)
    let w := Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
      (j.pullbackSections j.ker.sheaf ⊤ (sec x))
    exact (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply T.hom v ⊤ w).symm.trans
      (h.trans (ConcreteCategory.congr_hom (T.left.presheaf.map_id (op ⊤)) _))
  have base {T : Over Z}
      (χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded)) (b : Γ(Q, ⊤)) :
      ((χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase).appTop b =
        χ.appTop ((Scheme.ΓSpecIso _).inv
          (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded b)) := by
    let α : Γ(Q, ⊤) ⟶ CommRingCat.of (IT j).AssociatedGraded :=
      CommRingCat.ofHom (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded)
    have h1 : (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩ ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase = Spec.map α ≫ Q.isoSpec.inv := by
      rw [← IsAffineOpen.fromSpec_top]
      exact Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase
        (gradedStructureMap_coequifibered j.ker) ⟨⊤, isAffineOpen_top Q⟩
    have h5 : (Spec.map α ≫ Q.isoSpec.inv).appTop = α ≫ (Scheme.ΓSpecIso _).inv := by
      rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
      exact (Scheme.ΓSpecIso_inv_naturality α).symm
    have h3 := (Category.assoc _ _ _).trans (congrArg (fun f => χ ≫ f) h1)
    refine (congrArg (fun f => f.appTop b) h3).trans ?_
    have h6 : (χ ≫ Spec.map α ≫ Q.isoSpec.inv).appTop =
        (α ≫ (Scheme.ΓSpecIso _).inv) ≫ χ.appTop := by
      rw [Scheme.Hom.comp_appTop, h5]
    exact ConcreteCategory.congr_hom h6 b
  let φ : CommRingCat.of (IT j).AssociatedGraded ⟶ CommRingCat.of J.AssociatedGraded :=
    CommRingCat.ofHom (Ideal.AssociatedGraded.map f hf)
  let χ := Spec.map φ
  let T' := Over.mk (l ≫ C.hom)
  let ν : T' ⟶ C := Over.homMk l rfl
  have hχ : ν.left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W := by
    rw [normalConeAmbientGluingIso_spec]
    exact hl
  let d := Spec.preimage (l ≫ a)
  have hd := Spec.map_preimage (l ≫ a)
  have read (y : A) (z : (IT j).AssociatedGraded)
      (h : l.appTop (a.appTop ((Scheme.ΓSpecIso (.of A)).inv y)) =
        χ.appTop ((Scheme.ΓSpecIso _).inv z)) :
      d y = Ideal.AssociatedGraded.map f hf z := by
    apply (Scheme.ΓSpecIso (.of J.AssociatedGraded)).commRingCatIsoToRingEquiv.symm.injective
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality d) y).trans ?_
    rw [show Spec.map d = l ≫ a from hd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    refine h.trans ?_
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) z).symm
  refine ⟨d.hom, hd, ?_, ?_⟩
  · intro y b eq
    rw [← Ideal.AssociatedGraded.map_algebraMap f hf b]
    apply read
    rw [eq]
    obtain ⟨m, hm, hbase, -⟩ := normalConeAmbientComparison_spec j
    have hb : normalConeAmbientComparison j ≫ D.toBase = j.normalConeToBase ≫ j := by
      rw [← hbase, reassoc_of% hm]
      exact congrArg (fun k => k ≫ j) (Over.w (eqToIso (normalConeOverEqAmbientRelSpec j)).hom)
    have ht : (χ ≫ D.cover.f W) ≫ D.toBase = l ≫ C.hom ≫ j :=
      (congrArg (· ≫ D.toBase) hl.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) hb))
    refine Eq.trans ?_ (base (T := T') χ b)
    refine Eq.trans ?_ (congrArg (fun k => k.appTop b) ht.symm)
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop l (C.hom ≫ j)) b).symm
  · intro y x eq
    refine ⟨Ideal.map_mem_pow_of_le_comap f hf x.property, ?_⟩
    refine Eq.trans (read y (Ideal.AssociatedGraded.mk _ 1 x) ?_)
      (Ideal.AssociatedGraded.map_mk f hf x)
    rw [eq]
    have hh := normalConeSectionValue_comp j ν (𝟙 C)
      (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (sec x)))
    rw [Category.comp_id] at hh
    exact hh.symm.trans (eval T' ν χ hχ x)

end HodgeAtoms.Stack
