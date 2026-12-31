module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_forget
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.comparison_exists.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_trivial_torsor_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class.total.point_class

public section

universe u v w t

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A cochain complex in degrees zero and one is isomorphic to the two-term complex of its differential, by an isomorphism
which is the identity on the term in degree one. -/
theorem exists_double_iso {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 1] :
    ∃ e : (cochainDoubleFunctor A 0).obj (Arrow.mk (K.d 0 1)) ≅ K,
      doubleInclusion (Arrow.mk (K.d 0 1)) ≫ e.hom.f 1 = 𝟙 (K.X 1) := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let ε : HomologicalComplex.double (K.d 0 1) h01 ⟶ K :=
    HomologicalComplex.mkHomFromDouble h01 (by decide) (𝟙 (K.X 0)) (𝟙 (K.X 1))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (fun j hj => (K.isZero_of_isStrictlyLE 1 j (by have : (1 : ℤ) + 1 = j := hj; omega)).eq_of_tgt _ _)
  have h₀ : ε.f 0 = (HomologicalComplex.doubleXIso₀ (K.d 0 1) h01).hom ≫ 𝟙 (K.X 0) :=
    HomologicalComplex.mkHomFromDouble_f₀ h01 (by decide) _ _ _ _
  have h₁ : ε.f 1 = (HomologicalComplex.doubleXIso₁ (K.d 0 1) h01 (by decide)).hom ≫ 𝟙 (K.X 1) :=
    HomologicalComplex.mkHomFromDouble_f₁ h01 (by decide) _ _ _ _
  have hi : ∀ n, IsIso (ε.f n) := fun n => by
    by_cases n0 : n = 0
    · subst n0
      rw [h₀]
      infer_instance
    by_cases n1 : n = 1
    · subst n1
      rw [h₁]
      infer_instance
    have z₁ := HomologicalComplex.isZero_double_X (K.d 0 1) h01 n n0 n1
    have z₂ : IsZero (K.X n) := by
      rcases lt_or_gt_of_ne n0 with h | h
      · exact K.isZero_of_isStrictlyGE 0 n (by omega)
      · exact K.isZero_of_isStrictlyLE 1 n (by omega)
    exact ⟨0, z₁.eq_of_src _ _, z₂.eq_of_src _ _⟩
  have : IsIso ε := HomologicalComplex.Hom.isIso_of_components ε
  let E := asIso ε
  refine ⟨E, ?_⟩
  change doubleInclusion (Arrow.mk (K.d 0 1)) ≫ ε.f 1 = _
  rw [h₁, Category.comp_id, doubleInclusion_eq]
  exact Iso.inv_hom_id _

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (F : A ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Let `F` be an exact functor to sheaves of abelian groups and `K` a complex in degrees zero and one representing `Z`.
Every section of the term of `F K` in degree one is the class of a point of the Picard stack of `F Z`. -/
theorem exists_picardPointClass_of_section (K : CochainComplex A ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE 1]
    (hd : 𝟙 (K.X 1) ≫ K.d 1 2 = 0) {Z : DerivedCategory A} (i : DerivedCategory.Q.obj K ≅ Z)
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (hP : IsPicardStackOf (F.mapDerivedCategory.obj Z) Pic)
    (W : C) (b : (F.obj (K.X 1)).obj.obj (op W)) :
    ∃ (z : Pic.CoGrothendieck) (ρ : z.base ≅ W),
      picardPointClass (F.mapDerivedCategory.obj Z) hP z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj (F.mapDerivedCategory.obj Z)).obj.map ρ.hom.op
          (((F.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Z).hom.app (op W)
            ((F.map (derivedCycleClass K (𝟙 (K.X 1)) hd ≫ (DerivedCategory.homologyFunctor A 1).map i.hom)).hom.app
              (op W) b)) := by
  obtain ⟨e, he⟩ := exists_double_iso K
  let a : Arrow A := Arrow.mk (K.d 0 1)
  let r : DerivedCategory.Q.obj ((cochainDoubleFunctor A 0).obj a) ≅ Z := DerivedCategory.Q.mapIso e ≪≫ i
  have hPic : Pic = picardStackOfDerivedComplex J (F.mapDerivedCategory.obj Z) :=
    ((isPicardStackOf_iff _ _).mp hP).trans ((isPicardStackOf_iff _ _).mp (isPicardStackOf_of_eq _ rfl)).symm
  subst hPic
  obtain ⟨cmp, hc⟩ := exists_isTwoTermDerivedPicardComparison J (F.map a.hom) (F.mapDerivedCategory.obj Z)
    (derivedTwoTermRestrictionIso F 0 (Iso.refl (F.mapArrow.obj a)) ≪≫ F.mapDerivedCategory.mapIso r)
  obtain ⟨χ, ⟨hχ⟩⟩ := abelianQuotient_trivialTorsorChart J (F.obj a.left) (F.obj a.right) (F.map a.hom)
  let P := (F.obj a.right).obj ⋙ forget AddCommGrpCat
  let y : (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} P).comp
        (catObjectULift.{max u v})).comp (catULift.{max u v})).CoGrothendieck :=
    ⟨W, (show ULift.{max u v} ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} P).obj ⟨op W⟩) from
      ULift.up ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op W)).symm b))⟩
  let M := Pseudofunctor.CoGrothendieck.map χ ⋙ Pseudofunctor.CoGrothendieck.map cmp.hom
  have hr : r.hom ≫ 𝟙 Z = DerivedCategory.Q.map e.hom ≫ i.hom := Category.comp_id r.hom
  have h := IsTwoTermDerivedPicardComparison.pointClass_total_of_realization F a r (𝟙 Z) e.hom i.hom
    hr (𝟙 (K.X 1)) hd (𝟙 (K.X 1)) ((Category.comp_id _).trans he.symm) hc rfl hP cmp.hom HEq.rfl χ hχ
    M (𝟭 _) (Iso.refl _) y b rfl
  rw [F.mapDerivedCategory.map_id, CategoryTheory.Functor.map_id, markedForgetClass F K _ hd i.hom] at h
  refine ⟨M.obj y, Iso.refl _, ?_⟩
  have one : ∀ (H : Sheaf J AddCommGrpCat.{w}) (V : C) (s : H.obj.obj (op V)), H.obj.map (𝟙 V).op s = s := fun H V s =>
    ConcreteCategory.congr_hom (H.obj.map_id _) s
  refine Eq.trans ?_ (one _ _ _).symm
  refine h.trans ?_
  refine congrArg (fun s => ((F.map (derivedCycleClass K (𝟙 (K.X 1)) hd ≫ (DerivedCategory.homologyFunctor A 1).map i.hom) ≫
    (F.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Z).hom.app (op W)) s) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun q => q.hom) (F.map_id (K.X 1))) (op W)) _).trans
    (one _ _ _)

end HodgeAtoms.Stack
