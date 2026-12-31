module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedSliceUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.chartDerivedComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_underlying
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public noncomputable section
open CategoryTheory Opposite Bicategory HomologicalComplex
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option backward.isDefEq.respectTransparency false

universe w
variable {E : Type*} [Category* E] [Abelian E]

/-- A map between two-term complexes in the derived category has an arrow roof. -/
theorem double_map_roof [HasDerivedCategory.{w} E] (A B : Arrow E) :
    let D := cochainDoubleFunctor E 0
    let F := D ⋙ DerivedCategory.Q
    ∀ (f : F.obj A ⟶ F.obj B),
      ∃ (W : Arrow E) (l : W ⟶ A) (r : W ⟶ B),
        IsIso (F.map l) ∧ F.map l ≫ f = F.map r := by
  intro D F f
  have ge (d : Arrow E) : (D.obj d).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      isZero_double_X d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i (by omega) (by omega)
  have le : (D.obj A).IsStrictlyLE 1 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      isZero_double_X A.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i (by omega) (by omega)
  obtain ⟨K, h₀, h₁, s, hs, g, h⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE
      (X := D.obj A) (Y := D.obj B) 0 1 f
  obtain ⟨W, e, lift⟩ := double_presentation_with_maps K
  obtain ⟨l, hl⟩ := lift A s
  obtain ⟨r, hr⟩ := lift B g
  have il : IsIso (F.map l) := by
    change IsIso (DerivedCategory.Q.map (D.map l))
    rw [hl, Functor.map_comp]
    infer_instance
  have fac : F.map l ≫ f = F.map r := by
    change DerivedCategory.Q.map (D.map l) ≫ f = DerivedCategory.Q.map (D.map r)
    rw [hl, hr, Functor.map_comp, Functor.map_comp, h, Category.assoc, IsIso.hom_inv_id_assoc]
  exact ⟨W, l, r, il, fac⟩

variable {C : Type 1} [SmallCategory C] (J : GrothendieckTopology C)
    [∀ W : C, HasWeakSheafify (J.over W) (Type 1)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type 1)]

set_option quotPrecheck false in
local notation "Arr" => Arrow (Sheaf J AddCommGrpCat.{1})
local notation "Q(" a ")" => abelianQuotientStack J (Arrow.left a) (Arrow.right a) (Arrow.hom a)
set_option quotPrecheck false in
local notation "push(" f ")" => (additiveQuotientPushforward J f).toStrongTrans
set_option quotPrecheck false in
local notation "D" => (cochainDoubleFunctor (Sheaf J AddCommGrpCat.{1}) 0 ⋙ DerivedCategory.Q)

/-- Pushforward along a composite of squares is isomorphic to successive pushforward. -/
theorem quotientPushCompIso {a b c : Arr} (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty ((show Q(a) ⟶ Q(c) from push(f ≫ g)) ≅ push(f) ≫ push(g)) := by
  obtain ⟨m, hm, -⟩ := IsAdditiveQuotientPushforward.isIsomorphic_comp rfl
    (additiveQuotientPushforward_spec J f) (additiveQuotientPushforward_spec J g)
    (additiveQuotientPushforward_spec J (f ≫ g))
  exact iso_of_modification_isIso_app m hm

variable [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{2} (Sheaf J AddCommGrpCat.{1})]

/-- Squares inducing the same derived morphism have isomorphic pushforwards. -/
theorem quotientPushDerivedCongr {a b : Arr} (f g : a ⟶ b) (h : (D).map f = (D).map g) :
    Nonempty ((show Q(a) ⟶ Q(b) from push(f)) ≅ push(g)) := by
  have hi : IsIso ((D).map (𝟙 a)) := by rw [(D).map_id]; infer_instance
  refine quotientRoofComparisonIso J (𝟙 a) f (𝟙 a) g hi hi ?_
    (additiveQuotientPushforward_spec J _) (additiveQuotientPushforward_spec J _)
    (additiveQuotientPushforward_spec J _) (additiveQuotientPushforward_spec J _) _ _ ?_ ?_
  · exact congrArg (fun x => inv ((D).map (𝟙 a)) ≫ x) h
  · have e := quotientPushCompIso J (𝟙 a) f
    rw [Category.id_comp] at e
    exact ⟨e.some.symm⟩
  · have e := quotientPushCompIso J (𝟙 a) g
    rw [Category.id_comp] at e
    exact ⟨e.some.symm⟩

/-- Paste an isomorphism of roof legs with a comparison on the right. -/
theorem pasteRoofPrecomp {B : Type*} [Bicategory B] {a b x y z : B}
    (p : z ⟶ y) (s : y ⟶ a) (t : z ⟶ x) (l : x ⟶ a) (r : x ⟶ b) (c : a ⟶ b)
    {u v : z ⟶ a} {m : z ⟶ b}
    (i : Nonempty (u ≅ p ≫ s)) (j : Nonempty (u ≅ v)) (k : Nonempty (v ≅ t ≫ l))
    (h : Nonempty (l ≫ c ≅ r)) (e : Nonempty (m ≅ t ≫ r)) :
    Nonempty (p ≫ s ≫ c ≅ m) :=
  ⟨(α_ p s c).symm ≪≫ whiskerRightIso (i.some.symm ≪≫ j.some ≪≫ k.some) c ≪≫
    α_ t l c ≪≫ whiskerLeftIso t h.some ≪≫ e.some.symm⟩

/-- Pulling a comparison back along a square of arrows gives a roof for the composite. -/
theorem quotientRoofPrecomp {a b x y : Arr} (l : x ⟶ a) (r : x ⟶ b) (s : y ⟶ a)
    (hl : IsIso ((D).map l)) (c : Q(a) ⟶ Q(b))
    (hc : Nonempty (push(l) ≫ c ≅ push(r))) :
    ∃ (z : Arr) (p : z ⟶ y) (q : z ⟶ b), IsIso ((D).map p) ∧
      (D).map p ≫ (D).map s ≫ inv ((D).map l) ≫ (D).map r = (D).map q ∧
      Nonempty (push(p) ≫ push(s) ≫ c ≅ push(q)) := by
  obtain ⟨z, p, t, hp, ht⟩ := double_map_roof y x ((D).map s ≫ inv ((D).map l))
  have eq : (D).map (p ≫ s) = (D).map (t ≫ l) := by
    rw [(D).map_comp, (D).map_comp, ← ht, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨z, p, t ≫ r, hp, ?_, ?_⟩
  · rw [(D).map_comp, ← ht, Category.assoc, Category.assoc]
  · exact pasteRoofPrecomp (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2})
      push(p) push(s) push(t) push(l) push(r) c
      (quotientPushCompIso J p s) (quotientPushDerivedCongr J _ _ eq)
      (quotientPushCompIso J t l) hc (quotientPushCompIso J t r)

end HodgeAtoms.Stack.CotangentLocal
