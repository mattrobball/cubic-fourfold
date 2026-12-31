module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.doubleRoofQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_span.api

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

/-- A roof of two-term quasi-isomorphisms induces a scalar-compatible additive
equivalence between quotient stacks when its pushforwards admit scalar-compatible
additive lifts. Both legs retain their prescribed fibre functors. -/
theorem exists_scalar_quotient_roof {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf O))] :
    let E := SheafOfModules.{w} (ringCatSheaf O)
    let forget := SheafOfModules.toSheaf (ringCatSheaf O)
    let Q (A : Arrow E) :=
      let d := forget.mapArrow.obj A
      abelianQuotientStack J d.left d.right d.hom
    let linear (A : Arrow E) := (moduleQuotient_linearPicard O A.hom).choose
    let push {A B : Arrow E} (f : A ⟶ B) (U : C) :=
      let l := forget.mapArrow.map f
      let res := J.overPullback AddCommGrpCat.{w} U
      QuotientObject.pushforward (J := J.over U) (res.map l.left) (res.map l.right)
        (res.map_commSq (CommSq.mk l.w.symm)).w
    let morph (A B : Arrow E) := PicardStackMorphism (Q A) (Q B)
      (fun c => (linear A).monoidal c.as.unop) (fun c => (linear B).monoidal c.as.unop)
      (fun c => (linear A).symmetric c.as.unop) (fun c => (linear B).symmetric c.as.unop)
      (fun f => (linear A).restrictionMonoidal f) (fun f => (linear B).restrictionMonoidal f)
    (∀ {A B : Arrow E} (f : A ⟶ B), IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map f) →
      ∃ F : morph A B, Nonempty (PicardStackScalarCompatibility (linear A) (linear B) F) ∧
        ∀ U : C, (F.toStrongTrans.app ⟨op U⟩).toFunctor = push f U) →
    ∀ {W A B : Arrow E} (l : W ⟶ A) (r : W ⟶ B),
      IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map l) →
      IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map r) →
      ∃ (left : Q W ⟶ Q A) (right : Q W ⟶ Q B) (H : morph A B),
        Nonempty (PicardStackScalarCompatibility (linear A) (linear B) H) ∧
        Nonempty (left ≫ H.toStrongTrans ≅ right) ∧
        ∀ U : C,
          (left.app ⟨op U⟩).toFunctor = push l U ∧
          (right.app ⟨op U⟩).toFunctor = push r U ∧
          (left.app ⟨op U⟩).toFunctor.IsEquivalence ∧
          (right.app ⟨op U⟩).toFunctor.IsEquivalence ∧
          (H.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence := by
  intro E forget Q linear push morph lifts W A B l r hl hr
  obtain ⟨F, ⟨KF⟩, hF⟩ := lifts l hl
  obtain ⟨G, ⟨KG⟩, hG⟩ := lifts r hr
  have eF (U : C) : (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence := by
    rw [hF U]
    exact double_pushforward_isEquivalence O l hl U
  have eG (U : C) : (G.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence := by
    rw [hG U]
    exact double_pushforward_isEquivalence O r hr U
  obtain ⟨H, hH, KH, ε, hε, -⟩ := PicardStackScalarCompatibility.exists_equivalence_of_span
    (linear A) (linear B) (linear W) F G eF eG KF KG
  refine ⟨F.toStrongTrans, G.toStrongTrans, H, KH, ?_, fun U =>
    ⟨hF U, hG U, eF U, eG U, hH U⟩⟩
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
    (fun f => ε.naturality f)⟩

end HodgeAtoms.Stack

