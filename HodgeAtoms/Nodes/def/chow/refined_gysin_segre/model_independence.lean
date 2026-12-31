module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_expression_flat_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The Segre expression `p_* (c₁(L)^e ∩ p^* γ)` commutes with transport of the degree of `γ`. -/
private theorem segreExpression_reindex {K : Type u} [Field K]
    {W P : StackOver (Spec (CommRingCat.of K))} (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P) (p : StackOver.Hom P W) (hp : IsProperMorphismDMStacks hP hW p)
    (hf : IsFlatMorphismDMStacks p.left) (d : ℕ) (hd : IsPureRelativeDimensionDMStacks p.left d)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    (e : ℕ) {m k : ℤ} (h : m = k) (h' : m + (d : ℤ) - (e : ℤ) = k + (d : ℤ) - (e : ℤ))
    (γ : rationalChowGroup W.X m) :
    chowProperPushforward K _ hP hW p hp (firstChernChowOperationIter P hP L e (k + (d : ℤ))
        (rationalChowFlatPullback hP hW p hf d hd k (rationalChowReindex h γ))) =
      rationalChowReindex h' (chowProperPushforward K _ hP hW p hp
        (firstChernChowOperationIter P hP L e (m + (d : ℤ))
          (rationalChowFlatPullback hP hW p hf d hd m γ))) := by
  subst h
  exact (congrArg (fun y => chowProperPushforward K _ hP hW p hp
    (firstChernChowOperationIter P hP L e (m + (d : ℤ))
      (rationalChowFlatPullback hP hW p hf d hd m y))) (rationalChowReindex_rfl γ)).trans
    (rationalChowReindex_rfl _).symm

/-- An invertible modification from `f` to `g`, as an isomorphism from `f` to `g ≫ 𝟙 B`. -/
private noncomputable def isoCompIdOfModification {A B : SchPseudofunctor.{u}} {f g : A ⟶ B}
    (i : Pseudofunctor.StrongTrans.Modification f g) (hi : ∀ U, IsIso (i.app U)) :
    f ≅ g ≫ 𝟙 B :=
  Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun h => i.naturality h) ≪≫
    (Bicategory.rightUnitor g).symm

/-- The components of an invertible modification are invertible. -/
private theorem isIso_modification_app {A B : SchPseudofunctor.{u}} {f g : A ⟶ B} (e : f ≅ g)
    (U : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsIso (e.hom.as.app U) := by
  rw [← Pseudofunctor.StrongTrans.isoApp_hom]
  infer_instance

/-- Two models `p : P ⟶ W` and `p' : P' ⟶ W` with lines `L` and `M` that correspond under an
equivalence over `W` give the same Segre expression. -/
theorem segreExpression_eq_of_equiv {K : Type u} [Field K]
    {W P P' : StackOver (Spec (CommRingCat.of K))} (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P) (hP' : IsSeparatedDMFiniteType P')
    (p : StackOver.Hom P W) (p' : StackOver.Hom P' W) (d : ℕ)
    (hp : IsProperMorphismDMStacks hP hW p) (hp' : IsProperMorphismDMStacks hP' hW p')
    (hf : IsFlatMorphismDMStacks p.left) (hd : IsPureRelativeDimensionDMStacks p.left d)
    (hf' : IsFlatMorphismDMStacks p'.left) (hd' : IsPureRelativeDimensionDMStacks p'.left d)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (M : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P'.X.toSchPseudofunctor) M]
    (ε : StackOver.Hom P' P) (hε : ε.left.IsFiberwiseEquiv)
    (i : Pseudofunctor.StrongTrans.Modification (ε.left.vcomp p.left) p'.left)
    (hi : ∀ U, IsIso (i.app U))
    (hL : Nonempty (rationalSectionPullbackTarget ε.left hP'.1 hP.1 L ≅ M))
    (m : ℤ) (e : ℕ) (γ : rationalChowGroup W.X m) :
    chowProperPushforward K _ hP hW p hp (firstChernChowOperationIter P hP L e (m + (d : ℤ))
        (rationalChowFlatPullback hP hW p hf d hd m γ)) =
      chowProperPushforward K _ hP' hW p' hp' (firstChernChowOperationIter P' hP' M e (m + (d : ℤ))
        (rationalChowFlatPullback hP' hW p' hf' d hd' m γ)) := by
  obtain ⟨hidf, hidd, hid⟩ := rationalChowFlatPullback_id W hW
  have hidE : (𝟙 (StackOver.toOver W) : StackOver.Hom W W).left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
      inferInstanceAs ((𝟭 (W.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩)).IsEquivalence)
  let i' := isoCompIdOfModification (A := P'.X.toSchPseudofunctor) (B := W.X.toSchPseudofunctor)
    (f := ε.left.vcomp p.left) (g := p'.left) i hi
  have hsq : IsTwoCartesian ε.left p'.left p.left (𝟙 (StackOver.toOver W) : StackOver.Hom W W).left :=
    isTwoCartesian_of_isFiberwiseEquiv hε hidE i'.hom.as
      (isIso_modification_app i')
  have h₁ : m + (d : ℤ) - (e : ℤ) + ((0 : ℕ) : ℤ) = m + (d : ℤ) - (e : ℤ) := by omega
  have h₂ : m + ((0 : ℕ) : ℤ) + (d : ℤ) - (e : ℤ) = m + (d : ℤ) - (e : ℤ) := by omega
  let u := chowProperPushforward K _ hP hW p hp (firstChernChowOperationIter P hP L e (m + (d : ℤ))
    (rationalChowFlatPullback hP hW p hf d hd m γ))
  have h := segreExpression_flatPullback hW hW hP hP' (𝟙 (StackOver.toOver W)) p p' 0 d hidf hidd hp
    hp' hf hd hf' hd' L M ⟨ε, hsq, hL⟩ m e rfl h₂ h₁ γ
  have hl := (cast_eq_rationalChowReindex h₁ (rationalChowFlatPullback hW hW
    (𝟙 (StackOver.toOver W)) hidf 0 hidd (m + (d : ℤ) - (e : ℤ)) u)).trans (hid _ u)
  have hr := (cast_eq_rationalChowReindex h₂ (chowProperPushforward K _ hP' hW p' hp'
    (firstChernChowOperationIter P' hP' M e (m + ((0 : ℕ) : ℤ) + (d : ℤ))
      (rationalChowFlatPullback hP' hW p' hf' d hd' (m + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hW hW (𝟙 (StackOver.toOver W)) hidf 0 hidd m γ))))).trans
    (segreExpression_reindex hW hP' p' hp' hf' d hd' M e (Int.add_zero m) h₂ _).symm
  exact (hl.symm.trans (h.trans hr)).trans (congrArg (fun y => chowProperPushforward K _ hP' hW p' hp'
    (firstChernChowOperationIter P' hP' M e (m + (d : ℤ))
      (rationalChowFlatPullback hP' hW p' hf' d hd' m y))) (hid m γ))

end HodgeAtoms.Stack
