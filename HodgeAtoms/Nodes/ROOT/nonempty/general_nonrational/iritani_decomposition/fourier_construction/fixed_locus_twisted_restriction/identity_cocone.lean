module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cocone_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_trivial
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false

section
variable {S : Scheme.{0}} (H : Grp (Over S)) [IsAffineHom H.X.hom] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "P" => stackActionQuotientSlicePresentation H X A
local notation "Q" => stackActionQuotientSlicePresentation H Y (B.restrictGroup (yonedaGrp.map (𝟙 H)))
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "R" => B.restrictGroup (yonedaGrp.map (𝟙 H))

set_option backward.isDefEq.respectTransparency false in
/-- Recover the comparison on the original action, preserving the specified
identity-evaluation cocone on the source quotient. -/
theorem bigJFixed_identity_cocone (α : (A).action ⟶ (R).action)
    (Z : StackInGroupoids.{0}) (hZ : (∀ U : (Over S)ᵒᵖ,
      IsGroupoid (((D).comp Z.toSchPseudofunctor).obj ⟨U⟩)) ∧
      ((D).comp Z.toSchPseudofunctor).IsStack (Scheme.fppfTopology.over S))
    (c : B.action ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (d : (Q).1 ⟶ (D).comp Z.toSchPseudofunctor)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 H) Y ⟨_,hZ⟩ B c d)
    {k : (Q).1 ⟶ (D).comp (sliceExtension (Q).1)}
    (hk : IsSliceInclusion.{1,0,0,1} (Q).1 k)
    (b : sliceExtension (Q).1 ⟶ Z.toSchPseudofunctor) (e : k ≫ (D).whiskerLeft b ≅ d)
    (r : (A).action ⟶ (π).comp (P).1)
    (hr : IsTorsorQuotientCoconeEvaluationId H X
      ⟨(P).1,stackActionQuotient_isStack H X A _ _ (P).2.property⟩ A r (𝟙 _))
    {j : (P).1 ⟶ (D).comp (sliceExtension (P).1)}
    (hj : IsSliceInclusion.{1,0,0,1} (P).1 j) :
    ∃ a : (A).action ⟶ B.action, HEq a α ∧
      Nonempty ((r ≫ (π).whiskerLeft j) ≫ (π).whiskerLeft
        ((D).whiskerLeft ((stackActionQuotientMap H X Y A R α).left ≫ b)) ≅ a ≫ c) := by
  let W : FppfSliceStack S := ⟨_,hZ⟩
  obtain ⟨a,ha,⟨i⟩⟩ := bigJFixed_restrict_identity H X Y W B c α
  have hd' := (IsTorsorQuotientCoconeEvaluation.iff_restrictGroup (𝟙 H) Y W B c d).mp hd
  obtain ⟨l⟩ := bigJFixed_label_cocone H X Y R α Z.toSchPseudofunctor hZ _ d hd' r hr hj hk b e
  exact ⟨a,ha,⟨l ≪≫ i.symm⟩⟩
end
end HodgeAtoms
