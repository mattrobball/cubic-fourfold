module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Relabelling and the change of target preserve the structure maps of the
prestable curves, their bases and the schemes. -/
theorem bigJFixed_nocut_structure {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {n m : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F m β₂)
    (τ : StackInGroupoids.Hom (stableMapDMRealization F m β₂).X (stableMapDMRealization Y n β).X)
    (τS : Cell((stableMapDMRealization F m β₂).X,schemeStack S;
      τ.vcomp (stableMapDMRealization Y n β).toBase,(stableMapDMRealization F m β₂).toBase))
    (a : StackInGroupoids.Hom A₂.B A.B) (t : StackInGroupoids.Hom A₂.C A.C)
    (ar : Nonempty (Cell(A₂.B,schemeStack S;a.vcomp A.theory.b,A₂.theory.b)))
    (e : Cell(A₂.C,A.B;t ≫ A.q,A₂.q ≫ a)) :
    Nonempty (Cell((stableMapDMRealization F m β₂).X,schemeStack S;
      (τ ≫ A.p) ≫ A.theory.b,(A₂.p ≫ a) ≫ A.theory.b)) ∧
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let iT := schemeStackMap i.left
    Nonempty (Cell(schemeStack F.scheme,schemeStack S;iT.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F.structureMap).vcomp b)) ∧
    Nonempty (Cell(A₂.C,schemeStack S;t.vcomp A.theory.h,A₂.theory.h.vcomp b)) := by
  obtain ⟨α⟩ := ar
  obtain ⟨p⟩ := A.theory.valid.2.2.1
  obtain ⟨p₂⟩ := A₂.theory.valid.2.2.1
  obtain ⟨q⟩ := A.theory.valid.2.1
  obtain ⟨q₂⟩ := A₂.theory.valid.2.1
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) τ A.p A.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ p ≪≫ τS ≪≫ p₂.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) A₂.p α.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) A₂.p a A.theory.b).symm
  · have hi : i.left ≫ Y.structureMap = F.structureMap := i.w
    exact eqToIso ((schemeStackMap_comp_eq i.left Y.structureMap).symm.trans
      (congrArg schemeStackMap hi)) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap F.structureMap)).symm
  · exact Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t q.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t A.q A.theory.b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e A.theory.b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) A₂.q a A.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) A₂.q α ≪≫ q₂ ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) A₂.theory.h).symm

end HodgeAtoms.Stack
