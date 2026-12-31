module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If two maps to a stack are equivalent over it, injectivity of flat pullback
on one base change implies injectivity on the other. -/
theorem flatPullback_injective_of_equivalent_base_change
    {k : Type u} [Field k] {A B W : StackOver (Spec (CommRingCat.of k))}
    {P Q D : StackInGroupoids.{u}} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (hW : IsSeparatedDMFiniteType W)
    (f : StackOver.Hom A W) (g : StackOver.Hom B W)
    (t : StackInGroupoids.Hom A.X P) (s : StackInGroupoids.Hom B.X Q)
    (p : StackInGroupoids.Hom P D) (q : StackInGroupoids.Hom Q D)
    (b : StackInGroupoids.Hom W.X D)
    (hf : IsTwoCartesian t f.left p b) (hg : IsTwoCartesian s g.left q b)
    (e : StackInGroupoids.Hom P Q) (he : e.IsFiberwiseEquiv)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp q) p)
    (ff : IsFlatMorphismDMStacks f.left) (fg : IsFlatMorphismDMStacks g.left)
    (d : ℕ) (df : IsPureRelativeDimensionDMStacks f.left d)
    (dg : IsPureRelativeDimensionDMStacks g.left d) (i : ℤ)
    (hinj : Function.Injective (rationalChowFlatPullback hA hW f ff d df i)) :
    Function.Injective (rationalChowFlatPullback hB hW g fg d dg i) := by
  let idD := Pseudofunctor.StrongTrans.id D.toSchPseudofunctor
  have sq : IsTwoCartesian e p q idD := by
    let w := cell ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id D)
      w.hom.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  have hc : IsTwoCartesian (t.vcomp e) f.left q b :=
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) b)
      (isTwoCartesian_paste_left sq hf rfl rfl)
  obtain ⟨l, hl, ⟨j, hj⟩, -⟩ := exists_equiv_over_of_isTwoCartesian (t.vcomp e) f s g hc hg
  have iso : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.left.vcomp g.left) f.left :=
    Pseudofunctor.StrongTrans.isoMk (fun a => asIso (j.app a)) (fun h => j.naturality h)
  have leq : ∀ U : Scheme.{u}ᵒᵖ, (l.left.app ⟨U⟩).toFunctor.IsEquivalence :=
    fun U => (StackInGroupoids.Hom.isFiberwiseEquiv_iff l.left).mp hl U.unop
  obtain ⟨fl, dl⟩ :=
    (fiberwiseEquiv_spaceRep_and_flatZero A.X.isGroupoid B.X.isGroupoid l.left leq).2.2
  obtain ⟨flg, dlg, comp⟩ :=
    rationalChowFlatPullback_comp_zero hA hB hW l g fl fg d dl dg
  let lg : StackOver.Hom A W :=
    Over.homMk (l.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w l])
  have eq := dmFlatPullbackIsoInvariance hA hW lg f iso flg ff d dlg df i
  intro x y hxy
  apply hinj
  rw [← eq, comp i x, comp i y, hxy]

end HodgeAtoms.Stack
