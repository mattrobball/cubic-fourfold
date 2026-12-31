module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.piece_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cone_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport one cone in a clopen partition, preserving the pullback
condition from the ambient obstruction theory as well as the class. -/
theorem conePiece_equiv
    {K : Type} [Field K] {M M' P P' B : StackOver (Spec (CommRingCat.of K))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (hP : IsSeparatedDMFiniteType P) (hP' : IsSeparatedDMFiniteType P')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) (g : StackOver.Hom M' M)
    (j : StackOver.Hom P M) (j' : StackOver.Hom P' M') (r : StackOver.Hom P' P)
    (σ : (r.left ≫ j.left : P'.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅
      j'.left ≫ g.left)
    (ho : representableOpenImmersion M'.X.toSchPseudofunctor P'.X.toSchPseudofunctor j'.left)
    (hr : r.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks r.left) (pure : IsPureRelativeDimensionDMStacks r.left 0)
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (E' : RelativePerfectObstructionTheory (g.left.vcomp p.left) hM'.1 hB.1)
    (hg : E.IsBaseChangeCompatible E' g.left (𝟙 B.X)
      (rightUnitor (g.left ≫ p.left : M'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm)
    (F : RelativePerfectObstructionTheory (j.left.vcomp p.left) hP.1 hB.1)
    (hj : Nonempty (E.Pullback F j.left (𝟙 B.X)
      (rightUnitor (j.left ≫ p.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm))
    (w : BehrendFantechiConeWitness (E := F) hP hB
      (show P.toOver ⟶ B.toOver from j ≫ p) r₁ r₀) :
    let p' : StackOver.Hom P' B :=
          StackOver.Hom.mk' (j'.left.vcomp (g.left.vcomp p.left)) (fun T x =>
            (StackOver.Hom.str_app p T _).trans ((StackOver.Hom.str_app g T _).trans
              (StackOver.Hom.str_app j' T x)))
    ∃ (F' : RelativePerfectObstructionTheory p'.left hP'.1 hB.1)
      (w' : BehrendFantechiConeWitness (E := F') hP' hB p' r₁ r₀),
      Nonempty (E'.Pullback F' j'.left (𝟙 B.X)
        (rightUnitor (j'.left ≫ g.left ≫ p.left :
          P'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm) ∧
      rationalChowReindex (X := P'.X) (Int.add_zero (b + (r₀ : ℤ) - r₁))
        (rationalChowFlatPullback hP' hP r flat 0 pure _
          (behrendFantechiVirtualClass hP hB (show P.toOver ⟶ B.toOver from j ≫ p) F w)) =
        behrendFantechiVirtualClass hP' hB p' F' w' := by
  intro p'
  have het : IsRepresentableWith (HoldsViaSome @Etale) j'.left := by
    refine ⟨ho.1, ho.2.1, fun T t => ?_⟩
    obtain ⟨R, U, e, h⟩ := ho.2.2 T t
    refine ⟨R, ⟨U, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩
    have : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := h
    change Etale (yoneda.preimage (e.inv ≫ R.toBase))
    infer_instance
  obtain ⟨t, v, ht, hv⟩ := behrendFantechiVirtualClass_equiv hP hP' hB
    (show P.toOver ⟶ B.toOver from j ≫ p) p' r hr flat pure
    (overlapCellRight σ p.left) F w
  exact ⟨t, v, piecePullback_of_compatible p.left g.left j.left j'.left r.left σ het
    E E' F t hg hj ht, hv⟩

end HodgeAtoms.Stack
