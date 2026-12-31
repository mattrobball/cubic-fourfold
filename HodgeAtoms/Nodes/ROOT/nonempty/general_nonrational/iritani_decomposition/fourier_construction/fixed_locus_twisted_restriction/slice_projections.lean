module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_slice
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
set_option backward.isDefEq.respectTransparency false

/-- Use a single inverse to the chosen slice presentation for the cycle
lift, all scheme evaluations and both comparison cells of a matching cut. -/
theorem bigJFixed_slice_projections {H M : StackOver S}
    (hH : IsSeparatedDMFiniteType H) (hM : IsSeparatedDMFiniteType M)
    (e : Hom H M) (he : e.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hH hM e)
    (hf : IsFlatMorphismDMStacks e.left) (hd : IsPureRelativeDimensionDMStacks e.left 0) :
    ∃ (ρ : Hom M H) (hρ : IsProperMorphismDMStacks hM hH ρ),
    ρ.left.IsFiberwiseEquiv ∧
    (∀ l V, chowProperPushforward ℂ l hM hH ρ hρ V =
      rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hH hM e hf 0 hd l V)) ∧
    (∀ {Y : Scheme.{0}} (f : StackInGroupoids.Hom M.X (schemeStack Y)),
      ρ.left.vcomp (e.left.vcomp f) = f) ∧
    ∀ {Q A B : StackOver S} (t : Hom Q M) (v : Hom M A) (p : Hom Q A) (g : Hom A B),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((t.left.vcomp ρ.left).vcomp (e.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left)) := by
  obtain ⟨ρ,hρ,⟨cell⟩,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  obtain ⟨pr,-⟩ := equiv_isProper_flat_pureDimensionZero hM hH ρ hρ
  have cancel : ∀ (X : StackInGroupoids.{0}) (w : M.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp (e.left.vcomp w)) w) := by
    intro X w
    exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) ρ.left e.left w).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell w ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) w⟩
  refine ⟨ρ,pr,hρ,?_,?_,?_⟩
  · intro l V
    apply (chowProperPushforward_bijective_of_fiberwiseEquiv hH hM e he l).1
    rw [chowProperPushforward_flatPullback_of_equiv hH hM e he hp hf hd]
    have eq := chowProperPushforward_comp_eq_of_iso hM hH hM ρ e (𝟙 M.toOver) pr hp
      (dmStackProperIdentity M hM) ⟨cell⟩ l
    rw [(chowProperPushforward_id ℂ l hM).2] at eq
    exact DFunLike.congr_fun eq.symm V
  · intro Y f
    obtain ⟨c⟩ := cancel (schemeStack Y) f
    exact hom_schemeStack_eq_of_iso c
  · intro Q A B t v p g h
    obtain ⟨i⟩ := h
    obtain ⟨c⟩ := cancel B.X (v.left.vcomp g.left)
    let t' : Q.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := t.left
    let g' : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := g.left
    exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) t' ρ.left (e.left.vcomp (v.left.vcomp g')) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t' c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t' v.left g').symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) i g'⟩

end HodgeAtoms
