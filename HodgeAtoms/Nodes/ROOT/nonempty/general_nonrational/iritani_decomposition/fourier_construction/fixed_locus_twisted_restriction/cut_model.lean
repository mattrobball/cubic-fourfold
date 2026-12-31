module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_projections
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j
set_option cleanup.letToHave false

/-- The same inverse presents every matching cycle on the chosen slice.
Every open part of that slice maps into the diagonal cut over the matching,
and the two restricted classes agree even when the cycle vanishes. -/
theorem bigJFixed_cut_model {X A P W T M H : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hA : IsSeparatedDMFiniteType A)
    (hP : IsSeparatedDMFiniteType P) (hW : IsSeparatedDMFiniteType W)
    (hT : IsSeparatedDMFiniteType T) (hM : IsSeparatedDMFiniteType M)
    (x : StackOver.Hom P X) (y : StackOver.Hom P A)
    (xy : IsTwoCartesian x.left y.left X.toBase A.toBase)
    (i : StackOver.Hom W T) (t : StackOver.Hom P T)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct t i) M)
    (he : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hW hT hP i t) hM e)
    (ee : e.left.IsFiberwiseEquiv)
    (hH : IsSeparatedDMFiniteType H) (f : Hom H M) (ef : f.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hH hM f)
    (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left 0) :
    let Q := StackOver.twoFibreProduct t i
    let hQ := twoFibreProduct_dmFiniteType hW hT hP i t
    ∃ (ρ : Hom M H) (hρ : IsProperMorphismDMStacks hM hH ρ),
    ρ.left.IsFiberwiseEquiv ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ρ.left.vcomp f.left) (𝟙 (M.X.toSchPseudofunctor))) ∧
    ∀ (k n : ℤ) (u : rationalChowGroup X.X k) (v : rationalChowGroup A.X n),
    let l := k + n - d
    let V := bigJFixed_matchingCut hX hA hP hW hT hM x y xy i t d hi e he k n u v
    let G := refinedGysin hW hT hP i t d hi (k+n)
      ((bigJFixed_chow_product hX hA hP x y xy k n).exists.choose u v)
    let lift := rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hH hM f hf 0 hd l V)
    chowProperPushforward ℂ l hM hH ρ hρ V = lift ∧
    chowProperPushforward ℂ l hH hM f hp lift = chowProperPushforward ℂ l hQ hM e he G ∧
    ∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B) (j : Hom B H) (hj : Open(B,H; j.left)),
      ∃ w : Hom B Q,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (w.left.vcomp e.left) (j.left.vcomp f.left)) ∧
        ∃ hw : Open(B,Q; w.left),
          openChowRestriction hB hH j hj l lift = openChowRestriction hB hQ w hw l G := by
  intro Q hQ
  obtain ⟨ρ,er,cell,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv f ef
  obtain ⟨hr,-⟩ := equiv_isProper_flat_pureDimensionZero hM hH ρ er
  refine ⟨ρ,hr,er,cell,?_⟩
  intro k n u v l V G lift
  have cut : V = chowProperPushforward ℂ l hQ hM e he G :=
    (bigJFixed_matchingCut_eq_iff hX hA hP hW hT hM x y xy i t d hi e he k n u v _).mpr rfl
  have push : chowProperPushforward ℂ l hH hM f hp lift = V :=
    chowProperPushforward_flatPullback_of_equiv hH hM f ef hp hf hd l V
  have model := push.trans cut
  refine ⟨?_,model,?_⟩
  · apply (chowProperPushforward_bijective_of_fiberwiseEquiv hH hM f ef l).1
    rw [push]
    have eq := chowProperPushforward_comp_eq_of_iso hM hH hM ρ f (𝟙 M.toOver) hr hp
      (dmStackProperIdentity M hM) cell l
    rw [(chowProperPushforward_id ℂ l hM).2] at eq
    exact DFunLike.congr_fun eq.symm V
  · intro B hB j hj
    obtain ⟨w,c,ho,res⟩ := bigJFixed_open_model hH hM hQ hB f e ef ee hp he j hj
    exact ⟨w,c,ho,res l lift G model⟩

end HodgeAtoms
