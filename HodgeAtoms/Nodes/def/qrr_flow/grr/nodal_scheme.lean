module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.def.qrr_flow.grr.nodal_affine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Other.AlgebraicGeometry.Smooth.RegularLocal
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilyConstant

public noncomputable section
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

/-- For a prestable curve over a complex scheme with smooth total space over the complex numbers, a reduced closed subscheme supported exactly on the nonsmooth locus is smooth over the complex numbers and its ideal is locally regular of length two. -/
theorem qrrNodalScheme {C S Z : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f]
    [LocallyOfFinitePresentation f] (g : C ⟶ Spec (CommRingCat.of ℂ)) [Smooth g]
    (j : Z ⟶ C) [AlgebraicGeometry.IsClosedImmersion j] [IsReduced Z]
    (hs : Set.range j = (f.smoothLocus : Set C)ᶜ) :
    Smooth (j ≫ g) ∧ j.ker.IsLocallyRegular 2 := by
  classical
  have hl : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z) ∧
      ringKrullDim (Z.presheaf.stalk z) + (↑(2 : ℕ) : WithBot ENat) =
        ringKrullDim (C.presheaf.stalk (j z)) := by
    intro z
    obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
      (show f (j z) ∈ (⊤ : S.Opens) from trivial)
    let a := hU.fromSpec
    let p := pullback.fst f a
    let b := pullback.snd f a
    let k := pullback.fst j p
    let l := pullback.snd j p
    have hpre : PrestableFamily b := PrestableFamily.of_isPullback (IsPullback.of_hasPullback f a)
    have : IsReduced (pullback j p) := isReduced_of_isOpenImmersion k
    have : IsLocallyNoetherian (pullback f a) := LocallyOfFiniteType.isLocallyNoetherian (p ≫ g)
    have : TauCeti.AlgebraicGeometry.IsRegular (pullback f a) := by
      have : Smooth (p ≫ g) := inferInstance
      exact ⟨fun x => Smooth.isRegularLocalRing_stalk_complex (f := p ≫ g) x⟩
    have hps : Set.range l = (b.smoothLocus : Set (pullback f a : Scheme))ᶜ := by
      have hb := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback f a) (Or.inr inferInstance)
      have h : Set.range l = p ⁻¹' Set.range j := Stacks.AlgebraicGeometry.range_pullback_snd_base j p
      rw [h,hs,hb]
      rfl
    have hz : z ∈ Set.range k := by
      rw [show Set.range k = j ⁻¹' Set.range p from Stacks.AlgebraicGeometry.range_pullback_fst_base j p,
        show Set.range p = f ⁻¹' Set.range a from Stacks.AlgebraicGeometry.range_pullback_fst_base f a]
      change f (j z) ∈ Set.range hU.fromSpec
      rwa [hU.range_fromSpec]
    obtain ⟨w,rfl⟩ := hz
    let R : Type := Γ(S,U)
    let ov : (pullback f a : Scheme).Over (Spec (.of R)) := OverClass.ofHom b
    obtain ⟨hr,hd⟩ := @Stack.qrrNodalAffine R _ (pullback j p) (pullback f a) ov
      hpre.atWorstNodalOfRelativeDimensionOne inferInstance l inferInstance inferInstance hps w
    let e := (asIso (k.stalkMap w)).commRingCatIsoToRingEquiv
    have he : j (k w) = p (l w) := by
      exact congrArg (fun m : pullback j p ⟶ C => m w) (pullback.condition (f := j) (g := p))
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [ringKrullDim_eq_of_ringEquiv e, he,
      ringKrullDim_eq_of_ringEquiv (asIso (p.stalkMap (l w))).commRingCatIsoToRingEquiv]
    simpa using hd
  have : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z) := fun z => (hl z).1
  refine ⟨Scheme.Hom.smooth_of_isRegularLocalRing_stalk (j ≫ g), ?_⟩
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  have hc : IsClosed (Set.range j.base) :=
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding j).isClosedMap.isClosed_range
  have hs := Scheme.Hom.support_ker j
  rw [hc.closure_eq] at hs
  obtain ⟨z,rfl⟩ : x ∈ Set.range j.base := hs ▸ hx
  have : IsRegularLocalRing (C.presheaf.stalk (j.base z)) :=
    Smooth.isRegularLocalRing_stalk_complex (f := g) (j z)
  let e := RingHom.quotientKerEquivOfSurjective (f := (j.stalkMap z).hom)
    (j.stalkMap_surjective z)
  have : IsRegularLocalRing (C.presheaf.stalk (j.base z) ⧸ RingHom.ker (j.stalkMap z).hom) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨a, ha, hr⟩ := Ideal.exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient
    (RingHom.ker (j.stalkMap z).hom)
  have hl : a.length = 2 := by
    have h₁ := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular a hr
    rw [ha, ringKrullDim_eq_of_ringEquiv e] at h₁
    have h₂ := (hl z).2
    have h := h₁.trans h₂.symm
    have hbot : ringKrullDim (Z.presheaf.stalk z) ≠ ⊥ := ringKrullDim_ne_bot
    have htop : ringKrullDim (Z.presheaf.stalk z) ≠ ⊤ := ringKrullDim_lt_top.ne
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hbot
    have hy' : y ≠ ⊤ := fun hc => htop (by rw [← hy, hc]; rfl)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hy'
    rw [← hy, ← hm] at h
    generalize hk : (2 : ℕ) = k at h
    have he : m + a.length = m + k := by exact_mod_cast h
    omega
  have hg : Ideal.span (Set.range a.get) = RingHom.ker (j.stalkMap z).hom := by
    rw [← Ideal.ofList_ofFn, List.ofFn_get, ha]
  obtain ⟨U, hU, hzU, t, ht, ht'⟩ := stalk_regular_sequence_spreads_out j z
    a.length a.get (by rwa [List.ofFn_get]) hg
  exact ⟨⟨U, hU⟩, hzU, List.ofFn t, by rw [List.length_ofFn, hl], ht,
    ((Ideal.ofList_ofFn t).trans ht').symm⟩


end HodgeAtoms
