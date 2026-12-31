module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.ClosedPointsOfProductOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.ImmersionClosedness
import StacksFrontier.AlgebraicGeometry.MeromorphicGenericPointDecomposition.Local

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Implementation helper only (retired node
`generic_fibre_finrank_pos_open_restrict`, retired for
`generic_rank_open_restrict`): positivity of the generic rank is
transferred to the restriction along an open neighbourhood of the
generic point, assuming the scheme-theoretic generic fibre of `sV` is
finite over `Spec K(B)` (`hfin`). This is the second component of
`genericRankOpenRestrict`; users extract it from there. The intended
argument: the generic fibre of the restriction is a nonempty open
subscheme of the generic fibre of `sV` (nonempty since the generic
point of `U_V` lies in `ΩV`); a scheme finite over a field is affine
with finite-dimensional nonzero global sections over each nonempty
open piece, so the restricted generic fibre has positive finrank. The
finiteness hypothesis is essential: without it the step is false, e.g.
the structure map `P^1_k ⟶ Spec k` (generic fibre global functions
`k`, finrank `1`) restricted to `A^1_k` (global functions `k[t]`,
infinite-dimensional, finrank `0`); there the generic fibre `P^1_k`
is not finite over `Spec k`, so `hfin` excludes it. -/
theorem genericFibreFinrankPosOpenRestrict
    (B : Scheme.{u}) (hB : AlgebraicGeometry.IsIntegral B)
    (U_V : Scheme.{u}) (hUV : AlgebraicGeometry.IsIntegral U_V)
    (sV : U_V ⟶ B) (hdsV : IsDominant sV)
    (hfin : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (ΩV : U_V.Opens) (hgenmem : genericPoint U_V ∈ ΩV) (hint : AlgebraicGeometry.IsIntegral ΩV.toScheme)
    (sV' : ΩV.toScheme ⟶ B) (hsV' : sV' = ΩV.ι ≫ sV) :
    0 < (letI : Algebra B.functionField
            ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (sV') (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
      Module.finrank B.functionField
        ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral B := hB
  haveI : AlgebraicGeometry.IsIntegral U_V := hUV
  haveI : AlgebraicGeometry.IsIntegral ΩV.toScheme := hint
  haveI : IsDominant sV := hdsV
  have _hgen : sV (genericPoint U_V) = genericPoint B :=
    sV.genericPoint_eq_of_isDominant
  subst hsV'
  -- Finiteness: the restricted generic fibre maps to the finite generic
  -- fibre by the base change `k` of the open immersion `ΩV.ι`. The scheme
  -- `X` is finite over a field, hence has finitely many points, all
  -- closed; so the range of `k`, a subset of `X`, is closed. Thus `k` is
  -- a closed immersion, in particular finite, and `k` composed with the
  -- finite structure map of `X` is the structure map of the restricted
  -- generic fibre.
  have hfin' : IsFinite (Limits.pullback.snd (ΩV.ι ≫ sV)
      (B.fromSpecStalk (genericPoint B))) := by
    haveI : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) := hfin
    haveI : Finite ↥(Limits.pullback sV (B.fromSpecStalk (genericPoint B))) :=
      Stacks.AlgebraicGeometry.finite_of_isFinite_over_field _
        (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B)))
    haveI : Subsingleton ↥(Spec B.functionField) :=
      Ring.KrullDimLE.subsingleton_primeSpectrum _
    haveI : T1Space ↥(Limits.pullback sV (B.fromSpecStalk (genericPoint B))) :=
      ⟨fun x => Stacks.AlgebraicGeometry.isClosed_singleton_of_isFinite_of_subsingleton
        (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) x⟩
    have hkopen : IsOpenImmersion
        ((Limits.pullbackRightPullbackFstIso sV (B.fromSpecStalk (genericPoint B))
            ΩV.ι).inv ≫
          Limits.pullback.snd ΩV.ι
            (Limits.pullback.fst sV (B.fromSpecStalk (genericPoint B)))) := inferInstance
    have hkclosed : IsClosed (Set.range
        ((Limits.pullbackRightPullbackFstIso sV (B.fromSpecStalk (genericPoint B))
            ΩV.ι).inv ≫
          Limits.pullback.snd ΩV.ι
            (Limits.pullback.fst sV (B.fromSpecStalk (genericPoint B))))) :=
      (Set.toFinite _).isClosed
    haveI : AlgebraicGeometry.IsClosedImmersion
        ((Limits.pullbackRightPullbackFstIso sV (B.fromSpecStalk (genericPoint B))
            ΩV.ι).inv ≫
          Limits.pullback.snd ΩV.ι
            (Limits.pullback.fst sV (B.fromSpecStalk (genericPoint B)))) :=
      (Stacks.AlgebraicGeometry.isClosedImmersion_iff_isClosed_range _).mpr hkclosed
    have hcomp : ((Limits.pullbackRightPullbackFstIso sV
          (B.fromSpecStalk (genericPoint B)) ΩV.ι).inv ≫
        Limits.pullback.snd ΩV.ι
          (Limits.pullback.fst sV (B.fromSpecStalk (genericPoint B)))) ≫
        Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B)) =
        Limits.pullback.snd (ΩV.ι ≫ sV) (B.fromSpecStalk (genericPoint B)) := by
      simp only [CategoryTheory.Category.assoc]
      exact Limits.pullbackRightPullbackFstIso_inv_snd_snd sV
        (B.fromSpecStalk (genericPoint B)) ΩV.ι
    rw [← hcomp]
    infer_instance
  -- Nonemptiness: the canonical map from the spectrum of the stalk at the
  -- generic point of `U_V` lands in `ΩV` and over the generic point of
  -- `B`, hence lifts to the restricted generic fibre.
  have hne : Nonempty ↥(Limits.pullback (ΩV.ι ≫ sV)
      (B.fromSpecStalk (genericPoint B))) := by
    rw [← _hgen]
    have hcompat : U_V.fromSpecStalk (genericPoint U_V) ≫ sV =
        Spec.map (sV.stalkMap (genericPoint U_V)) ≫
          B.fromSpecStalk (sV (genericPoint U_V)) :=
      (Scheme.SpecMap_stalkMap_fromSpecStalk sV).symm
    have hmemgen : genericPoint U_V ∈ genericPoints ↥U_V := by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _
    have hmem : ∀ p : ↥(Spec (U_V.presheaf.stalk (genericPoint U_V))),
        U_V.fromSpecStalk (genericPoint U_V) p ∈ ΩV := by
      intro p
      rw [Stacks.AlgebraicGeometry.fromSpecStalk_base_eq hmemgen p]
      exact hgenmem
    have hrange : Set.range ⇑(U_V.fromSpecStalk (genericPoint U_V)) ⊆
        Set.range ⇑ΩV.ι := by
      rintro y ⟨p, rfl⟩
      exact ⟨⟨U_V.fromSpecStalk (genericPoint U_V) p, hmem p⟩,
        Scheme.Opens.ι_apply ΩV _⟩
    have haΩ : IsOpenImmersion.lift ΩV.ι (U_V.fromSpecStalk (genericPoint U_V))
        hrange ≫ ΩV.ι = U_V.fromSpecStalk (genericPoint U_V) :=
      IsOpenImmersion.lift_fac ΩV.ι _ hrange
    obtain ⟨p0⟩ : Nonempty ↥(Spec (U_V.presheaf.stalk (genericPoint U_V))) :=
      inferInstance
    exact ⟨Limits.pullback.lift
      (IsOpenImmersion.lift ΩV.ι (U_V.fromSpecStalk (genericPoint U_V)) hrange)
      (Spec.map (sV.stalkMap (genericPoint U_V)))
      (by rw [← CategoryTheory.Category.assoc, haΩ]; exact hcompat) p0⟩
  set π' := Limits.pullback.snd (ΩV.ι ≫ sV) (B.fromSpecStalk (genericPoint B)) with hπ'
  haveI : IsFinite π' := hfin'
  haveI : IsAffine (Limits.pullback (ΩV.ι ≫ sV) (B.fromSpecStalk (genericPoint B))) :=
    isAffine_of_isAffineHom π'
  letI instAlg : Algebra B.functionField
      ((Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso B.functionField).inv ≫ π'.appTop).hom.toAlgebra
  haveI : Module.Finite B.functionField
      ((Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    @AlgebraicGeometry.Scheme.Hom.moduleFinite_appTop B.functionField _ _ π' hfin' instAlg rfl
  haveI : Nontrivial
      ((Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) := by
    refine nontrivial_of_ne
      (1 : (Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))
      (0 : (Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) ?_
    intro h10
    have hempty : IsEmpty (PrimeSpectrum
        ((Limits.pullback (ΩV.ι ≫ sV)
          (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) :=
      PrimeSpectrum.isEmpty_iff_subsingleton.mpr ⟨fun a b =>
        (by rw [← one_mul a, h10, zero_mul] :
          a = (0 : (Limits.pullback (ΩV.ι ≫ sV)
            (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))).trans
        (by rw [← one_mul b, h10, zero_mul] :
          b = (0 : (Limits.pullback (ΩV.ι ≫ sV)
            (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))).symm⟩
    obtain ⟨t0⟩ := hne
    exact hempty.false
      ((Limits.pullback (ΩV.ι ≫ sV)
        (B.fromSpecStalk (genericPoint B))).isoSpec.hom t0)
  exact Module.finrank_pos

end HodgeAtoms.Stack
