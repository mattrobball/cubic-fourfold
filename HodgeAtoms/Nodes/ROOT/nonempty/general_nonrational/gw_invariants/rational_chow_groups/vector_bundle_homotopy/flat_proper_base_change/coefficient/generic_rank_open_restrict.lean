module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finrank_pos_open_restrict

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic rank and dominance are preserved under restriction to an open
neighbourhood of the generic point, provided the scheme-theoretic generic
fibre of `sV` is finite over `Spec K(B)`: if `sV : U_V ⟶ B` is dominant,
its generic fibre is finite over `Spec K(B)` and of positive generic rank
(the finrank of the generic fibre over `B`), and `ΩV` is an integral open
neighbourhood of the generic point of `U_V`, then the restriction
`sV' = ΩV.ι ≫ sV` is dominant (its range contains the image of the generic
point, dense since `B` is integral) and still has positive generic rank:
the generic fibre of `sV'` is a nonempty open subscheme of the finite
generic fibre of `sV`, hence has nonzero finite-dimensional global
sections over `B.functionField`. The finiteness hypothesis cannot be
dropped: for `P^1_k ⟶ Spec k` restricted to `A^1_k` the finrank drops from
`1` to `0` (global functions `k[t]` are infinite-dimensional), and the
generic fibre `P^1_k` is not finite over `Spec k`. Step of
`genericFiberCoarseLiftChart_exists`. -/
@[blueprint "generic_rank_open_restrict"]
theorem genericRankOpenRestrict {K : Type u} [Field K]
    (B : Scheme.{u}) (hB : IsIntegral B)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V)
    (sV : U_V ⟶ B) (hdsV : IsDominant sV)
    (hfin : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (ΩV : U_V.Opens) (hgenmem : genericPoint U_V ∈ ΩV) (hint : IsIntegral ΩV.toScheme)
    (sV' : ΩV.toScheme ⟶ B) (hsV' : sV' = ΩV.ι ≫ sV) :
    IsDominant sV' ∧
    0 < (letI : Algebra B.functionField
            ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (sV') (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
      Module.finrank B.functionField
        ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
  classical
  haveI : IsIntegral B := hB
  haveI : IsIntegral U_V := hUV
  haveI : IsIntegral ΩV.toScheme := hint
  haveI : IsDominant sV := hdsV
  refine ⟨?_, genericFibreFinrankPosOpenRestrict B hB U_V hUV sV hdsV hfin hposV ΩV
    hgenmem hint sV' hsV'⟩
  -- The point of `ΩV.toScheme` over the generic point of `U_V` maps to the
  -- generic point of `B`, so the range of `sV'` contains that point and is
  -- dense since `B` is integral.
  have hι : ΩV.ι (⟨genericPoint U_V, hgenmem⟩ : ΩV.toScheme) =
      genericPoint U_V := Scheme.Opens.ι_apply ΩV _
  have hmap : sV' (⟨genericPoint U_V, hgenmem⟩ : ΩV.toScheme) =
      genericPoint B := by
    rw [hsV']
    show sV (ΩV.ι (⟨genericPoint U_V, hgenmem⟩ : ΩV.toScheme)) = genericPoint B
    rw [hι]
    exact sV.genericPoint_eq_of_isDominant
  exact ⟨(dense_iff_closure_eq.mpr (genericPoint_closure B)).mono
    (Set.singleton_subset_iff.mpr ⟨⟨genericPoint U_V, hgenmem⟩, hmap⟩)⟩

end HodgeAtoms.Stack

