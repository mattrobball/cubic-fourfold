module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.chart_ring
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.eq_of_dense
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A lift of an equivariant morphism to a normalized blow-up of the good quotient is invariant. -/
@[blueprint "def.normalized_blow_up.lift_invariant"]
theorem IsNormalizedBlowUp.lift_invariant (K : Type u) [Field K] [CharZero K]
    (X Q X' N : Over (Spec (CommRingCat.of K))) [IsIntegral X.left] [IsIntegral Q.left]
    [Stacks.AlgebraicGeometry.IsNormal Q.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Q.hom]
    [ModObj (multiplicativeGroupScheme K).X X] [ModObj (multiplicativeGroupScheme K).X X']
    (p : X ⟶ Q)
    (hp : γ[(multiplicativeGroupScheme K).X, X] ≫ p = snd (multiplicativeGroupScheme K).X X ≫ p)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X X Q inferInstance p hp)
    (f : X' ⟶ X) [IsModHom (multiplicativeGroupScheme K).X f] (J : Q.left.IdealSheafData)
    (hf : IsNormalizedBlowUp (J.comap p.left) f.left) (r : N ⟶ Q)
    (hr : IsNormalizedBlowUp J r.left) (l : X' ⟶ N) (hlr : l ≫ r = f ≫ p) :
    γ[(multiplicativeGroupScheme K).X, X'] ≫ l = snd (multiplicativeGroupScheme K).X X' ≫ l := by
  have : Surjective p.left := hgood.2.1
  obtain ⟨hX', -, -⟩ := (isNormalizedBlowUp_iff _ _).mp hf
  obtain ⟨hN, -, -⟩ := (isNormalizedBlowUp_iff _ _).mp hr
  have : IsProper r.left := hr.isProper (K := K) Q.hom
  have : IsDominant f.left := hf.isDominant
  obtain ⟨n, hn⟩ := hr.exists_notMem_support
  have hV : (J.support.compl : Set Q.left).Nonempty := ⟨r.left n, hn⟩
  have := hr.isIso_morphismRestrict hV
  -- both morphisms lie over the same morphism to the quotient
  have hcomp : (γ[(multiplicativeGroupScheme K).X, X'] ≫ l) ≫ r =
      (snd (multiplicativeGroupScheme K).X X' ≫ l) ≫ r := by
    rw [Category.assoc, Category.assoc, hlr, ← Category.assoc, IsModHom.smul_hom, Category.assoc,
      hp, ← Category.assoc]
    change ((multiplicativeGroupScheme K).X ◁ f ≫ snd (multiplicativeGroupScheme K).X X) ≫ p = _
    rw [whiskerLeft_snd, Category.assoc]
  have : Smooth (multiplicativeGroupScheme K).X.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff K 1 _).mpr fun g hg => by simpa using hg
  have : Smooth (snd (multiplicativeGroupScheme K).X X').left :=
    inferInstanceAs (Smooth (Limits.pullback.snd (multiplicativeGroupScheme K).X.hom X'.hom))
  have : IsReduced ((multiplicativeGroupScheme K).X ⊗ X').left :=
    (snd (multiplicativeGroupScheme K).X X').left.isReduced_of_smooth
  have hcomp' := congrArg Over.Hom.left hcomp
  simp only [Over.comp_left] at hcomp'
  ext : 1
  rw [Over.comp_left, Over.comp_left]
  refine eq_of_comp_eq_of_dense r.left J.support.compl _ _ hcomp' ?_
  have hlr' : l.left ≫ r.left = f.left ≫ p.left := congrArg Over.Hom.left hlr
  have h1 : ((γ[(multiplicativeGroupScheme K).X, X']).left ≫ l.left) ≫ r.left =
      (snd (multiplicativeGroupScheme K).X X').left ≫ f.left ≫ p.left := by
    rw [hcomp', Category.assoc, hlr']
  rw [h1]
  -- the preimage of the open in `X'` is dense, and the projection is open
  let W : X'.left.Opens := (f.left ≫ p.left) ⁻¹ᵁ J.support.compl
  have hW : (W : Set X'.left).Nonempty := by
    obtain ⟨y, hy⟩ := p.left.surjective (r.left n)
    exact f.left.denseRange.exists_mem_open (p.left ⁻¹ᵁ J.support.compl).isOpen
      ⟨y, by change p.left y ∈ J.support.compl; rw [hy]; exact hn⟩
  exact (W.isOpen.dense hW).preimage (snd (multiplicativeGroupScheme K).X X').left.isOpenMap

end HodgeAtoms
