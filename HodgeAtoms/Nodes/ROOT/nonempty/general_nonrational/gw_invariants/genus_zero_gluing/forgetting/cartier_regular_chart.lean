module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerSupport
import StacksFrontier.AlgebraicGeometry.IdealPowerHomColimit.Restriction
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem forgettingCartier_regularIdeal {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : I.IsLocallyRegular 1) : I.IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  by_cases hx : x ∈ I.support
  · obtain ⟨U, hxU, r, hr, hreg, he⟩ := Scheme.IdealSheafData.isLocallyRegular_iff.mp hI x hx
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hr
    exact ⟨U, hxU, a, (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ a).mp hreg.1,
      by simpa [Ideal.ofList] using he⟩
  · obtain ⟨U, hU, hxU⟩ := Stacks.IdealPowerSupport.exists_affineOpens_le
      I.support.compl (y := x) hx
    refine ⟨U, hxU, 1, ?_, ?_⟩
    · intro a b h
      simpa only [one_smul] using h
    · have hd : Disjoint (U.val : Set X) (I.support : Set X) :=
        Set.disjoint_left.mpr fun _ hy h => hU hy h
      rw [Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support I U hd]
      simp

private theorem forgettingCartier_regularTest {U C T : Scheme.{u}}
    (p : C ⟶ U) (δ σ : U ⟶ C) [AlgebraicGeometry.IsClosedImmersion σ]
    (hd : δ ≫ p = 𝟙 _) (hs : σ ≫ p = 𝟙 _) (z : T ⟶ U) :
    σ.ker.comap δ ≤ z.ker ↔ z ≫ δ = z ≫ σ := by
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp]
  constructor
  · intro h
    let y := AlgebraicGeometry.IsClosedImmersion.lift σ (z ≫ δ) h
    have hy : y ≫ σ = z ≫ δ := AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    have he := congrArg (fun r => r ≫ p) hy
    simp only [Category.assoc, hs, hd, Category.comp_id] at he
    exact hy.symm.trans (congrArg (fun r => r ≫ σ) he)
  · intro h
    rw [h]
    exact Scheme.Hom.le_ker_comp _ _

/-- If the pullback of a regular divisor on an étale scheme chart is detected on every
test by equality of two sections, their collision ideal is effective Cartier. -/
theorem forgettingCartier_regularChart {X Y : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom Y X} (hj : IsStackRegularClosedImmersionOfCodimension 1 j)
    {U C : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack U) X)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (p : C ⟶ U) (δ σ : U ⟶ C) [AlgebraicGeometry.IsClosedImmersion σ]
    (hd : δ ≫ p = 𝟙 _) (hs : σ ≫ p = 𝟙 _)
    (h : ∀ (T : Scheme.{u}) (z : T ⟶ U),
      (j.app ⟨op T⟩).toFunctor.essImage ((q.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
      z ≫ δ = z ≫ σ) : (σ.ker.comap δ).IsEffectiveCartier := by
  have hcl := ((isStackRegularClosedImmersionOfCodimension_iff 1 j).mp hj).1
  obtain ⟨W, k, b, hk, sq⟩ := exists_scheme_closed_chart j hcl q
  have reg := isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hj q hq k b sq
  let I := σ.ker.comap δ
  have test (T : Scheme.{u}) (z : T ⟶ U) : I ≤ z.ker ↔ ∃ y : T ⟶ W, y ≫ k = z := by
    dsimp only [I]
    rw [forgettingCartier_regularTest p δ σ hd hs, ← h]
    refine (IsTwoCartesian_essImage_iff sq T ⟨⟨z⟩⟩).trans ?_
    rw [schemeStackMap_def]
    constructor
    · rintro ⟨⟨⟨y⟩⟩, ⟨e⟩⟩
      exact ⟨y, hom_eq (yoneda.obj U) (T := T) e.hom⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨⟨y⟩⟩, ⟨Iso.refl _⟩⟩
  have he : I = k.ker := by
    refine le_antisymm ((test W k).mpr ⟨𝟙 W, Category.id_comp _⟩) ?_
    obtain ⟨y, hy⟩ := (test _ I.subschemeι).mp (by rw [I.ker_subschemeι])
    exact (Scheme.Hom.le_ker_comp y k).trans (by rw [hy, I.ker_subschemeι])
  change I.IsEffectiveCartier
  rw [he]
  exact forgettingCartier_regularIdeal k.ker
    (Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp reg)

end HodgeAtoms.Stack
