module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.locally_toric_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weighted_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_chart

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action"]
theorem localToricAction
    (W : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral W.left] [IsSeparated W.hom]
    [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [ModObj (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W]
    (Q : Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : W ⟶ Q)
    (hpi : (inferInstance : ModObj
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W).smul ≫ pi =
      snd (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W ≫ pi)
    (hgood : affineGoodQuotient
      (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X W Q inferInstance pi hpi)
    [_hsmooth : Smooth W.hom]
    (_heffective : ∀ g₁ g₂ : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X,
        (TauCeti.translation W g₁).hom = (TauCeti.translation W g₂).hom → g₁ = g₂) :
    locallyToricGmAction ℂ W inferInstance Q pi hpi hgood := by
  let _ : IsAlgClosed ℂ := inferInstance
  have hS : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  refine locallyToricGmAction_of_charts ℂ W inferInstance Q pi hpi hgood fun p hp => ?_
  -- A rational point over `p`, and an affine open neighbourhood of its image.
  obtain ⟨x, hx⟩ := exists_fieldPoint_of_mem_closedPoints ℂ W p (mem_closedPoints_iff.mpr hp)
  obtain ⟨v, -⟩ := exists_unit_to_fieldPoint (K := ℂ)
  have hxp : ∀ s, (v ≫ x).left s = p := fun s => by
    rw [← hx]
    exact congrArg x.left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  obtain ⟨O, hO, hpO, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := pi.left p) (U := ⊤) trivial
  obtain ⟨V₀, Q₀, a₁, a₂, a₃, b₁, b₂, b₃, act₀, i₀, j₀, π₀, hπ₀, p₀, hgood₀, hmod₀, oi₀, oj₀, -,
    hcomm₀, hpull₀, hp₀⟩ := exists_affine_restriction _ W Q pi hpi hgood O hO (v ≫ x) (by
      rintro _ ⟨s, rfl⟩
      exact (congrArg pi.left (hxp s)).symm ▸ hpO)
  -- Weighted étale coordinates near a point with closed orbit.
  obtain ⟨n, hn⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace W.hom
  have hn₀ : SmoothOfRelativeDimension n V₀.hom := by
    have h1 : SmoothOfRelativeDimension (0 + n) (i₀.left ≫ W.hom) := inferInstance
    rwa [zero_add, Over.w i₀] at h1
  obtain ⟨V, QV, c₁, c₂, c₃, d₁, d₂, d₃, actV, i₁, j₁, π, hπ, q, z, w, I, hgoodV, hmod₁, oi₁, oj₁,
    hcomm₁, hpull₁, hq, hz, hunit, -, hcase, hclosed, hstab, hetale⟩ :=
    exists_weighted_neighbourhood ℂ V₀ Q₀ π₀ hπ₀ hgood₀ n p₀
  obtain ⟨Y, e₁, sub, hsub, QY, e₂, e₃, e₄, actY, hactY, qY, hqY, hgoodY, η, g, a, -, -, hqa, hη,
    hmono, htriv, hget, hP, -⟩ :=
      exists_affine_toric_chart V QV π hπ hgoodV q n z w I hz hunit hcase hclosed
      hstab hetale
  -- The chart as an open subscheme of `W`.
  have hmod : IsModHom (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X
      (i₁ ≫ i₀) := inferInstance
  have oi : IsOpenImmersion (i₁ ≫ i₀).left := inferInstanceAs (IsOpenImmersion (i₁.left ≫ i₀.left))
  have oj : IsOpenImmersion (j₁ ≫ j₀).left := inferInstanceAs (IsOpenImmersion (j₁.left ≫ j₀.left))
  have hpull : IsPullback (i₁ ≫ i₀).left π.left pi.left (j₁ ≫ j₀).left :=
    hpull₁.paste_horiz hpull₀
  obtain ⟨f, e, hf, he, het, hft, hfin⟩ := exists_chart_over_image hpull (QV.left.basicOpen a) hP
  have hpim : ∀ s, (j₁ ≫ j₀).left ((q ≫ π).left s) = pi.left p := by
    intro s
    have h1 : (q ≫ π) ≫ j₁ ≫ j₀ = (v ≫ x) ≫ pi := by
      calc (q ≫ π) ≫ j₁ ≫ j₀ = (q ≫ π ≫ j₁) ≫ j₀ := by simp only [Category.assoc]
        _ = p₀ ≫ π₀ ≫ j₀ := by rw [hq, Category.assoc]
        _ = (v ≫ x) ≫ pi := by rw [hcomm₀, ← Category.assoc, hp₀]
    have h2 := congrArg (fun k : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ Q => k.left s) h1
    exact h2.trans (congrArg pi.left (hxp s))
  -- The one-parameter subgroup of the torus is injective, since the action is effective.
  have hmonoSub : Mono sub := by
    refine hmono fun u hu => ?_
    obtain ⟨t, ht, ht1⟩ := exists_groupPoint_of_unit ℂ u
    refine ht1 (_heffective t _ ?_)
    have h1 : (TauCeti.translation V t).hom ≫ η = η := htriv t fun C _ _ m => by
      rw [ht C, ← map_zpow, hu m, map_one]
    obtain ⟨s⟩ := hS
    have hne : Nonempty (π.left ⁻¹ᵁ QV.left.basicOpen a).toScheme := ⟨⟨q.left s, hqa ⟨s, rfl⟩⟩⟩
    rw [TauCeti.translation_one]
    exact translation_eq_of_chart (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X
      W V QV (i₁ ≫ i₀) π hπ η.left qY.left (QV.left.basicOpen a) _
      hP t (congrArg CommaMorphism.left h1)
  refine ⟨(j₁ ≫ j₀).left ''ᵁ QV.left.basicOpen a,
    ((isAffineOpen_top QV.left).basicOpen a).image_of_isOpenImmersion _, ?_, Y, e₁, sub, hsub,
    hmonoSub, QY, e₂, e₃, inferInstance, e₄, inferInstance, actY, hactY, qY, hqY, hgoodY,
    f ≫ η.left, ?_, e ≫ g.left, ?_, hft, het, hfin, fun act' hact' => ?_⟩
  · obtain ⟨s⟩ := hS
    exact ⟨(q ≫ π).left s, hqa ⟨s, rfl⟩, hpim s⟩
  · rw [Category.assoc, Over.w η, ← Over.w (i₁ ≫ i₀), ← Category.assoc, hf]
  · rw [Category.assoc, Over.w g, ← Over.w (j₁ ≫ j₀), ← Category.assoc, he]
  · let F : Over.mk ((pi.left ⁻¹ᵁ ((j₁ ≫ j₀).left ''ᵁ QV.left.basicOpen a)).ι ≫ W.hom) ⟶ V :=
      Over.homMk f (by
        change f ≫ V.hom = _
        rw [← Over.w (i₁ ≫ i₀), ← Category.assoc]
        exact congrArg (· ≫ W.hom) hf)
    have hF : F ≫ i₁ ≫ i₀ = Over.homMk
        (pi.left ⁻¹ᵁ ((j₁ ≫ j₀).left ''ᵁ QV.left.basicOpen a)).ι rfl := Over.OverMorphism.ext hf
    have hmonoi : Mono (i₁ ≫ i₀) := Over.mono_of_mono_left _
    have hFi : IsModHom (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X (F ≫ i₁ ≫ i₀) := by
      rw [hF]
      exact hact'
    have hFmod : IsModHom (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X F := by
      rw [TauCeti.isModHom_iff_map_smul]
      intro T t y
      rw [← cancel_mono (i₁ ≫ i₀), Category.assoc, IsModHom.map_smul, IsModHom.map_smul,
        Category.assoc]
    exact inferInstanceAs
      (IsModHom (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X (F ≫ η))

end HodgeAtoms
