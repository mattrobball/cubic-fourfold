module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.SmoothnessOverNoetherianBase
import StacksFrontier.AlgebraicGeometry.Smooth.NilpotentLifting
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Smoothness of an algebraic space over a scheme from lifting points -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A map from an algebraic space to a locally Noetherian scheme which is locally of finite type on
some étale presentation is smooth on that presentation, if its points lift along every small
extension of Artinian local rings of finite type over the base. -/
theorem holdsViaSome_smooth_of_lifts {F : SchemePresheaf.{u}} {S : Scheme.{u}}
    [IsLocallyNoetherian S] (q : F ⟶ yoneda.obj S) (hq : HoldsViaSome @LocallyOfFiniteType q)
    (hlift : ∀ ⦃B' B : CommRingCat.{u}⦄ (φ : B' ⟶ B),
      Stacks.InfinitesimalLifting.IsSmallExtension φ →
      ∀ (α : yoneda.obj (Spec B) ⟶ F) (β : Spec B' ⟶ S), LocallyOfFiniteType β →
        α ≫ q = yoneda.map (Spec.map φ ≫ β) →
        ∃ γ : yoneda.obj (Spec B') ⟶ F,
          yoneda.map (Spec.map φ) ≫ γ = α ∧ γ ≫ q = yoneda.map β) :
    HoldsViaSome @Smooth q := by
  obtain ⟨π, hπ⟩ := hq
  have hr : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) := hπ
  have hrm : yoneda.map (yoneda.preimage (π.a ≫ q)) = π.a ≫ q := yoneda.map_preimage _
  refine ⟨π, (Stacks.AlgebraicGeometry.smooth_iff_lifts_finiteType_smallExtensions _).mpr ?_⟩
  intro B' B φ hφ a β hβ hcomm
  have hB' : IsLocalRing B' := hφ.1
  have hB : IsLocalRing B := hφ.2.1
  have hAB' : IsArtinianRing B' := hφ.2.2.1
  have hs : Function.Surjective φ.hom := hφ.2.2.2.2.1
  have hn : IsNilpotent (RingHom.ker φ.hom) := by
    obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B').mp inferInstance
    exact ⟨k, eq_bot_iff.mpr ((Ideal.pow_right_mono
      (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ.hom)) k).trans hk.le)⟩
  obtain ⟨γ, hγ, hγq⟩ := hlift φ hφ (yoneda.map a ≫ π.a) β hβ.1 (by
    rw [Category.assoc, ← hrm, ← yoneda.map_comp, hcomm])
  have hf := π.isEtaleAtlas.relativelyRepresentable
  have hsq := hf.isPullback' γ
  have het : Etale (hf.snd γ) := π.isEtaleAtlas.etale_snd γ
  let l : Spec B ⟶ hf.pullback γ :=
    yoneda.preimage (hsq.lift (yoneda.map a) (yoneda.map (Spec.map φ)) hγ.symm)
  have hl : yoneda.map l = hsq.lift (yoneda.map a) (yoneda.map (Spec.map φ)) hγ.symm :=
    yoneda.map_preimage _
  have hl₁ : l ≫ hf.fst' γ = a := yoneda.map_injective (by
    rw [yoneda.map_comp, hl, hsq.lift_fst])
  have hl₂ : l ≫ hf.snd γ = Spec.map φ := yoneda.map_injective (by
    rw [yoneda.map_comp, hl, hsq.lift_snd])
  obtain ⟨g, hg, hgl⟩ := Stacks.Smooth.exists_lift_of_surjective (hf.snd γ) φ hs hn l (𝟙 _)
    (by rw [hl₂, Category.comp_id])
  refine ⟨g ≫ hf.fst' γ, by rw [← Category.assoc, hgl, hl₁], yoneda.map_injective ?_⟩
  have h1 : yoneda.map (hf.fst' γ) ≫ π.a = yoneda.map (hf.snd γ) ≫ γ := hsq.w
  rw [yoneda.map_comp, yoneda.map_comp, hrm, Category.assoc, ← Category.assoc _ π.a q, h1,
    Category.assoc, hγq, ← yoneda.map_comp, ← yoneda.map_comp, ← Category.assoc, hg,
    Category.id_comp]

end HodgeAtoms.Stack
