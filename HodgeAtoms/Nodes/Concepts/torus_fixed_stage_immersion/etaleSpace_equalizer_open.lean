module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection

import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension


/-- A monomorphism representing equality of two sections of a presheaf with an étale atlas étale over the base is an open immersion. -/
theorem etaleSpace_equalizer_open
    {P : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u} (q : F ⟶ yoneda.obj P)
    (hq : Stack.HoldsViaSome @Etale q) (s t' : F.obj (op P))
    (hs : q.app (op P) s = 𝟙 P) (ht : q.app (op P) t' = 𝟙 P)
    {E : Scheme.{u}} (e : E ⟶ P) [Mono e]
    (he : ∀ (Y : Scheme.{u}) (c : Y ⟶ P),
        F.map c.op s = F.map c.op t' ↔ ∃ d : Y ⟶ E, d ≫ e = c) :
    IsOpenImmersion e := by
  obtain ⟨π, hU⟩ := hq
  let u : π.U ⟶ P := yoneda.preimage (π.a ≫ q)
  have hu : Etale u := hU
  let σs : yoneda.obj P ⟶ F := yonedaEquiv.symm s
  let σt : yoneda.obj P ⟶ F := yonedaEquiv.symm t'
  have hσs : σs ≫ q = 𝟙 (yoneda.obj P) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hs]
    rfl
  have hσt : σt ≫ q = 𝟙 (yoneda.obj P) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ht]
    rfl
  have hsec_eq : ∀ {Y : Scheme.{u}} (c : Y ⟶ P),
      yoneda.map c ≫ σs = yoneda.map c ≫ σt ↔ F.map c.op s = F.map c.op t' := by
    intro Y c
    simp only [σs, σt, yonedaEquiv_symm_naturality_left]
    exact yonedaEquiv.symm.injective.eq_iff
  have rep := π.isEtaleAtlas.etale.rep
  let Us : Scheme.{u} := rep.pullback σs
  let Ut : Scheme.{u} := rep.pullback σt
  let ps : Us ⟶ P := rep.snd σs
  let pt : Ut ⟶ P := rep.snd σt
  have hps_et : Etale ps := π.isEtaleAtlas.etale.property_snd σs
  have hps_surj : Surjective ps := π.isEtaleAtlas.surjective.property_snd σs
  have hpt_et : Etale pt := π.isEtaleAtlas.etale.property_snd σt
  let rs : Us ⟶ π.U := yoneda.preimage (rep.fst σs)
  let rt : Ut ⟶ π.U := yoneda.preimage (rep.fst σt)
  have hrs_w : yoneda.map rs ≫ π.a = yoneda.map ps ≫ σs := by
    rw [yoneda.map_preimage]
    exact (rep.isPullback σs).w
  have hrt_w : yoneda.map rt ≫ π.a = yoneda.map pt ≫ σt := by
    rw [yoneda.map_preimage]
    exact (rep.isPullback σt).w
  have hrs_u : rs ≫ u = ps := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map u = π.a ≫ q from yoneda.map_preimage _,
      ← Category.assoc, hrs_w, Category.assoc, hσs, Category.comp_id]
  have hrt_u : rt ≫ u = pt := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map u = π.a ≫ q from yoneda.map_preimage _,
      ← Category.assoc, hrt_w, Category.assoc, hσt, Category.comp_id]
  have hrt_et : Etale rt := by
    have : Etale (rt ≫ u) := by rw [hrt_u]; exact hpt_et
    exact AlgebraicGeometry.Etale.of_comp rt u
  let W : Scheme.{u} := pullback rs rt
  let w₁ : W ⟶ Us := pullback.fst rs rt
  let w₂ : W ⟶ Ut := pullback.snd rs rt
  have hw_p : w₁ ≫ ps = w₂ ≫ pt := by
    rw [← hrs_u, ← hrt_u, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ u) pullback.condition
  have hw_sec : F.map (w₁ ≫ ps).op s = F.map (w₁ ≫ ps).op t' := by
    rw [← hsec_eq]
    calc
      yoneda.map (w₁ ≫ ps) ≫ σs
          = yoneda.map w₁ ≫ yoneda.map ps ≫ σs := by rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map w₁ ≫ yoneda.map rs ≫ π.a := by rw [hrs_w]
      _ = yoneda.map (w₁ ≫ rs) ≫ π.a := by rw [← Category.assoc, ← Functor.map_comp]
      _ = yoneda.map (w₂ ≫ rt) ≫ π.a := by rw [pullback.condition]
      _ = yoneda.map w₂ ≫ yoneda.map rt ≫ π.a := by rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map w₂ ≫ yoneda.map pt ≫ σt := by rw [hrt_w]
      _ = yoneda.map (w₂ ≫ pt) ≫ σt := by rw [← Category.assoc, ← Functor.map_comp]
      _ = yoneda.map (w₁ ≫ ps) ≫ σt := by rw [hw_p]
  obtain ⟨wE, hwE⟩ := (he W (w₁ ≫ ps)).mp hw_sec
  have hw_sq : w₁ ≫ ps = wE ≫ e := hwE.symm
  let liftFn : ∀ c : PullbackCone ps e, c.pt ⟶ W := fun c =>
    have hc_sec : yoneda.map (c.fst ≫ ps) ≫ σs = yoneda.map (c.fst ≫ ps) ≫ σt :=
      (hsec_eq (c.fst ≫ ps)).mpr ((he c.pt (c.fst ≫ ps)).mpr ⟨c.snd, c.condition.symm⟩)
    have hsq : yoneda.map (c.fst ≫ rs) ≫ π.a = yoneda.map (c.fst ≫ ps) ≫ σt := by
      rw [← hc_sec, Functor.map_comp, Category.assoc, hrs_w, ← Category.assoc, ← Functor.map_comp]
    let ft : c.pt ⟶ Ut :=
      yoneda.preimage ((rep.isPullback σt).lift (yoneda.map (c.fst ≫ rs))
        (yoneda.map (c.fst ≫ ps)) hsq)
    have hft_rt : ft ≫ rt = c.fst ≫ rs := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      exact (rep.isPullback σt).lift_fst _ _ _
    pullback.lift c.fst ft hft_rt.symm
  have hpb : IsPullback w₁ wE ps e := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw_sq liftFn ?_ ?_ ?_)
    · intro c
      exact pullback.lift_fst _ _ _
    · intro c
      rw [← cancel_mono e, Category.assoc, hwE, ← Category.assoc, pullback.lift_fst]
      exact c.condition
    · intro c m hm₁ _
      apply pullback.hom_ext
      · rw [hm₁, pullback.lift_fst]
      · rw [pullback.lift_snd]
        apply yoneda.map_injective
        rw [yoneda.map_preimage]
        apply (rep.isPullback σt).hom_ext
        · rw [(rep.isPullback σt).lift_fst]
          rw [show rep.fst σt = yoneda.map rt from (yoneda.map_preimage _).symm,
            ← Functor.map_comp, Category.assoc,
            show w₂ ≫ rt = w₁ ≫ rs from pullback.condition.symm,
            ← Category.assoc, hm₁]
        · rw [(rep.isPullback σt).lift_snd]
          rw [← Functor.map_comp, Category.assoc,
            show w₂ ≫ pt = w₁ ≫ ps from hw_p.symm,
            ← Category.assoc, hm₁]
  have hwE_et : Etale wE :=
    MorphismProperty.of_isPullback (P := @Etale) hpb hps_et
  have hwE_surj : Surjective wE :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb hps_surj
  have hw₁_et : Etale w₁ := inferInstance
  have hwEe_et : Etale (wE ≫ e) := by
    rw [hwE]
    exact Etale.etale_comp w₁ ps
  have he_et : Etale e :=
    Stacks.Etale.etale_of_comp_surjective_etale wE e
  obtain ⟨hflat, -, hlfp⟩ := Etale.iff_flat_and_formallyUnramified.mp he_et
  exact AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono e

end HodgeAtoms
