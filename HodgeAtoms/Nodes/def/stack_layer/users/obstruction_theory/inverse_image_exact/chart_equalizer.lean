module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Chart equalizer (step 1-2 of assessment #653 for `inverse_image_exact`)

Two parallel arrows between stored charts over `X` are equalized by a stored
chart, universally for site arrows.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Two parallel site arrows `a b : V ⟶ W` between stored charts over `X` are
equalized by a stored chart `E` with a site arrow `e : E ⟶ V`, and `e` is
universal: every site arrow `g : Y ⟶ V` equalizing `a` and `b` factors uniquely
through `e`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.inverse_image_exact.chart_equalizer"]
theorem inverseImageChartEqualizerSiteArrow {X : AlgSpace.{u}}
    (V W : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor)
    (a b : V.object ⟶ W.object) :
    ∃ (E : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor)
      (e : E.object ⟶ V.object),
      e ≫ a = e ≫ b ∧
      (∀ {Y : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor}
        (g : Y.object ⟶ V.object), g ≫ a = g ≫ b →
        ∃! k : Y.object ⟶ E.object, k ≫ e = g) ∧
      (∀ {Y : AlgSpace.{u}} (g : Y ⟶ V.object.V), g ≫ a.φ = g ≫ b.φ →
        ∃! l : Y ⟶ E.object.V, l ≫ e.φ = g) := by
  obtain ⟨Z, i, hi_et, hi_pt, hi_univ⟩ :=
    chartEqualizerLocus W.object a.φ b.φ (a.iso.symm.trans b.iso)
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (ofAlgSpace X).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun C M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  have hcomp : ∀ {P Q R : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
      (u : P ⟶ Q) (w : Q ⟶ R), (u ≫ w).φ = u.φ ≫ w.φ := fun u w => rfl
  have hi_eq : i ≫ a.φ = i ≫ b.φ := by
    apply ObjectProperty.hom_ext
    ext T z
    obtain ⟨h, -⟩ := hi_pt T z
    exact h
  let f : V.U ⟶ W.U :=
    AlgSpace.ofScheme.preimage (V.chart.inv ≫ a.φ ≫ W.chart.hom)
  let g : V.U ⟶ W.U :=
    AlgSpace.ofScheme.preimage (V.chart.inv ≫ b.φ ≫ W.chart.hom)
  have hf : AlgSpace.ofScheme.map f = V.chart.inv ≫ a.φ ≫ W.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hg : AlgSpace.ofScheme.map g = V.chart.inv ≫ b.φ ≫ W.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hlift : (i ≫ V.chart.hom).hom ≫ yoneda.map f =
      (i ≫ V.chart.hom).hom ≫ yoneda.map g := by
    have key : (i ≫ V.chart.hom) ≫ AlgSpace.ofScheme.map f =
        (i ≫ V.chart.hom) ≫ AlgSpace.ofScheme.map g := by
      rw [hf, hg]
      calc (i ≫ V.chart.hom) ≫ (V.chart.inv ≫ a.φ ≫ W.chart.hom)
          = i ≫ ((V.chart.hom ≫ V.chart.inv) ≫ a.φ) ≫ W.chart.hom := by
            simp only [Category.assoc]
        _ = i ≫ a.φ ≫ W.chart.hom := by
            rw [V.chart.hom_inv_id]; simp
        _ = i ≫ b.φ ≫ W.chart.hom := congrArg (· ≫ W.chart.hom) hi_eq
        _ = i ≫ ((V.chart.hom ≫ V.chart.inv) ≫ b.φ) ≫ W.chart.hom := by
            rw [V.chart.hom_inv_id]; simp
        _ = (i ≫ V.chart.hom) ≫ (V.chart.inv ≫ b.φ ≫ W.chart.hom) := by
            simp only [Category.assoc]
    have key2 := congrArg (fun q : Z ⟶ AlgSpace.ofScheme.obj W.U => q.hom) key
    simpa [AlgSpace.ofScheme_map_hom] using key2
  have hfork := isLimitForkMapOfIsLimit yoneda (equalizer.condition f g)
    (equalizerIsEqualizer f g)
  let φpres := Fork.IsLimit.lift hfork (i ≫ V.chart.hom).hom hlift
  let φ : Z ⟶ AlgSpace.ofScheme.obj (equalizer f g) := ObjectProperty.homMk φpres
  have hφfac : φ ≫ AlgSpace.ofScheme.map (equalizer.ι f g) = i ≫ V.chart.hom := by
    apply ObjectProperty.hom_ext
    show φ.hom ≫ (AlgSpace.ofScheme.map (equalizer.ι f g)).hom = (i ≫ V.chart.hom).hom
    rw [AlgSpace.ofScheme_map_hom]
    exact Fork.IsLimit.lift_ι hfork
  let g' : AlgSpace.ofScheme.obj (equalizer f g) ⟶ V.object.V :=
    AlgSpace.ofScheme.map (equalizer.ι f g) ≫ V.chart.inv
  have hg'eq : g' ≫ a.φ = g' ≫ b.φ := by
    apply (cancel_mono W.chart.hom).mp
    calc g' ≫ a.φ ≫ W.chart.hom
        = AlgSpace.ofScheme.map (equalizer.ι f g ≫ f) := by
          show (AlgSpace.ofScheme.map (equalizer.ι f g) ≫ V.chart.inv) ≫ a.φ ≫
              W.chart.hom = _
          rw [AlgSpace.ofScheme.map_comp, hf]
          simp only [Category.assoc]
      _ = AlgSpace.ofScheme.map (equalizer.ι f g ≫ g) := by
          rw [equalizer.condition f g]
      _ = g' ≫ b.φ ≫ W.chart.hom := by
          show AlgSpace.ofScheme.map (equalizer.ι f g ≫ g) =
            (AlgSpace.ofScheme.map (equalizer.ι f g) ≫ V.chart.inv) ≫ b.φ ≫ W.chart.hom
          rw [AlgSpace.ofScheme.map_comp, hg]
          simp only [Category.assoc]
  have hpt' : ∀ (T : Scheme.{u}ᵒᵖ)
      (y : (AlgSpace.ofScheme.obj (equalizer f g)).obj.obj T),
      ∃ h : a.φ.hom.app T (g'.hom.app T y) = b.φ.hom.app T (g'.hom.app T y),
        ((a.iso.symm.trans b.iso).hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk (g'.hom.app T y))) =
          (W.object.v.app ⟨T⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (X := T) h) := by
    intro T y
    have happ : a.φ.hom.app T (g'.hom.app T y) = b.φ.hom.app T (g'.hom.app T y) :=
      congrArg (fun q : AlgSpace.ofScheme.obj (equalizer f g) ⟶ W.object.V =>
        q.hom.app T y) hg'eq
    exact ⟨happ, (hsub T _ _).elim _ _⟩
  obtain ⟨ψ, hψ, -⟩ := hi_univ g' hpt'
  have hφψ : φ ≫ ψ = 𝟙 Z := by
    obtain ⟨l, -, huniq⟩ := hi_univ i hi_pt
    have e1 : φ ≫ ψ = l := huniq (φ ≫ ψ) (by
      calc φ ≫ ψ ≫ i = φ ≫ g' := by rw [hψ]
        _ = i := by
          show φ ≫ (AlgSpace.ofScheme.map (equalizer.ι f g) ≫ V.chart.inv) = i
          rw [← Category.assoc, hφfac, Category.assoc, V.chart.hom_inv_id,
            Category.comp_id])
    have e2 : 𝟙 Z = l := huniq (𝟙 Z) (Category.id_comp i)
    exact e1.trans e2.symm
  have hψφ : ψ ≫ φ = 𝟙 (AlgSpace.ofScheme.obj (equalizer f g)) := by
    apply ObjectProperty.hom_ext
    apply Fork.IsLimit.hom_ext hfork
    have step1 : φ.hom ≫ yoneda.map (equalizer.ι f g) = (i ≫ V.chart.hom).hom :=
      Fork.IsLimit.lift_ι hfork
    have hgg : g' ≫ V.chart.hom = AlgSpace.ofScheme.map (equalizer.ι f g) := by
      show (AlgSpace.ofScheme.map (equalizer.ι f g) ≫ V.chart.inv) ≫ V.chart.hom = _
      simp only [Category.assoc, V.chart.inv_hom_id, Category.comp_id]
    calc (ψ ≫ φ).hom ≫ yoneda.map (equalizer.ι f g)
        = ψ.hom ≫ (φ.hom ≫ yoneda.map (equalizer.ι f g)) := Category.assoc _ _ _
      _ = ψ.hom ≫ (i ≫ V.chart.hom).hom := by rw [step1]
      _ = (ψ ≫ i).hom ≫ V.chart.hom.hom := by
          show ψ.hom ≫ (i.hom ≫ V.chart.hom.hom) = (ψ.hom ≫ i.hom) ≫ V.chart.hom.hom
          exact (Category.assoc _ _ _).symm
      _ = g'.hom ≫ V.chart.hom.hom := by rw [hψ]
      _ = yoneda.map (equalizer.ι f g) := by
          have h2 := congrArg (fun q : AlgSpace.ofScheme.obj (equalizer f g) ⟶
              AlgSpace.ofScheme.obj V.U => q.hom) hgg
          exact h2.trans (AlgSpace.ofScheme_map_hom _)
      _ = (𝟙 (yoneda.obj (equalizer f g))) ≫ yoneda.map (equalizer.ι f g) :=
          (Category.id_comp _).symm
  let Eobj : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    ⟨Z, (Pseudofunctor.ofPresheafMap i.hom ≫
        (V.object.v : (ofAlgSpace V.object.V).toSchPseudofunctor ⟶
          (ofAlgSpace X).toSchPseudofunctor) :
      (ofAlgSpace Z).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff i).1 hi_et)
        V.object.isEtale⟩
  refine ⟨⟨Eobj, equalizer f g, ⟨φ, ψ, hφψ, hψφ⟩⟩,
    ⟨i, Iso.refl _⟩, ?_, ?_, ?_⟩
  · apply inverseImageChartProductSiteHom_eq_of_φ_eq
    rw [hcomp, hcomp]
    exact hi_eq
  · intro Y g hg
    have hgφ : g.φ ≫ a.φ = g.φ ≫ b.φ := by
      have h2 := congrArg EtaleSiteHom.φ hg
      rwa [hcomp, hcomp] at h2
    have hptg : ∀ (T : Scheme.{u}ᵒᵖ) (y : Y.object.V.obj.obj T),
        ∃ h : a.φ.hom.app T (g.φ.hom.app T y) = b.φ.hom.app T (g.φ.hom.app T y),
          ((a.iso.symm.trans b.iso).hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk (g.φ.hom.app T y))) =
            (W.object.v.app ⟨T⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk (X := T) h) := by
      intro T y
      have happ : a.φ.hom.app T (g.φ.hom.app T y) = b.φ.hom.app T (g.φ.hom.app T y) :=
        congrArg (fun q : Y.object.V ⟶ W.object.V => q.hom.app T y) hgφ
      exact ⟨happ, (hsub T _ _).elim _ _⟩
    obtain ⟨l, hl, huniq⟩ := hi_univ g.φ hptg
    let k : Y.object ⟶ Eobj := ⟨l, by
      refine g.iso.trans ?_
      rw [← hl]
      refine (Bicategory.whiskerRightIso
        (Pseudofunctor.ofPresheafMapComp l.hom i.hom) _).trans ?_
      exact Bicategory.associator _ _ _⟩
    refine ⟨k, ?_, ?_⟩
    · apply inverseImageChartProductSiteHom_eq_of_φ_eq
      rw [hcomp]
      exact hl
    · intro k' hk'
      have hkφ : k'.φ = l := by
        apply huniq
        have h2 := congrArg EtaleSiteHom.φ hk'
        rwa [hcomp] at h2
      apply inverseImageChartProductSiteHom_eq_of_φ_eq
      exact hkφ
  · intro Y g hg
    obtain ⟨l, hl, huniq⟩ := hi_univ g (fun T y =>
      ⟨congrArg (fun q : Y ⟶ W.object.V => q.hom.app T y) hg, (hsub T _ _).elim _ _⟩)
    exact ⟨l, hl, huniq⟩

end HodgeAtoms.Stack

