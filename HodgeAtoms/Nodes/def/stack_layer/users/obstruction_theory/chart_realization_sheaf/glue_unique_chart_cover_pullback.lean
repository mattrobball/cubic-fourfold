module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Pullback step for `chartRealization_glueUnique_chartCover`: a small family of scheme
objects over `X` whose induced scheme-chart maps cover `X.U` in the fppf topology pulls back
along any morphism `f : Y ⟶ X` of scheme objects to a small family over `Y` whose induced
scheme-chart maps cover `Y.U` in the fppf topology, compatibly with the original family. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_chart_cover_pullback"]
theorem chartRealization_glueUnique_chartCover_pullback (S : SchPseudofunctor.{u})
    {X Y : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)}
    (f : Y ⟶ X)
    {ι : Type u}
    {C : ι → InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)}
    {c : ∀ i, C i ⟶ X}
    {g : ∀ i, (C i).U ⟶ X.U}
    (hg : ∀ i, g i = AlgSpace.ofScheme.preimage
      ((C i).chart.inv ≫ (c i).hom.φ ≫ X.chart.hom))
    (hcov : ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ X.U)),
      (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀) :
    ∃ (P : ι → InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object))
      (d : ∀ i, P i ⟶ Y)
      (p : ∀ i, P i ⟶ C i)
      (g' : ∀ i, (P i).U ⟶ Y.U),
      (∀ i, d i ≫ f = p i ≫ c i) ∧
      (∀ i, g' i = AlgSpace.ofScheme.preimage
        ((P i).chart.inv ≫ (d i).hom.φ ≫ Y.chart.hom)) ∧
      (∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ Y.U)),
        (⨆ i, Presheaf.imageSieve (yoneda.map (g' i)) b) ∈ Scheme.fppfTopology T₀) := by
  classical
  /- A morphism of étale objects is étale on algebraic spaces. The Deligne–Mumford
  hypothesis in `etaleSiteHom_isEtale` is not used by its proof. -/
  have etaleObjectHom_isEtale {A B : AlgebraicSpaceEtaleObject S} (k : A ⟶ B) :
      IsEtaleSpaceHom k.φ := by
    refine (isEtaleSpaceHom_iff _).2
      ⟨fun T => (ofAlgSpace A.V).isGroupoid T, fun T => (ofAlgSpace B.V).isGroupoid T,
        fun T t => ?_⟩
    let tX : (schemeStack T).toSchPseudofunctor ⟶ S :=
      t ≫ (B.v : (ofAlgSpace B.V).toSchPseudofunctor ⟶ S)
    obtain ⟨RU, hU⟩ := A.isEtale.2.2 T tX
    obtain ⟨RV, hV⟩ := B.isEtale.2.2 T tX
    obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
      (A.v : (ofAlgSpace A.V).toSchPseudofunctor ⟶ S)
      (B.v : (ofAlgSpace B.V).toSchPseudofunctor ⟶ S)
      k.φ (EtaleSiteHom.α k) (fun m x => EtaleSiteHom.α_naturality k m x) t RU RV
    have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
      ψ σ _ eP h₁ h₂ h₃ hU hV
    obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := A.V) (Y := B.V)
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap k.φ.hom) (t := t)
      (isAlgebraicSpace_pullback k.φ.hom (homOfStrongTrans t)
        A.V.property (IsAlgebraicSpace.yoneda_obj T) B.V.property)
      (IsPullback.of_hasPullback k.φ.hom (homOfStrongTrans t))
    refine ⟨R, ?_⟩
    have key : ∀ {Q : SchemePresheaf.{u}}
        (eQ : Q = pullback k.φ.hom (homOfStrongTrans t)),
        HoldsViaSome @Etale (eqToHom eQ ≫ pullback.snd k.φ.hom (homOfStrongTrans t)) := by
      rintro Q rfl
      rw [eqToHom_refl, Category.id_comp]
      exact hq
    rw [hb]
    exact key e
  let fU : Y.U ⟶ X.U :=
    AlgSpace.ofScheme.preimage (Y.chart.inv ≫ f.hom.φ ≫ X.chart.hom)
  have hmapf : AlgSpace.ofScheme.map fU =
      Y.chart.inv ≫ f.hom.φ ≫ X.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hmapg (i) : AlgSpace.ofScheme.map (g i) =
      (C i).chart.inv ≫ (c i).hom.φ ≫ X.chart.hom := by
    rw [hg i]
    exact AlgSpace.ofScheme.map_preimage _
  let Wi (i : ι) : Scheme.{u} := pullback (g i) fU
  let pSnd (i : ι) : AlgSpace.ofScheme.obj (Wi i) ⟶ Y.object.V :=
    AlgSpace.ofScheme.map (pullback.snd (g i) fU) ≫ Y.chart.inv
  let pFst (i : ι) : AlgSpace.ofScheme.obj (Wi i) ⟶ (C i).object.V :=
    AlgSpace.ofScheme.map (pullback.fst (g i) fU) ≫ (C i).chart.inv
  have htri (i) : pFst i ≫ (c i).hom.φ = pSnd i ≫ f.hom.φ := by
    have hcond := congrArg AlgSpace.ofScheme.map
      (pullback.condition (f := g i) (g := fU))
    rw [Functor.map_comp, Functor.map_comp, hmapg i, hmapf] at hcond
    have hcond' : pFst i ≫ (c i).hom.φ ≫ X.chart.hom =
        pSnd i ≫ f.hom.φ ≫ X.chart.hom := by
      simpa [pFst, pSnd, Category.assoc] using hcond
    exact (cancel_mono X.chart.hom).mp hcond'
  have hpb (i) : IsPullback (pFst i).hom (pSnd i).hom ((c i).hom.φ).hom f.hom.φ.hom := by
    refine IsPullback.of_iso
      (yoneda.map_isPullback (IsPullback.of_hasPullback (g i) fU))
      (Iso.refl _)
      ((AlgSpace.toPresheaf.mapIso (C i).chart).symm)
      ((AlgSpace.toPresheaf.mapIso Y.chart).symm)
      ((AlgSpace.toPresheaf.mapIso X.chart).symm)
      ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Iso.symm_hom, Functor.mapIso_inv]
      rfl
    · simp only [Iso.refl_hom, Iso.symm_hom, Functor.mapIso_inv]
      rfl
    · simp only [Iso.symm_hom, Functor.mapIso_inv]
      rw [ObjectProperty.ι_map, ObjectProperty.ι_map, ← AlgSpace.ofScheme_map_hom]
      have hunit : X.chart.hom.hom ≫ X.chart.inv.hom = 𝟙 _ :=
        ObjectProperty.isoHom_inv_id_hom X.chart
      have hh := congrArg (fun k => k.hom) (hmapg i)
      calc
        (AlgSpace.ofScheme.map (g i)).hom ≫ X.chart.inv.hom =
            ((C i).chart.inv ≫ (c i).hom.φ ≫ X.chart.hom).hom ≫ X.chart.inv.hom := by
          rw [hh]
        _ = (C i).chart.inv.hom ≫ (c i).hom.φ.hom := by
          change (((C i).chart.inv.hom ≫ (c i).hom.φ.hom) ≫ X.chart.hom.hom) ≫
              X.chart.inv.hom = _
          rw [Category.assoc, hunit]
          simp
    · simp only [Iso.symm_hom, Functor.mapIso_inv]
      rw [ObjectProperty.ι_map, ObjectProperty.ι_map, ← AlgSpace.ofScheme_map_hom]
      have hunit : X.chart.hom.hom ≫ X.chart.inv.hom = 𝟙 _ :=
        ObjectProperty.isoHom_inv_id_hom X.chart
      have hh := congrArg (fun k => k.hom) hmapf
      calc
        (AlgSpace.ofScheme.map fU).hom ≫ X.chart.inv.hom =
            (Y.chart.inv ≫ f.hom.φ ≫ X.chart.hom).hom ≫ X.chart.inv.hom := by
          rw [hh]
        _ = Y.chart.inv.hom ≫ f.hom.φ.hom := by
          change ((Y.chart.inv.hom ≫ f.hom.φ.hom) ≫ X.chart.hom.hom) ≫
              X.chart.inv.hom = _
          rw [Category.assoc, hunit]
          simp
  have hpSnd (i) : IsEtaleSpaceHom (pSnd i) :=
    isEtaleSpaceHom_of_isPullback_fst (pSnd i) (pFst i) f.hom.φ (c i).hom.φ
      (hpb i).flip (etaleObjectHom_isEtale (c i).hom)
  let Pobj (i : ι) : AlgebraicSpaceEtaleObject S :=
    { V := AlgSpace.ofScheme.obj (Wi i)
      v := (CategoryTheory.Pseudofunctor.ofPresheafMap (pSnd i).hom).vcomp Y.object.v
      isEtale := compositionRepresentableEtale _
        Y.object.v ((isEtaleSpaceHom_iff (pSnd i)).1 (hpSnd i)) Y.object.isEtale }
  let P (i : ι) : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object) :=
    { object := Pobj i
      U := Wi i
      chart := Iso.refl _ }
  let dHom (i : ι) : Pobj i ⟶ Y.object :=
    { φ := pSnd i
      iso := Iso.refl _ }
  let d (i : ι) : P i ⟶ Y := InducedCategory.homMk (dHom i)
  have hp_exists (i) : ∃ pHom : Pobj i ⟶ (C i).object,
      pHom ≫ (c i).hom = dHom i ≫ f.hom :=
    etaleSiteHom_exists_lift (dHom i ≫ f.hom) (c i).hom (pFst i) (htri i)
  choose pHom hpHom using hp_exists
  let p (i : ι) : P i ⟶ C i := InducedCategory.homMk (pHom i)
  let g' (i : ι) : (P i).U ⟶ Y.U :=
    AlgSpace.ofScheme.preimage ((P i).chart.inv ≫ (d i).hom.φ ≫ Y.chart.hom)
  have hg' (i) : g' i = pullback.snd (g i) fU := by
    have hcomp : (P i).chart.inv ≫ (d i).hom.φ ≫ Y.chart.hom =
        AlgSpace.ofScheme.map (pullback.snd (g i) fU) := by
      simp only [P, d, InducedCategory.homMk_hom, dHom, Iso.refl_inv, pSnd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact Category.id_comp _
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage, hcomp]
  refine ⟨P, d, p, g', ?_, ?_, ?_⟩
  · intro i
    apply InducedCategory.hom_ext
    simpa only [d, p, InducedCategory.comp_hom, InducedCategory.homMk_hom] using
      (hpHom i).symm
  · intro i
    rfl
  · intro T₀ b
    refine Scheme.fppfTopology.superset_covering ?_ (hcov T₀ (b ≫ fU))
    intro Z a ha
    simp only [iSup, Sieve.sSup_apply, Set.mem_range] at ha
    rcases ha with ⟨_, ⟨i, rfl⟩, hS⟩
    rw [Presheaf.imageSieve_apply] at hS
    obtain ⟨t, ht⟩ := hS
    have hfac : t ≫ g i = (a ≫ b) ≫ fU := by
      simpa [Category.assoc] using ht
    rw [iSup, Sieve.sSup_apply]
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [Presheaf.imageSieve_apply, hg' i]
    refine ⟨pullback.lift t (a ≫ b) hfac, ?_⟩
    simp

end HodgeAtoms.Stack
