module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_sections_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.Sheafify

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative
open HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local instance affineSectionsStrongTransCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- The property of a morphism of affine charts that its underlying map of algebraic spaces is étale. -/
def affineChartEtale (Z : StackInGroupoids.{u}) :
    MorphismProperty (AffineSchemeChart Z) :=
  fun _ _ f => IsEtaleSpaceHom (EtaleSiteHom.φ ((affineChartInclusion Z).map f))

-- test: inclusion map on morphisms and its varphi

-- étale iff underlying scheme map étale
lemma affineChartEtale_iff {Z : StackInGroupoids.{u}} {X Y : AffineSchemeChart Z}
    (f : X ⟶ Y) :
    affineChartEtale Z f ↔ Etale (chartSchemeMap f) := by
  constructor
  · intro h
    have h1 : IsEtaleSpaceHom ((chartIso X).inv ≫
        (EtaleSiteHom.φ ((affineChartInclusion Z).map f)) ≫ (chartIso Y).hom) :=
      isEtaleSpaceHom_comp ((chartIso X).inv ≫ EtaleSiteHom.φ ((affineChartInclusion Z).map f))
        (chartIso Y).hom
        (isEtaleSpaceHom_comp (chartIso X).inv (EtaleSiteHom.φ ((affineChartInclusion Z).map f))
          (iso_isEtaleSpaceHom (chartIso X).symm) h)
        (iso_isEtaleSpaceHom (chartIso Y))
    rw [← ofScheme_map_chartSchemeMap f] at h1
    have h2 : IsEtaleSpaceHom (AlgSpace.ofScheme.map (chartSchemeMap f)) := h1
    have h3 : HoldsViaSome @Etale (yoneda.map (chartSchemeMap f)) := by
      have := holdsViaSome_etale_of_isEtaleSpaceHom (AlgSpace.ofScheme.map (chartSchemeMap f)) h2
      simpa only [AlgSpace.ofScheme_map_hom] using this
    exact (holdsViaSome_etale_iff_scheme_etale_component (chartSchemeMap f)).1 h3
  · intro hE
    have hg : AlgSpace.ofScheme.map (chartSchemeMap f) =
        (chartIso X).inv ≫ (EtaleSiteHom.φ ((affineChartInclusion Z).map f)) ≫ (chartIso Y).hom :=
      ofScheme_map_chartSchemeMap f
    have h1 : IsEtaleSpaceHom (AlgSpace.ofScheme.map (chartSchemeMap f)) :=
      isEtaleSpaceHom_ofSchemeMap (chartSchemeMap f)
    have h2 : IsEtaleSpaceHom ((chartIso X).hom ≫ AlgSpace.ofScheme.map (chartSchemeMap f) ≫
        (chartIso Y).inv) :=
      isEtaleSpaceHom_comp ((chartIso X).hom ≫ AlgSpace.ofScheme.map (chartSchemeMap f))
        (chartIso Y).inv
        (isEtaleSpaceHom_comp (chartIso X).hom (AlgSpace.ofScheme.map (chartSchemeMap f))
          (iso_isEtaleSpaceHom (chartIso X)) h1)
        (iso_isEtaleSpaceHom (chartIso Y).symm)
    have hφ_eq : (chartIso X).hom ≫ AlgSpace.ofScheme.map (chartSchemeMap f) ≫
        (chartIso Y).inv = EtaleSiteHom.φ ((affineChartInclusion Z).map f) := by
      rw [hg]
      simp [Category.assoc, (chartIso Y).hom_inv_id]
    rwa [hφ_eq] at h2

lemma chartSchemeMap_yoneda_eq {Z : StackInGroupoids.{u}} {A B : AffineSchemeChart Z}
    (a : A ⟶ B) :
    yoneda.map (chartSchemeMap a) =
      (affineChartPresheafIso A).inv ≫
        (EtaleSiteHom.φ ((affineChartInclusion Z).map a)).hom ≫
          (affineChartPresheafIso B).hom := by
  have h := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme A) ⟶
      AlgSpace.ofScheme.obj (affineChartScheme B) => k.hom)
    (ofScheme_map_chartSchemeMap (Z := Z) a)
  simpa [affineChartPresheafIso_inv, affineChartPresheafIso_hom,
    AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_obj_obj] using h

lemma isAffine_chartScheme_pullback {Z : StackInGroupoids.{u}} {X Y S : AffineSchemeChart Z}
    (f : X ⟶ S) (g : Y ⟶ S) :
    IsAffine (pullback (chartSchemeMap f) (chartSchemeMap g)) := by
  haveI : IsAffine ((𝟭 Scheme.{u}).obj (affineChartScheme X)) := by
    change IsAffine (affineChartScheme X); exact chartScheme_isAffine X
  haveI : IsAffine ((𝟭 Scheme.{u}).obj (affineChartScheme Y)) := by
    change IsAffine (affineChartScheme Y); exact chartScheme_isAffine Y
  haveI : IsAffine ((𝟭 Scheme.{u}).obj (affineChartScheme S)) := by
    change IsAffine (affineChartScheme S); exact chartScheme_isAffine S
  exact Stacks.AlgebraicGeometry.isAffine_obj_pullback (T := 𝟭 Scheme.{u})
    (chartSchemeMap f) (chartSchemeMap g)

lemma isAffineSchemeChart_of_lisse_pullback (Z : StackInGroupoids.{u})
    {X Y S : AffineSchemeChart Z}
    (f : X ⟶ S) (g : Y ⟶ S)
    (P0 : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth)
    (p0 : P0 ⟶ (affineChartInclusion Z).obj X)
    (q0 : P0 ⟶ (affineChartInclusion Z).obj Y)
    (hpb : IsPullback (EtaleSiteHom.φ p0).hom (EtaleSiteHom.φ q0).hom
      (EtaleSiteHom.φ ((affineChartInclusion Z).map f)).hom
      (EtaleSiteHom.φ ((affineChartInclusion Z).map g)).hom) :
    IsAffineSchemeChart P0 := by
  let eX := affineChartPresheafIso X
  let eY := affineChartPresheafIso Y
  let eS := affineChartPresheafIso S
  let f0 := chartSchemeMap f
  let g0 := chartSchemeMap g
  let T := pullback f0 g0
  have hT : IsAffine T := isAffine_chartScheme_pullback f g
  have hschemePb : IsPullback (yoneda.map (pullback.fst f0 g0)) (yoneda.map (pullback.snd f0 g0))
      (yoneda.map f0) (yoneda.map g0) := by
    exact Functor.map_isPullback yoneda (IsPullback.of_hasPullback f0 g0)
  have hf_eq : yoneda.map f0 =
      eX.inv ≫ (EtaleSiteHom.φ ((affineChartInclusion Z).map f)).hom ≫ eS.hom := by
    have h := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme X) ⟶
        AlgSpace.ofScheme.obj (affineChartScheme S) => k.hom)
      (ofScheme_map_chartSchemeMap (Z := Z) f)
    simpa [f0, eX, eS, affineChartPresheafIso_inv, affineChartPresheafIso_hom,
      AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_obj_obj] using h
  have hg_eq : yoneda.map g0 =
      eY.inv ≫ (EtaleSiteHom.φ ((affineChartInclusion Z).map g)).hom ≫ eS.hom := by
    have h := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme Y) ⟶
        AlgSpace.ofScheme.obj (affineChartScheme S) => k.hom)
      (ofScheme_map_chartSchemeMap (Z := Z) g)
    simpa [g0, eY, eS, affineChartPresheafIso_inv, affineChartPresheafIso_hom,
      AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_obj_obj] using h
  have hpbT : IsPullback (yoneda.map (pullback.fst f0 g0) ≫ eX.inv)
      (yoneda.map (pullback.snd f0 g0) ≫ eY.inv)
      (EtaleSiteHom.φ ((affineChartInclusion Z).map f)).hom
      (EtaleSiteHom.φ ((affineChartInclusion Z).map g)).hom := by
    refine IsPullback.of_iso hschemePb (Iso.refl _) eX.symm eY.symm eS.symm ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
      rw [hf_eq]
      simp [Category.assoc, eS.hom_inv_id]
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
      rw [hg_eq]
      simp [Category.assoc, eS.hom_inv_id]
  have ePV : P0.V.obj ≅ yoneda.obj T :=
    hpb.isoIsPullback (X.1.V.obj) (Y.1.V.obj) hpbT
  let ePAlg : P0.V ≅ AlgSpace.ofScheme.obj T :=
    (ObjectProperty.fullyFaithfulι (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u})).preimageIso
      (ePV ≪≫ eqToIso (AlgSpace.ofScheme_obj_obj T).symm)
  exact isAffineSchemeChart_of_iso hT ePAlg

lemma affineChart_pullback (Z : StackInGroupoids.{u}) {X Y S : AffineSchemeChart Z}
    (f : X ⟶ S) (g : Y ⟶ S) (hf : affineChartEtale Z f) :
    ∃ (P : AffineSchemeChart Z) (p : P ⟶ X) (q : P ⟶ Y),
      p ≫ f = q ≫ g ∧ IsPullback p q f g ∧ affineChartEtale Z q ∧
      IsPullback ((affineChartSchemeFunctor Z).map p) ((affineChartSchemeFunctor Z).map q)
        ((affineChartSchemeFunctor Z).map f) ((affineChartSchemeFunctor Z).map g) := by
  let ι := affineChartInclusion Z
  have hpre : ∀ {V' V : AlgSpace.{u}} (φ : V' ⟶ V)
      (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor),
      IsEtaleSpaceHom φ → IsRepresentableWith (HoldsViaSome @Smooth) v →
      IsRepresentableWith (HoldsViaSome @Smooth)
        (Pseudofunctor.StrongTrans.vcomp
          (CategoryTheory.Pseudofunctor.ofPresheafMap (InducedCategory.Hom.hom φ)) v) :=
    fun φ v hφ hv => smoothChart_precomp_etale φ v hφ hv
  obtain ⟨P0, p0, q0, w0, hpbAlg⟩ :=
    exists_chart_isPullback_space (X := Z.toSchPseudofunctor) (P := @Smooth) hpre
      (ι.map f) (ι.map g) hf
  have hP0aff : IsAffineSchemeChart P0 :=
    isAffineSchemeChart_of_lisse_pullback Z f g P0 p0 q0 hpbAlg
  let P : AffineSchemeChart Z := ⟨P0, hP0aff⟩
  let p : P ⟶ X := Functor.preimage ι (X := P) (Y := X) p0
  let q : P ⟶ Y := Functor.preimage ι (X := P) (Y := Y) q0
  have hp_id : ι.map p = p0 := by
    change ι.map (Functor.preimage ι (X := P) (Y := X) p0) = p0
    exact Functor.map_preimage ι (X := P) (Y := X) p0
  have hq_id : ι.map q = q0 := by
    change ι.map (Functor.preimage ι (X := P) (Y := Y) q0) = q0
    exact Functor.map_preimage ι (X := P) (Y := Y) q0
  have w : p ≫ f = q ≫ g := by
    apply Functor.map_injective ι
    rw [Functor.map_comp, Functor.map_comp, hp_id, hq_id]
    exact w0
  have hpbD : IsPullback p0 q0 (ι.map f) (ι.map g) :=
    chart_isPullback_of_space w0 hpbAlg
  have hcond_of : ∀ s : PullbackCone f g,
      ι.map s.fst ≫ ι.map f = ι.map s.snd ≫ ι.map g := by
    intro s
    rw [← Functor.map_comp, ← Functor.map_comp, s.condition]
  let liftC : ∀ s : PullbackCone f g, s.pt ⟶ P := fun s =>
    Functor.preimage ι (X := s.pt) (Y := P)
      (hpbD.lift (ι.map s.fst) (ι.map s.snd) (hcond_of s))
  have liftC_id : ∀ s : PullbackCone f g,
      ι.map (liftC s) = hpbD.lift (ι.map s.fst) (ι.map s.snd) (hcond_of s) := by
    intro s
    exact Functor.map_preimage ι (X := s.pt) (Y := P) _
  have hpbC : IsPullback p q f g := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w liftC (fun s => ?_) (fun s => ?_)
      (fun s m hm₁ hm₂ => ?_)⟩⟩
    · apply Functor.map_injective ι
      rw [Functor.map_comp, liftC_id, hp_id]
      exact hpbD.lift_fst (ι.map s.fst) (ι.map s.snd) (hcond_of s)
    · apply Functor.map_injective ι
      rw [Functor.map_comp, liftC_id, hq_id]
      exact hpbD.lift_snd (ι.map s.fst) (ι.map s.snd) (hcond_of s)
    · apply Functor.map_injective ι
      have hmD₁ : ι.map m ≫ p0 = ι.map s.fst := by
        rw [← hp_id, ← Functor.map_comp, hm₁]
      have hmD₂ : ι.map m ≫ q0 = ι.map s.snd := by
        rw [← hq_id, ← Functor.map_comp, hm₂]
      have hmD : ι.map m = hpbD.lift (ι.map s.fst) (ι.map s.snd) (hcond_of s) := by
        refine hpbD.hom_ext ?_ ?_
        · rw [hmD₁, hpbD.lift_fst]
        · rw [hmD₂, hpbD.lift_snd]
      exact hmD.trans (liftC_id s).symm
  have hq_et : affineChartEtale Z q := by
    show IsEtaleSpaceHom (EtaleSiteHom.φ (ι.map q))
    rw [hq_id]
    exact isEtaleSpaceHom_of_isPullback_fst (EtaleSiteHom.φ q0) (EtaleSiteHom.φ p0)
      (EtaleSiteHom.φ (ι.map g)) (EtaleSiteHom.φ (ι.map f)) hpbAlg.flip hf
  have hpbL : IsPullback ((affineChartSchemeFunctor Z).map p)
      ((affineChartSchemeFunctor Z).map q)
      ((affineChartSchemeFunctor Z).map f)
      ((affineChartSchemeFunctor Z).map g) := by
    let eP := affineChartPresheafIso P
    let eX := affineChartPresheafIso X
    let eY := affineChartPresheafIso Y
    let eS := affineChartPresheafIso S
    have hpbPres : IsPullback
        (yoneda.map ((affineChartSchemeFunctor Z).map p))
        (yoneda.map ((affineChartSchemeFunctor Z).map q))
        (yoneda.map ((affineChartSchemeFunctor Z).map f))
        (yoneda.map ((affineChartSchemeFunctor Z).map g)) := by
      refine IsPullback.of_iso hpbAlg eP eX eY eS ?_ ?_ ?_ ?_
      · rw [chartSchemeMap_yoneda_eq p, show (affineChartInclusion Z).map p = p0 from hp_id]
        simp [Category.assoc, eP, eX, affineChartPresheafIso_hom, affineChartPresheafIso_inv]
      · rw [chartSchemeMap_yoneda_eq q, show (affineChartInclusion Z).map q = q0 from hq_id]
        simp [Category.assoc, eP, eY, affineChartPresheafIso_hom, affineChartPresheafIso_inv]
      · rw [chartSchemeMap_yoneda_eq f]
        simp [Category.assoc, eX, eS, affineChartPresheafIso_hom, affineChartPresheafIso_inv]
        rfl
      · rw [chartSchemeMap_yoneda_eq g]
        simp [Category.assoc, eY, eS, affineChartPresheafIso_hom, affineChartPresheafIso_inv]
        rfl
    let T' := pullback ((affineChartSchemeFunctor Z).map f)
      ((affineChartSchemeFunctor Z).map g)
    have hbasePb : IsPullback (pullback.fst ((affineChartSchemeFunctor Z).map f)
        ((affineChartSchemeFunctor Z).map g))
        (pullback.snd ((affineChartSchemeFunctor Z).map f)
          ((affineChartSchemeFunctor Z).map g))
        ((affineChartSchemeFunctor Z).map f)
        ((affineChartSchemeFunctor Z).map g) :=
      IsPullback.of_hasPullback _ _
    have hbaseY : IsPullback (yoneda.map (pullback.fst ((affineChartSchemeFunctor Z).map f)
        ((affineChartSchemeFunctor Z).map g)))
        (yoneda.map (pullback.snd ((affineChartSchemeFunctor Z).map f)
          ((affineChartSchemeFunctor Z).map g)))
        (yoneda.map ((affineChartSchemeFunctor Z).map f))
        (yoneda.map ((affineChartSchemeFunctor Z).map g)) :=
      Functor.map_isPullback yoneda hbasePb
    let eYon : yoneda.obj T' ≅ yoneda.obj (affineChartScheme P) :=
      hbaseY.isoIsPullback (yoneda.obj (affineChartScheme X))
        (yoneda.obj (affineChartScheme Y)) hpbPres
    let eScheme : T' ≅ affineChartScheme P :=
      Yoneda.fullyFaithful.preimageIso eYon
    have heScheme_map : yoneda.map eScheme.hom = eYon.hom := by
      change yoneda.map (Yoneda.fullyFaithful.preimage eYon.hom) = eYon.hom
      exact Yoneda.fullyFaithful.map_preimage eYon.hom
    have heFst : eScheme.hom ≫ ((affineChartSchemeFunctor Z).map p) =
        pullback.fst ((affineChartSchemeFunctor Z).map f)
          ((affineChartSchemeFunctor Z).map g) := by
      apply Yoneda.fullyFaithful.map_injective
      rw [Functor.map_comp, heScheme_map]
      simpa [eYon] using hbaseY.isoIsPullback_hom_fst
        (yoneda.obj (affineChartScheme X)) (yoneda.obj (affineChartScheme Y)) hpbPres
    have heSnd : eScheme.hom ≫ ((affineChartSchemeFunctor Z).map q) =
        pullback.snd ((affineChartSchemeFunctor Z).map f)
          ((affineChartSchemeFunctor Z).map g) := by
      apply Yoneda.fullyFaithful.map_injective
      rw [Functor.map_comp, heScheme_map]
      simpa [eYon] using hbaseY.isoIsPullback_hom_snd
        (yoneda.obj (affineChartScheme X)) (yoneda.obj (affineChartScheme Y)) hpbPres
    refine IsPullback.of_iso hbasePb eScheme (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Category.comp_id, Iso.refl_hom]
      exact heFst.symm
    · simp only [Category.comp_id, Iso.refl_hom]
      exact heSnd.symm
    · simp
    · simp
  exact ⟨P, p, q, w, hpbC, hq_et, hpbL⟩


lemma affineChartEtale_flat (Z : StackInGroupoids.{u}) {X Y : AffineSchemeChart Z}
    (f : X ⟶ Y) (hf : affineChartEtale Z f) :
    Flat ((affineChartSchemeFunctor Z).map f) := by
  have hE : Etale (chartSchemeMap f) := (affineChartEtale_iff f).1 hf
  exact inferInstance

instance affineChartEtale_hasPullbacks (Z : StackInGroupoids.{u}) :
    (affineChartEtale Z).HasPullbacks where
  hasPullback {X Y S} {f : X ⟶ S} (g : Y ⟶ S) (hf : affineChartEtale Z f) := by
    obtain ⟨P, p, q, w, hpb, -, -⟩ := affineChart_pullback Z f g hf
    exact hpb.hasPullback


lemma affineChartEtale_isStableUnderBaseChange (Z : StackInGroupoids.{u}) :
    (affineChartEtale Z).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
      hpb hg := by
    obtain ⟨P, p, q, w, hpbC, hq, -⟩ := affineChart_pullback Z g f hg
    let e : P ≅ Y' := hpbC.isoIsPullback Y X hpb
    have hfst : e.hom ≫ f' = p := hpbC.isoIsPullback_hom_fst Y X hpb
    have hsnd : e.hom ≫ g' = q := hpbC.isoIsPullback_hom_snd Y X hpb
    have hg'eq : g' = e.inv ≫ q := by
      calc g' = (e.inv ≫ e.hom) ≫ g' := by rw [e.inv_hom_id, Category.id_comp]
        _ = e.inv ≫ (e.hom ≫ g') := by rw [Category.assoc]
        _ = e.inv ≫ q := by rw [hsnd]
    rw [affineChartEtale_iff]
    have hqE : Etale (chartSchemeMap q) := (affineChartEtale_iff q).1 hq
    have hmap : chartSchemeMap g' =
        ((affineChartSchemeFunctor Z).mapIso e).inv ≫ chartSchemeMap q := by
      change (affineChartSchemeFunctor Z).map g' =
        (affineChartSchemeFunctor Z).map e.inv ≫ (affineChartSchemeFunctor Z).map q
      rw [hg'eq, Functor.map_comp]
    rw [hmap]
    exact inferInstance

instance affineChartEtale_isStableUnderCompositionInst (Z : StackInGroupoids.{u}) :
    (affineChartEtale Z).IsStableUnderComposition where
  comp_mem {X Y W} f g hf hg := by
    change IsEtaleSpaceHom (EtaleSiteHom.φ ((affineChartInclusion Z).map (f ≫ g)))
    rw [Functor.map_comp, EtaleSiteHom.comp_φ]
    exact isEtaleSpaceHom_comp _ _ hf hg

lemma affineChartEtale_preservesPullbacks (Z : StackInGroupoids.{u}) :
    Stacks.FlatAffineSite.PreservesPullbacksAlong (affineChartSchemeFunctor Z)
      (affineChartEtale Z) := by
  intro X Y Z0 P0 fst snd f g hpb hf
  obtain ⟨P', p, q, w, hpbC, hq, hpbL⟩ := affineChart_pullback Z f g hf
  let e : P' ≅ P0 := hpbC.isoIsPullback X Y hpb
  have hfst : e.hom ≫ fst = p := hpbC.isoIsPullback_hom_fst X Y hpb
  have hsnd : e.hom ≫ snd = q := hpbC.isoIsPullback_hom_snd X Y hpb
  let L := affineChartSchemeFunctor Z
  refine IsPullback.of_iso hpbL (L.mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Category.comp_id]
    change L.map p = L.map e.hom ≫ L.map fst
    rw [← hfst, Functor.map_comp]
  · simp only [Category.comp_id]
    change L.map q = L.map e.hom ≫ L.map snd
    rw [← hsnd, Functor.map_comp]
  · simp
  · simp


lemma exists_affineChart_cover (Z : StackInGroupoids.{u})
    (Y : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth) :
    ∃ (I : Type u) (W : I → AffineSchemeChart Z)
      (g : ∀ i, (affineChartInclusion Z).obj (W i) ⟶ Y),
      (∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (g i))) ∧
      (∀ y : Points Y.V.obj, ∃ i, ∃ z : Points (W i).1.V.obj,
        Points.map (EtaleSiteHom.φ (g i)).hom z = y) := by
  classical
  obtain ⟨W0, a, ha⟩ := Y.V.property.exists_etaleAtlas
  let φa : AlgSpace.ofScheme.obj W0 ⟶ Y.V := ObjectProperty.homMk a
  have hφa : IsEtaleSpaceHom φa := isEtaleSpaceHom_of_etaleAtlas φa ha
  let I := W0.affineOpens
  let φ (i : I) : AlgSpace.ofScheme.obj i.1.toScheme ⟶ Y.V :=
    AlgSpace.ofScheme.map i.1.ι ≫ φa
  have hφ (i : I) : IsEtaleSpaceHom (φ i) :=
    isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_ofSchemeMap i.1.ι) hφa
  let v (i : I) :
      (ofAlgSpace (AlgSpace.ofScheme.obj i.1.toScheme)).toSchPseudofunctor.StrongTrans
        Z.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ i).hom) Y.v
  have hv (i : I) : IsRepresentableWith (HoldsViaSome @Smooth) (v i) :=
    smoothChart_precomp_etale (φ i) Y.v (hφ i) Y.isEtale
  let W (i : I) : AffineSchemeChart Z :=
    ⟨⟨AlgSpace.ofScheme.obj i.1.toScheme, v i, hv i⟩,
      isAffineSchemeChart_of_iso i.2 (Iso.refl _)⟩
  let g (i : I) : (affineChartInclusion Z).obj (W i) ⟶ Y :=
    ⟨φ i, Iso.refl (v i)⟩
  refine ⟨I, W, g, ?_, ?_⟩
  · intro i
    exact hφ i
  · intro y
    obtain ⟨w, hw⟩ := etaleAtlas_points_surjective a ha y
    have hmem : w ∈ ⨆ i : I, (i : W0.Opens) := by
      have := congrArg (fun O : W0.Opens => w ∈ O)
        (AlgebraicGeometry.iSup_affineOpens_eq_top W0)
      simpa using this
    rw [TopologicalSpace.Opens.mem_iSup] at hmem
    obtain ⟨i, hwi⟩ := hmem
    let yo : i.1.toScheme := ⟨w, hwi⟩
    refine ⟨i, schemePoint i.1.toScheme yo, ?_⟩
    have hscheme : Points.map (yoneda.map i.1.ι)
        (schemePoint i.1.toScheme yo) = schemePoint W0 w := by
      rw [schemePoint_map]
      rfl
    have hcomp : (φ i).hom = (yoneda.map i.1.ι) ≫ a := by
      change (AlgSpace.ofScheme.map i.1.ι ≫ φa).hom = _
      rfl
    calc Points.map (EtaleSiteHom.φ (g i)).hom (schemePoint i.1.toScheme yo)
        = Points.map (φ i).hom (schemePoint i.1.toScheme yo) := rfl
      _ = Points.map ((yoneda.map i.1.ι) ≫ a) (schemePoint i.1.toScheme yo) := by rw [hcomp]
      _ = Points.map a (Points.map (yoneda.map i.1.ι)
            (schemePoint i.1.toScheme yo)) :=
            HodgeAtoms.Stack.pointsMap_comp _ _ _
      _ = Points.map a (schemePoint W0 w) := by rw [hscheme]
      _ = y := hw


/-- A cover of a smooth chart by affine scheme charts with étale maps, covering all points. -/
structure AffineChartCoverData (Z : StackInGroupoids.{u})
    (Y : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth) where
  I : Type u
  W : I → AffineSchemeChart Z
  g : ∀ i, (affineChartInclusion Z).obj (W i) ⟶ Y
  het : ∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (g i))
  hcov : ∀ y : Points Y.V.obj, ∃ i, ∃ z : Points (W i).1.V.obj,
    Points.map (EtaleSiteHom.φ (g i)).hom z = y

noncomputable def affineChartCoverDataOf (Z : StackInGroupoids.{u})
    (Y : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth) :
    AffineChartCoverData Z Y := by
  classical
  choose I W g het hcov using exists_affineChart_cover Z Y
  exact ⟨I, W, g, het, hcov⟩

instance lisseChartEtalePrecoverage_hasPullbacks_smooth (X : SchPseudofunctor.{u}) :
    (chartEtalePrecoverage X @Smooth).HasPullbacks :=
  chartEtalePrecoverage_hasPullbacks (X := X) (P := @Smooth)
    (smoothChart_precomp_etale (X := X))

instance lisseChartEtalePrecoverage_isStableUnderBaseChange_smooth (X : SchPseudofunctor.{u}) :
    (chartEtalePrecoverage X @Smooth).IsStableUnderBaseChange :=
  chartEtalePrecoverage_isStableUnderBaseChange (X := X) (P := @Smooth)
    (smoothChart_precomp_etale (X := X))

noncomputable def lisseChartIsoAlgIso (X : SchPseudofunctor.{u})
    {A B : AlgebraicSpaceEtaleObject X @Smooth} (f : A ≅ B) : A.V ≅ B.V :=
  { hom := EtaleSiteHom.φ f.hom
    inv := EtaleSiteHom.φ f.inv
    hom_inv_id := by
      have h := congrArg EtaleSiteHom.φ f.hom_inv_id
      rw [EtaleSiteHom.comp_φ] at h
      have hid : EtaleSiteHom.φ (𝟙 A) = 𝟙 A.V := rfl
      rwa [hid] at h
    inv_hom_id := by
      have h := congrArg EtaleSiteHom.φ f.inv_hom_id
      rw [EtaleSiteHom.comp_φ] at h
      have hid : EtaleSiteHom.φ (𝟙 B) = 𝟙 B.V := rfl
      rwa [hid] at h }

lemma lisseIso_chart_φ_isEtaleSpaceHom (X : SchPseudofunctor.{u})
    {A B : AlgebraicSpaceEtaleObject X @Smooth} (f : A ≅ B) :
    IsEtaleSpaceHom (EtaleSiteHom.φ f.hom) :=
  iso_isEtaleSpaceHom (lisseChartIsoAlgIso X f)

instance lisseChartEtalePrecoverage_hasIsos_smooth (X : SchPseudofunctor.{u}) :
    (chartEtalePrecoverage X @Smooth).HasIsos where
  mem_coverings_of_isIso f := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ hg
      cases hg
      exact lisseIso_chart_φ_isEtaleSpaceHom X (asIso f)
    · let e := lisseChartIsoAlgIso X (asIso f)
      refine ⟨_, f, Presieve.singleton_self f, Points.map e.inv.hom x, ?_⟩
      change Points.map e.hom.hom (Points.map e.inv.hom x) = x
      rw [← pointsMap_comp]
      have h : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom e.inv_hom_id
      rw [h, pointsMap_id]

instance lisseChartEtalePrecoverage_isStableUnderComposition_smooth (X : SchPseudofunctor.{u}) :
    (chartEtalePrecoverage X @Smooth).IsStableUnderComposition := by
  refine ⟨?_⟩
  intro ι S Xs f hf σ Y g hg
  refine ⟨?_, fun x => ?_⟩
  · rintro _ _ ⟨p⟩
    exact isEtaleSpaceHom_comp (EtaleSiteHom.φ (g p.1 p.2)) (EtaleSiteHom.φ (f p.1))
      ((hg p.1).1 (g p.1 p.2) (Presieve.ofArrows.mk p.2))
      (hf.1 (f p.1) (Presieve.ofArrows.mk p.1))
  · obtain ⟨W0, h0, hh0, y, hy⟩ := hf.2 x
    cases hh0 with
    | mk i =>
      obtain ⟨Z1, h1, hh1, z1, hz1⟩ := (hg i).2 y
      obtain ⟨j, hY, h1eq⟩ := Presieve.ofArrows_surj (g i) h1 hh1
      cases hY
      have h1g : h1 = g i j := by simpa using h1eq
      refine ⟨Y i j, g i j ≫ f i,
        Presieve.ofArrows.mk (Y := fun p : Sigma σ => Y p.1 p.2)
          (f := fun p : Sigma σ => g p.1 p.2 ≫ f p.1) (Sigma.mk i j), z1, ?_⟩
      rw [← h1g]
      change Points.map (((EtaleSiteHom.φ h1).hom) ≫ ((EtaleSiteHom.φ (f i)).hom)) z1 = x
      rw [pointsMap_comp, hz1, hy]

lemma lisseChartEtalePrecoverage_refinement (X : SchPseudofunctor.{u})
    (W : AlgebraicSpaceEtaleObject X @Smooth) (S : Sieve W)
    (hS : S ∈ chartEtaleTopology X @Smooth W) :
    ∃ (R : Presieve W), R ∈ chartEtalePrecoverage X @Smooth W ∧ R ≤ S := by
  haveI := lisseChartEtalePrecoverage_hasPullbacks_smooth X
  haveI := lisseChartEtalePrecoverage_isStableUnderBaseChange_smooth X
  haveI := lisseChartEtalePrecoverage_hasIsos_smooth X
  haveI := lisseChartEtalePrecoverage_isStableUnderComposition_smooth X
  exact (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).1 hS

lemma affineChartEtale_coversAreCovering (Z : StackInGroupoids.{u}) :
    Stacks.FlatAffineSite.CoversAreCovering.{u + 1} (affineChartSchemeFunctor Z)
      (affineChartEtale Z) (chartTopology Z) := by
  intro X I W g hcover
  let ι := affineChartInclusion Z
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let S0 : Sieve X := Sieve.ofArrows W g
  have hpush : S0.functorPushforward ι ∈ K (ι.obj X) := by
    let R : Presieve (ι.obj X) :=
      Presieve.ofArrows (fun i => ι.obj (W i)) (fun i => ι.map (g i))
    have hR : R ∈ chartEtalePrecoverage Z.toSchPseudofunctor @Smooth (ι.obj X) := by
      have hmem_et : ∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (ι.map (g i))) := by
        intro i
        exact hcover.mem i
      constructor
      · intro Y' f hf
        change Presieve.ofArrows (fun i => ι.obj (W i))
          (fun i => ι.map (g i)) f at hf
        obtain ⟨i, h, hf_eq⟩ := Presieve.ofArrows_surj
          (fun i => ι.map (g i)) f hf
        have h1 : IsEtaleSpaceHom (EtaleSiteHom.φ (eqToHom h.symm ≫ ι.map (g i))) := by
          cases h
          simpa using hmem_et i
        rwa [← hf_eq] at h1
      · intro x
        obtain ⟨s, hs⟩ := exists_schemePoint_eq (affineChartScheme X)
          (Points.map (affineChartPresheafIso X).hom x)
        obtain ⟨i, y, hy⟩ := hcover.surj s
        let Wi : AffineSchemeChart Z := W i
        let eW := affineChartPresheafIso Wi
        let z : Points (Wi.1.V.obj) :=
          Points.map eW.inv (schemePoint (affineChartScheme Wi) y)
        refine ⟨Wi.1, ι.map (g i), Presieve.ofArrows.mk i, z, ?_⟩
        have hy' : chartSchemeMap (g i) y = s := by
          simpa [affineChartSchemeFunctor] using hy
        have hscheme : Points.map (yoneda.map (chartSchemeMap (g i)))
            (schemePoint (affineChartScheme Wi) y) = schemePoint (affineChartScheme X) s := by
          rw [schemePoint_map]
          exact congrArg (schemePoint (affineChartScheme X)) hy'
        have hnat := chartSchemeMap_yoneda_eq (Z := Z) (g i)
        have heq : Points.map (yoneda.map (chartSchemeMap (g i)))
            (schemePoint (affineChartScheme Wi) y) =
            Points.map (affineChartPresheafIso X).hom
              (Points.map (EtaleSiteHom.φ (ι.map (g i))).hom z) := by
          rw [hnat, pointsMap_comp, pointsMap_comp]
        have hsl : Points.map (affineChartPresheafIso X).hom
            (Points.map (EtaleSiteHom.φ (ι.map (g i))).hom z) =
            Points.map (affineChartPresheafIso X).hom x :=
          heq.symm.trans (hscheme.trans hs)
        have hcancel : ∀ x, Points.map (affineChartPresheafIso X).inv
            (Points.map (affineChartPresheafIso X).hom x) = x := by
          intro x
          have hcomp := pointsMap_comp (affineChartPresheafIso X).hom
            (affineChartPresheafIso X).inv x
          rw [(affineChartPresheafIso X).hom_inv_id] at hcomp
          rw [pointsMap_id] at hcomp
          exact hcomp.symm
        have hres := congrArg (Points.map (affineChartPresheafIso X).inv) hsl
        rw [hcancel, hcancel] at hres
        exact hres
    have hmem : ∀ i, Presieve.functorPushforward ι S0.arrows (ι.map (g i)) := by
      intro i
      exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful ι S0 (g i)).mpr
        (Sieve.ofArrows_mk W g i)
    have hle : Sieve.generate R ≤ S0.functorPushforward ι := by
      rw [Sieve.generate_le_iff]
      intro Y' f hf
      change Presieve.ofArrows (fun i => ι.obj (W i))
        (fun i => ι.map (g i)) f at hf
      obtain ⟨i, h, hf_eq⟩ := Presieve.ofArrows_surj
        (fun i => ι.map (g i)) f hf
      have hm := (S0.functorPushforward ι).downward_closed (hmem i) (eqToHom h.symm)
      rwa [← hf_eq] at hm
    have hgen : Sieve.generate R ∈ K (ι.obj X) :=
      Precoverage.generate_mem_toGrothendieck hR
    exact K.superset_covering hle hgen
  exact (Functor.IsDenseSubsite.functorPushforward_mem_iff
    (J := chartTopology Z) (K := K) (G := affineChartInclusion Z)).mp hpush


lemma affineChartEtale_hasCoverRefinements (Z : StackInGroupoids.{u}) :
    Stacks.FlatAffineSite.HasCoverRefinements.{u + 1} (affineChartSchemeFunctor Z)
      (affineChartEtale Z) (chartTopology Z) := by
  classical
  intro X S hS
  let ι := affineChartInclusion Z
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let L := affineChartSchemeFunctor Z
  haveI : (affineChartInclusion Z).IsDenseSubsite (chartTopology Z) K :=
    chartInclusion_isDenseSubsite Z
  have hT : S.functorPushforward ι ∈ K (ι.obj X) :=
    (Functor.IsDenseSubsite.functorPushforward_mem_iff
      (J := chartTopology Z) (K := K) (G := ι)).mpr hS
  obtain ⟨R, hRmem, hRleT⟩ :=
    lisseChartEtalePrecoverage_refinement Z.toSchPseudofunctor (ι.obj X)
      (S.functorPushforward ι) hT
  let Idx := Σ (Y : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth),
    {r : Y ⟶ ι.obj X // R r}
  have hfact : ∀ idx : Idx,
      ∃ (Zc : AffineSchemeChart Z) (sr : Zc ⟶ X) (h : idx.1 ⟶ ι.obj Zc),
        S.arrows sr ∧ idx.2.1 = h ≫ ι.map sr := by
    intro idx
    have hmemT : (S.functorPushforward ι).arrows idx.2.1 :=
      hRleT idx.1 idx.2.1 idx.2.2
    exact hmemT
  choose Zc sr hfac hSr hr_eq using hfact
  let cov : ∀ idx : Idx, AffineChartCoverData Z idx.1 :=
    fun idx => affineChartCoverDataOf Z idx.1
  let Pair := Σ idx : Idx, (cov idx).I
  let preU (j : Pair) : (cov j.1).W j.2 ⟶ Zc j.1 :=
    Functor.preimage ι (X := (cov j.1).W j.2) (Y := Zc j.1)
      ((cov j.1).g j.2 ≫ hfac j.1)
  let finalArrow (j : Pair) : (cov j.1).W j.2 ⟶ X := preU j ≫ sr j.1
  have hfinal_map : ∀ j : Pair,
      ι.map (finalArrow j) = (cov j.1).g j.2 ≫ j.1.2.1 := by
    intro j
    change ι.map (Functor.preimage ι (X := (cov j.1).W j.2) (Y := Zc j.1)
      ((cov j.1).g j.2 ≫ hfac j.1) ≫ sr j.1) = _
    rw [Functor.map_comp, Functor.map_preimage, Category.assoc, ← hr_eq j.1]
  have hS_final : ∀ j : Pair, S.arrows (finalArrow j) := by
    intro j
    exact S.downward_closed (hSr j.1) (preU j)
  have hQ_final : ∀ j : Pair, affineChartEtale Z (finalArrow j) := by
    intro j
    change IsEtaleSpaceHom (EtaleSiteHom.φ (ι.map (finalArrow j)))
    rw [hfinal_map j, EtaleSiteHom.comp_φ]
    exact isEtaleSpaceHom_comp _ _ ((cov j.1).het j.2) (hRmem.1 j.1.2.1 j.1.2.2)
  have hsurj_all : ∀ x : L.obj X,
      ∃ j : Pair, ∃ y : L.obj ((cov j.1).W j.2),
        L.map (finalArrow j) y = x := by
    intro x
    let eX := affineChartPresheafIso X
    let xpts : Points X.1.V.obj :=
      Points.map eX.inv (schemePoint (affineChartScheme X) x)
    obtain ⟨Ypts, rpts, hrR, ypts, hyr⟩ := hRmem.2 xpts
    let idx : Idx := ⟨Ypts, ⟨rpts, hrR⟩⟩
    obtain ⟨i, z, hgiz⟩ := (cov idx).hcov ypts
    let j : Pair := ⟨idx, i⟩
    let Wi := (cov idx).W i
    let eW := affineChartPresheafIso Wi
    obtain ⟨ys, hys⟩ := exists_schemePoint_eq (affineChartScheme Wi)
      (Points.map eW.hom z)
    refine ⟨j, ys, ?_⟩
    apply schemePoint_injective (affineChartScheme X)
    have hscheme_map : Points.map (yoneda.map (L.map (finalArrow j)))
        (schemePoint (affineChartScheme Wi) ys) =
        schemePoint (affineChartScheme X) (L.map (finalArrow j) ys) := by
      rw [schemePoint_map]
    have hnat := chartSchemeMap_yoneda_eq (Z := Z) (finalArrow j)
    have hz : Points.map eW.inv (schemePoint (affineChartScheme Wi) ys) = z := by
      rw [hys]
      have hcomp := pointsMap_comp eW.hom eW.inv z
      rw [eW.hom_inv_id, pointsMap_id] at hcomp
      exact hcomp.symm
    have heq : Points.map (yoneda.map (L.map (finalArrow j)))
        (schemePoint (affineChartScheme Wi) ys) =
        Points.map eX.hom xpts := by
      rw [hnat]
      change Points.map (eW.inv ≫ (EtaleSiteHom.φ (ι.map (finalArrow j))).hom ≫ eX.hom)
        (schemePoint (affineChartScheme Wi) ys) = _
      rw [pointsMap_comp, pointsMap_comp, hz]
      congr 1
      rw [hfinal_map j, EtaleSiteHom.comp_φ]
      change Points.map ((EtaleSiteHom.φ ((cov idx).g i)).hom ≫
        (EtaleSiteHom.φ rpts).hom) z = xpts
      rw [pointsMap_comp, hgiz, hyr]
    have hxpts : Points.map eX.hom xpts = schemePoint (affineChartScheme X) x := by
      change Points.map eX.hom (Points.map eX.inv (schemePoint (affineChartScheme X) x)) = _
      have hcomp := pointsMap_comp eX.inv eX.hom
        (schemePoint (affineChartScheme X) x)
      rw [eX.inv_hom_id, pointsMap_id] at hcomp
      exact hcomp.symm
    rw [← hscheme_map, heq, hxpts]
  have hopen : ∀ j : Pair, IsOpen (Set.range (L.map (finalArrow j))) := by
    intro j
    have hE : Etale (L.map (finalArrow j)) :=
      (affineChartEtale_iff (finalArrow j)).1 (hQ_final j)
    have hmap : IsOpenMap (L.map (finalArrow j)) := Scheme.Hom.isOpenMap _
    simpa using hmap Set.univ isOpen_univ
  have hcompact : IsCompact (Set.univ : Set (L.obj X)) := by
    haveI : IsAffine (affineChartScheme X) := chartScheme_isAffine X
    haveI : CompactSpace (affineChartScheme X) := inferInstance
    exact isCompact_univ
  have hcover_univ : (Set.univ : Set (L.obj X)) ⊆
      ⋃ j : Pair, Set.range (L.map (finalArrow j)) := by
    intro x _
    obtain ⟨j, y, hy⟩ := hsurj_all x
    exact Set.mem_iUnion.mpr ⟨j, ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun j : Pair => Set.range (L.map (finalArrow j))) hopen hcover_univ
  haveI : Finite {j : Pair // j ∈ t} := (Finset.finite_toSet t).to_subtype
  refine ⟨{j : Pair // j ∈ t}, fun k => (cov k.1.1).W k.1.2,
    fun k => finalArrow k.1, ?_, ?_⟩
  · refine ⟨inferInstance, fun k => hQ_final k.1, fun x => ?_⟩
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨j, hjt, y, hy⟩ := hx
    exact ⟨⟨j, hjt⟩, y, hy⟩
  · intro k
    exact hS_final k.1

end HodgeAtoms.Stack
