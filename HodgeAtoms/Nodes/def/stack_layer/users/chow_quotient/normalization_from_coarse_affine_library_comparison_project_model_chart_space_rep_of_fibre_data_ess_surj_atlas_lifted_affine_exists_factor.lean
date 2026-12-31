module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.Spaces.SiteObjectOfFinitePresentation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover
public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Site factorisation of the affine existence case: after a smooth surjective cover
`qq : T' ⟶ Aaff`, the pullback of the point `y` to `T'` is the pullback of a point `y0`
of the 2-fibre product over a scheme `Z0` of the big site. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists_factor"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_lifted_affine_exists_factor
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (A : SmoothAtlas S.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    {T Z : Scheme.{u}} (q : Z ⟶ T)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op T⟩)
    (s : Z ⟶ A.U)
    (hs : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p
        q.op).obj y).fst ≅
      (A.map.app (.mk (op Z))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨s⟩⟩)))
    {Aaff : Scheme.{u}} [IsAffine Aaff] (a : Aaff ⟶ Z) :
    ∃ (T' : Scheme.{u}) (qq : T' ⟶ Aaff) (Z0 : Scheme.{u}) (_ : B.Contains Z0)
      (r : T' ⟶ Z0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left p).obj ⟨op Z0⟩),
      Smooth qq ∧ Surjective qq ∧
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p r.op).obj y0 ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (qq ≫ a ≫ q).op).obj y) := by
  classical
  rcases isEmpty_or_nonempty Aaff with hEmpty | hNonempty
  · haveI := hEmpty
    refine ⟨Aaff, 𝟙 Aaff, Aaff, ?_, 𝟙 Aaff,
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y,
      inferInstance, inferInstance, ?_⟩
    · exact B.contains_of_locallyOfFinitePresentation (a ≫ s) hAU
    · refine ⟨?_⟩
      simpa using (TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u} νproj.left p
        (op Aaff)).app
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left p (a ≫ q).op).obj y)
  haveI : Nonempty Aaff := hNonempty
  let ν : S.X.toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor := νproj.left
  let t : (schemeStack A.U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor :=
    A.map.vcomp ν
  obtain ⟨R, hR⟩ := hpEt.2.2 A.U t
  obtain ⟨π, hπEt⟩ := hR
  let baseMap : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toBase)
  have hbaseEt : Etale baseMap := hπEt
  let yZ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν p).obj ⟨op Z⟩ :=
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p q.op).obj y
  obtain ⟨hsIso⟩ := hs
  let sPt : (schemeStack A.U).toSchPseudofunctor.obj ⟨op Z⟩ :=
    show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨s⟩⟩
  let isoZ : (p.app ⟨op Z⟩).toFunctor.obj yZ.snd ≅ (t.app ⟨op Z⟩).toFunctor.obj sPt :=
    yZ.iso.symm ≪≫ (ν.app ⟨op Z⟩).toFunctor.mapIso hsIso
  let cZ : CategoricalPullback (p.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor :=
    ⟨yZ.snd, sPt, isoZ⟩
  let zZ : R.space.obj (op Z) := R.pointOf cZ
  let zAaff : R.space.obj (op Aaff) := R.space.map a.op zZ
  let rAaff : yoneda.obj Aaff ⟶ R.space := yonedaEquiv.symm zAaff
  let hf := π.isEtaleAtlas.relativelyRepresentable
  let T0 := hf.pullback rAaff
  let qq0 : T0 ⟶ Aaff := hf.snd rAaff
  let τ0 : T0 ⟶ π.U := hf.fst' rAaff
  have hqq0_et : Etale qq0 := π.isEtaleAtlas.etale_snd rAaff
  have hqq0_surj : Surjective qq0 := π.isEtaleAtlas.surjective_snd rAaff
  have hpoint0 : π.a.app (op T0) τ0 = R.space.map qq0.op zAaff := by
    have hw := hf.w rAaff
    have h2 := congrArg (fun η : yoneda.obj T0 ⟶ R.space => η.app (op T0) (𝟙 T0)) hw
    simp only [NatTrans.comp_app, CategoryTheory.comp_apply] at h2
    have hτapp : (hf.fst rAaff).app (op T0) (𝟙 T0) = τ0 := by
      have hm := congrArg (fun η : yoneda.obj T0 ⟶ yoneda.obj π.U => η.app (op T0) (𝟙 T0))
        (hf.map_fst' rAaff)
      simp only [yoneda_map_app, TypeCat.ofHom_apply, CategoryTheory.Category.id_comp] at hm
      exact hm.symm
    rw [hτapp] at h2
    simpa [rAaff, qq0, zAaff] using h2
  have hτ0 : yoneda.map τ0 ≫ π.a = yoneda.map qq0 ≫ rAaff := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    simp only [yonedaEquiv_yoneda_map]
    rw [← map_yonedaEquiv (f := rAaff) (g := qq0)]
    change π.a.app (op T0) τ0 = R.space.map qq0.op (yonedaEquiv rAaff)
    rw [show yonedaEquiv rAaff = zAaff from yonedaEquiv.apply_symm_apply zAaff]
    exact hpoint0
  have hlocal : ∀ x : Aaff, ∃ (W : Scheme.{u}) (φ : W ⟶ Aaff) (V : π.U.Opens) (w : W ⟶ (V : Scheme)),
      IsAffine W ∧ Etale φ ∧ x ∈ Set.range φ ∧ IsAffine (V : Scheme) ∧
      (yoneda.map (w ≫ V.ι) ≫ π.a = yoneda.map φ ≫ rAaff) := by
    intro x
    obtain ⟨t0, ht0⟩ := hqq0_surj.surj x
    let p0 : π.U := τ0 t0
    obtain ⟨V, hVaff, hp0V, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := π.U) (x := p0) (U := ⊤) (by simp)
    have hVaff' : IsAffine (V : Scheme) := hVaff
    let Wpre : T0.Opens := τ0 ⁻¹ᵁ V
    have ht0pre : t0 ∈ Wpre := by
      simpa [Wpre] using hp0V
    obtain ⟨W, hWaff, ht0W, hWsub⟩ :=
      exists_isAffineOpen_mem_and_subset (X := T0) (x := t0) (U := Wpre) ht0pre
    have hWaff' : IsAffine (W : Scheme) := hWaff
    let φ : (W : Scheme) ⟶ Aaff := W.ι ≫ qq0
    have hφet : Etale φ := by
      dsimp [φ]
      infer_instance
    have hxmem : x ∈ Set.range φ := by
      have hmem : ∃ w0 : (W : Scheme), W.ι w0 = t0 := by
        have h : t0 ∈ Set.range W.ι := by
          rw [Scheme.Opens.range_ι]
          exact ht0W
        exact h
      obtain ⟨w0, hw0⟩ := hmem
      refine ⟨w0, ?_⟩
      simp only [φ, Scheme.Hom.comp_apply, hw0]
      exact ht0
    let wP : (W : Scheme) ⟶ π.U := W.ι ≫ τ0
    have hrange : Set.range wP ⊆ Set.range V.ι := by
      intro y hy
      obtain ⟨w, rfl⟩ := hy
      have hwW : W.ι w ∈ W := w.2
      have hwPre : W.ι w ∈ Wpre := hWsub hwW
      have hmemV : τ0 (W.ι w) ∈ (V : Set π.U) := by
        simpa [Wpre] using hwPre
      rw [Scheme.Opens.range_ι]
      exact hmemV
    let w : (W : Scheme) ⟶ (V : Scheme) :=
      IsOpenImmersion.lift V.ι wP hrange
    have hwfac : w ≫ V.ι = wP := IsOpenImmersion.lift_fac V.ι wP hrange
    refine ⟨W, φ, V, w, hWaff, hφet, hxmem, hVaff', ?_⟩
    rw [hwfac]
    calc yoneda.map (W.ι ≫ τ0) ≫ π.a
        = yoneda.map W.ι ≫ (yoneda.map τ0 ≫ π.a) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map W.ι ≫ (yoneda.map qq0 ≫ rAaff) := by rw [hτ0]
      _ = yoneda.map (W.ι ≫ qq0) ≫ rAaff := by
          simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map φ ≫ rAaff := rfl
  choose W φ V w hProps using hlocal
  let O : Aaff → Set Aaff := fun x => Set.range (φ x)
  have hOopen : ∀ x, IsOpen (O x) := by
    intro x
    haveI : Etale (φ x) := (hProps x).2.1
    exact (φ x).isOpenMap.isOpen_range
  have hxO : ∀ x, x ∈ O x := fun x => (hProps x).2.2.1
  have hcoverAaff : (Set.univ : Set Aaff) ⊆ ⋃ x : Aaff, O x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hxO x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOopen hcoverAaff
  let ι := {x : Aaff // x ∈ s}
  have hneι : Nonempty ι := by
    obtain ⟨x0⟩ := ‹Nonempty Aaff›
    have hx0 : x0 ∈ (⋃ i ∈ s, O i) := hs (Set.mem_univ x0)
    simp only [Set.mem_iUnion] at hx0
    obtain ⟨y, hy, _⟩ := hx0
    exact ⟨⟨y, hy⟩⟩
  haveI : Nonempty ι := hneι
  have hcard : Cardinal.mk ι < B.cutoff.ord.cof := by
    have hfin : Finite ι := by infer_instance
    exact (Cardinal.mk_lt_aleph0 (α := ι)).trans B.aleph0_lt_cutoff_cof
  let T' : Scheme.{u} := ∐ fun i : ι => (W i.val : Scheme)
  let qq : T' ⟶ Aaff := Limits.Sigma.desc (fun i : ι => φ i.val)
  let Zopen : π.U.Opens := ⨆ i : ι, V i.val
  let Z0 : Scheme.{u} := Zopen
  let r : T' ⟶ Z0 := Limits.Sigma.desc (fun i : ι =>
    w i.val ≫ π.U.homOfLE (le_iSup (fun j : ι => V j.val) i))
  have hqq : Smooth qq ∧ Surjective qq := by
    have hsm : ∀ i : ι, Smooth (φ i.val) := by
      intro i
      haveI : Etale (φ i.val) := (hProps i.val).2.1
      infer_instance
    have hcov : ⋃ i : ι, Set.range (φ i.val).base = Set.univ := by
      ext x
      constructor
      · intro _; trivial
      · intro _
        have hx := hs (Set.mem_univ x)
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨y, hy, hxy⟩ := hx
        exact ⟨⟨y, hy⟩, hxy⟩
    exact Stacks.AlgebraicGeometry.sigmaDesc_smooth_surjective (fun i : ι => φ i.val) hsm hcov
  have hVcontains : ∀ i : ι, B.Contains (V i.val : Scheme) := by
    intro i
    haveI : IsAffine (V i.val : Scheme) := (hProps i.val).2.2.2.1
    have hEt : Etale ((V i.val).ι ≫ baseMap) := by infer_instance
    haveI : LocallyOfFinitePresentation ((V i.val).ι ≫ baseMap) := inferInstance
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_locallyOfFinitePresentation B ((V i.val).ι ≫ baseMap) hAU
  have hZcontains : B.Contains Z0 := by
    refine Stacks.AlgebraicGeometry.BigFppfSite.contains_of_openCover B hcard
      (fun i : ι => π.U.homOfLE (le_iSup (fun j : ι => V j.val) i))
      ?hcov ?hcontains
    · intro y
      have hy : y.1 ∈ (⨆ i : ι, V i.val : π.U.Opens) := y.2
      rw [TopologicalSpace.Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      refine ⟨i, ⟨⟨y.1, hi⟩, ?_⟩⟩
      apply Subtype.ext
      rw [Scheme.homOfLE_apply]
    · intro i
      exact hVcontains i
  let z0 : R.space.obj (op Z0) := π.a.app (op Z0) Zopen.ι
  let c0 : CategoricalPullback (p.app ⟨op Z0⟩).toFunctor (t.app ⟨op Z0⟩).toFunctor := R.objOf z0
  let s0 : S.X.toSchPseudofunctor.obj ⟨op Z0⟩ := (A.map.app ⟨op Z0⟩).toFunctor.obj c0.snd
  let y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν p).obj ⟨op Z0⟩ :=
    ⟨s0, c0.fst, c0.iso.symm⟩
  let phiObj : ∀ (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor →
      CategoricalPullback (ν.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
    fun b c => ⟨(A.map.app ⟨b⟩).toFunctor.obj c.snd, c.fst, c.iso.symm⟩
  have phiIso : ∀ (b : Scheme.{u}ᵒᵖ)
      {c d : CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor},
      (c ≅ d) → (phiObj b c ≅ phiObj b d) := by
    intro b c d e
    let eFst := (CategoricalPullback.π₁ (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso e
    let eSnd := (CategoricalPullback.π₂ (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso e
    refine CategoricalPullback.mkIso
      ((A.map.app ⟨b⟩).toFunctor.mapIso eSnd) eFst ?_
    simp only [phiObj, Functor.mapIso_hom]
    change (ν.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map e.hom.snd) ≫ d.iso.inv =
      c.iso.inv ≫ (p.app ⟨b⟩).toFunctor.map e.hom.fst
    exact e.hom.w'
  have phiMapIso : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      phiObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t v).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p v).obj (phiObj b c) := by
    intro b b' v c
    let eNat := (Cat.Hom.toNatIso (A.map.naturality v.toLoc)).app c.snd
    have hcomp : (ν.app ⟨b'⟩).toFunctor.map
        ((A.map.naturality v.toLoc).hom.toNatTrans.app c.snd) ≫
        (ν.naturality v.toLoc).hom.toNatTrans.app ((A.map.app ⟨b⟩).toFunctor.obj c.snd)
        = (t.naturality v.toLoc).hom.toNatTrans.app c.snd :=
      (CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app A.map ν v.toLoc
        c.snd).symm
    refine CategoricalPullback.mkIso eNat (Iso.refl _) ?_
    simp only [phiObj, eNat, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
      CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
      Iso.symm_hom]
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [hcomp]
    simp only [TauCeti.Stack.twoFiberProduct.mapIso]
    erw [Iso.symm_hom, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
      CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv, CategoryTheory.Iso.app_hom,
      Cat.Hom.toNatIso_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm
  have yZ_phi : yZ ≅ phiObj (op Z) cZ := by
    refine CategoricalPullback.mkIso hsIso (Iso.refl _) ?_
    change (ν.app ⟨op Z⟩).toFunctor.map hsIso.hom ≫
        ((ν.app ⟨op Z⟩).toFunctor.map hsIso.inv ≫ yZ.iso.hom) =
      yZ.iso.hom ≫ (p.app ⟨op Z⟩).toFunctor.map (𝟙 yZ.snd)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

  have hcover : Presieve.ofArrows (fun i : ι => (W i.val : Scheme))
      (fun i => Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) i) ∈
      Scheme.fppfPrecoverage T' := by
    show Presieve.ofArrows (fun i : ι => (W i.val : Scheme))
      (fun i => Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) i) ∈
      Scheme.fppfPrecoverage (∐ fun i : ι => (W i.val : Scheme))
    rw [show Scheme.fppfPrecoverage =
      Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
      Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, fun i => ⟨inferInstance, inferInstance⟩⟩
    intro x
    have hx : x ∈ (⊤ : Scheme.Opens (∐ fun i : ι => (W i.val : Scheme))) := trivial
    rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover _)] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  have hpt_r : R.space.map r.op z0 = R.space.map qq.op zAaff := by
    have hsep : Presieve.IsSeparatedFor R.space
        ((Sieve.generate (Presieve.ofArrows (fun i : ι => (W i.val : Scheme))
          (fun i => Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) i))) : Presieve T') :=
      (R.isAlgebraicSpace.isSheaf.isSheafFor _
        (Precoverage.generate_mem_toGrothendieck hcover)).isSeparatedFor
    have hsep' : Presieve.IsSeparatedFor R.space
        (Presieve.ofArrows (fun i : ι => (W i.val : Scheme))
          (fun i => Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) i)) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep
    refine hsep'.ext ?_
    intro Y f hf
    obtain ⟨i, hi⟩ := hf
    have hnat : R.space.map
        (w (⟨i, hi⟩ : ι).val ≫ π.U.homOfLE (le_iSup (fun j : ι => V j.val) ⟨i, hi⟩)).op z0
        = π.a.app (op (W (⟨i, hi⟩ : ι).val : Scheme))
          (w (⟨i, hi⟩ : ι).val ≫ (V (⟨i, hi⟩ : ι).val).ι) := by
      simpa [z0, Z0, Zopen, Category.assoc, Scheme.homOfLE_ι] using (π.a.naturality_apply
          (w (⟨i, hi⟩ : ι).val ≫ π.U.homOfLE (le_iSup (fun j : ι => V j.val) ⟨i, hi⟩)).op
          Zopen.ι).symm
    have happ := congrArg (fun η : yoneda.obj (W (⟨i, hi⟩ : ι).val : Scheme) ⟶ R.space =>
      η.app (op (W (⟨i, hi⟩ : ι).val : Scheme)) (𝟙 (W (⟨i, hi⟩ : ι).val : Scheme)))
      (hProps (⟨i, hi⟩ : ι).val).2.2.2.2
    simp only [NatTrans.comp_app, CategoryTheory.comp_apply, yoneda_map_app,
      TypeCat.ofHom_apply, CategoryTheory.Category.id_comp] at happ
    simp only [rAaff, CategoryTheory.yonedaEquiv_symm_app_apply] at happ
    have hL : R.space.map (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op
        (R.space.map r.op z0)
        = R.space.map (w (⟨i, hi⟩ : ι).val ≫
            π.U.homOfLE (le_iSup (fun j : ι => V j.val) ⟨i, hi⟩)).op z0 := by
      calc R.space.map (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op
            (R.space.map (Limits.Sigma.desc (fun i : ι =>
              w i.val ≫ π.U.homOfLE (le_iSup (fun j : ι => V j.val) i))).op z0)
          = R.space.map ((Limits.Sigma.desc (fun i : ι =>
                w i.val ≫ π.U.homOfLE (le_iSup (fun j : ι => V j.val) i))).op ≫
                (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op) z0 :=
            (CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp R.space _ _) z0).symm
        _ = R.space.map (w (⟨i, hi⟩ : ι).val ≫
              π.U.homOfLE (le_iSup (fun j : ι => V j.val) ⟨i, hi⟩)).op z0 := by
            congr 2
            simp only [← CategoryTheory.op_comp, Limits.Sigma.ι_comp_desc]
    rw [hL, hnat]
    have hR : R.space.map (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op
        (R.space.map qq.op zAaff)
        = R.space.map (φ (⟨i, hi⟩ : ι).val).op zAaff := by
      calc R.space.map (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op
            (R.space.map (Limits.Sigma.desc (fun i : ι => φ i.val)).op zAaff)
          = R.space.map ((Limits.Sigma.desc (fun i : ι => φ i.val)).op ≫
                (Limits.Sigma.ι (fun i : ι => (W i.val : Scheme)) ⟨i, hi⟩).op) zAaff :=
            (CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp R.space _ _) zAaff).symm
        _ = R.space.map (φ (⟨i, hi⟩ : ι).val).op zAaff := by
            congr 2
            simp only [← CategoryTheory.op_comp, Limits.Sigma.ι_comp_desc]
    rw [hR]
    exact happ
  let cA : CategoricalPullback (p.app ⟨op Aaff⟩).toFunctor (t.app ⟨op Aaff⟩).toFunctor :=
    R.objOf zAaff
  obtain ⟨iso_r⟩ := (R.pointOf_eq_iff
    (c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t r.op).obj c0)
    (d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t qq.op).obj cA)).mp (by
      rw [R.pointOf_restrict, R.pointOf_objOf, hpt_r, R.pointOf_restrict]
      exact congrArg _ (R.pointOf_objOf zAaff).symm)
  obtain ⟨iso_a⟩ := (R.pointOf_eq_iff (c := cA)
    (d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t a.op).obj cZ)).mp (by
      rw [R.pointOf_restrict,
        show R.pointOf cA = zAaff from R.pointOf_objOf zAaff])
  have step1 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p r.op).obj y0 ≅
      phiObj (op T') ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t r.op).obj c0) :=
    (phiMapIso r.op c0).symm
  have step2 : phiObj (op T')
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t r.op).obj c0) ≅
      phiObj (op T') ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t qq.op).obj cA) :=
    phiIso _ iso_r
  have step3 : phiObj (op T')
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t qq.op).obj cA) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p qq.op).obj (phiObj (op Aaff) cA) :=
    phiMapIso qq.op cA
  have step4 : phiObj (op Aaff) cA ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p a.op).obj yZ :=
    (phiIso _ iso_a) ≪≫ (phiMapIso a.op cZ) ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p a.op).mapIso yZ_phi.symm
  have step5 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p qq.op).obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p a.op).obj yZ) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p (qq ≫ a ≫ q).op).obj y :=
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p qq.op).mapIso
      (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} ν p q.op a.op (a ≫ q).op
        (by simp)).app y).symm)) ≪≫
      (((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} ν p (a ≫ q).op qq.op
        (qq ≫ a ≫ q).op (by simp [Category.assoc])).app y).symm)
  exact ⟨T', qq, Z0, hZcontains, r, y0, hqq.1, hqq.2,
    ⟨step1 ≪≫ step2 ≪≫ step3 ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ν p qq.op).mapIso step4 ≪≫ step5⟩⟩


end HodgeAtoms.Stack.IntegralSubstack
