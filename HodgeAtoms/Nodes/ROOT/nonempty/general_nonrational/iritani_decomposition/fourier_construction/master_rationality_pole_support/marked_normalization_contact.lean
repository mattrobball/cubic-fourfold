module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.child2
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField
import Hironaka.Algebra.RegularSmooth.SchemeForms
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Filtration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ScalarExtensionOrder
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

private lemma isIso_stalkMap_comp_of_open_iso {A B C D : Scheme.{0}}
    (e : A ⟶ B) [IsIso e] (j : B ⟶ C) [IsOpenImmersion j] (ν : C ⟶ D)
    (U : D.Opens) [IsIso (AlgebraicGeometry.morphismRestrict ν U)]
    (a : A) (ha : ν (j (e a)) ∈ U) :
    IsIso ((e ≫ j ≫ ν).stalkMap a) := by
  have hstalk_e : IsIso (e.stalkMap a) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 a
  have hstalk_j : IsIso (j.stalkMap (e a)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 (e a)
  have hstalk_ν : IsIso (ν.stalkMap (j (e a))) := by
    have hopen_lhs : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
      rw [← AlgebraicGeometry.morphismRestrict_ι]
      infer_instance
    let y : (ν ⁻¹ᵁ U).toScheme := ⟨j (e a), ha⟩
    have hstalk_lhs : IsIso (((ν ⁻¹ᵁ U).ι ≫ ν).stalkMap y) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp hopen_lhs).2 y
    have hstalk_ι : IsIso ((ν ⁻¹ᵁ U).ι.stalkMap y) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 y
    rw [Scheme.Hom.stalkMap_comp] at hstalk_lhs
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hstalk_ι hstalk_lhs
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (@IsIso.comp_isIso _ _ _ _ _ _ _ hstalk_ν hstalk_j) hstalk_e

private lemma lift_section_through_component_iso
    {D N Z : Scheme.{0}} (ρ : D ⟶ S) (ν : N ⟶ D) (U : D.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict ν U)]
    (ι : Z ⟶ N) [IsOpenImmersion ι]
    (e : Over.mk ((ι ≫ ν) ≫ ρ) ≅ Pline)
    (s : S ⟶ D) (hs : s ≫ ρ = 𝟙 S) (hsU : Set.range s ⊆ (U : Set D))
    (hmem : (IsOpenImmersion.lift U.ι s (by rwa [Scheme.Opens.range_ι]) ≫
        (asIso (AlgebraicGeometry.morphismRestrict ν U)).inv ≫ (ν ⁻¹ᵁ U).ι) default ∈
      Set.range ι) :
    ∃ (x : S ⟶ (Pline).left),
      x ≫ (Pline).hom = 𝟙 S ∧
      x ≫ (e.inv.left ≫ ι ≫ ν) = s ∧
      IsIso ((e.inv.left ≫ ι ≫ ν).stalkMap (x default)) := by
  have hsub_sm : Set.range s ⊆ Set.range U.ι := by
    rwa [Scheme.Opens.range_ι]
  let s_sm : S ⟶ U.toScheme := IsOpenImmersion.lift U.ι s hsub_sm
  have hs_sm : s_sm ≫ U.ι = s := IsOpenImmersion.lift_fac U.ι s hsub_sm
  let s_N : S ⟶ N :=
    s_sm ≫ (asIso (AlgebraicGeometry.morphismRestrict ν U)).inv ≫ (ν ⁻¹ᵁ U).ι
  have hs_N : s_N ≫ ν = s := by
    dsimp only [s_N]
    rw [Category.assoc, Category.assoc, ← AlgebraicGeometry.morphismRestrict_ι,
      ← Category.assoc ((asIso (ν ∣_ U)).inv), asIso_inv, IsIso.inv_hom_id,
      Category.id_comp, hs_sm]
  have hsub_comp : Set.range s_N ⊆ Set.range ι := by
    rintro _ ⟨a, rfl⟩
    have ha : a = default := Subsingleton.elim a default
    rw [ha]
    exact hmem
  let s_comp : S ⟶ Z := IsOpenImmersion.lift ι s_N hsub_comp
  have hs_comp : s_comp ≫ ι = s_N := IsOpenImmersion.lift_fac ι s_N hsub_comp
  let x : S ⟶ (Pline).left := s_comp ≫ e.hom.left
  have hcomp_iso : e.hom.left ≫ e.inv.left = 𝟙 Z := by
    rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  have hxh : x ≫ (e.inv.left ≫ ι ≫ ν) = s := by
    calc
      x ≫ (e.inv.left ≫ ι ≫ ν) = s_comp ≫ ((e.hom.left ≫ e.inv.left) ≫ ι ≫ ν) := by
        simp only [x, Category.assoc]
      _ = s_comp ≫ (ι ≫ ν) := by rw [hcomp_iso, Category.id_comp]
      _ = (s_comp ≫ ι) ≫ ν := (Category.assoc _ _ _).symm
      _ = s_N ≫ ν := by rw [hs_comp]
      _ = s := hs_N
  refine ⟨x, ?_, hxh, ?_⟩
  · calc
      x ≫ (Pline).hom = s_comp ≫ (e.hom.left ≫ (Pline).hom) := Category.assoc _ _ _
      _ = s_comp ≫ (ι ≫ ν) ≫ ρ := by rw [Over.w e.hom]; rfl
      _ = ((s_comp ≫ ι) ≫ ν) ≫ ρ := by simp only [Category.assoc]
      _ = (s_N ≫ ν) ≫ ρ := by rw [hs_comp]
      _ = s ≫ ρ := by rw [hs_N]
      _ = 𝟙 S := hs
  · have : IsIso e.inv.left :=
      ⟨e.hom.left,
        by rw [← Over.comp_left, Iso.inv_hom_id]; rfl,
        hcomp_iso⟩
    have haU : ν (ι (e.inv.left (x default))) ∈ U := by
      change (x ≫ (e.inv.left ≫ ι ≫ ν)) default ∈ U
      rw [hxh]
      exact hsU ⟨default, rfl⟩
    exact isIso_stalkMap_comp_of_open_iso e.inv.left ι ν U (x default) haU

private lemma irreducibleComponentι_isOpenImmersion_of_isNormal
    (N : Scheme.{0}) [IsNoetherian N] [TauCeti.AlgebraicGeometry.IsNormalScheme N]
    (Z : Set N) (hZ : Z ∈ irreducibleComponents N) :
    IsOpenImmersion (N.irreducibleComponentι Z hZ) := by
  have hstalk : ∀ x : N,
      IsDomain (N.presheaf.stalk x) ∧ IsIntegrallyClosed (N.presheaf.stalk x) :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk (X := N)).mp inferInstance
  have hZopen : IsOpen Z := (irreducible_component_open_integral N hstalk Z hZ).1
  have hrange : Set.range (N.irreducibleComponentι Z hZ) = Z := by
    rw [Scheme.irreducibleComponentι]
    exact (Scheme.IdealSheafData.range_subschemeι (I := N.irreducibleComponentIdeal Z hZ)).trans rfl
  let U : N.Opens := ⟨Z, hZopen⟩
  have hsub : Set.range (N.irreducibleComponentι Z hZ) ⊆ Set.range U.ι := by
    rw [hrange, Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let lift : N.irreducibleComponent Z hZ ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (N.irreducibleComponentι Z hZ) hsub
  have hfac : lift ≫ U.ι = N.irreducibleComponentι Z hZ :=
    IsOpenImmersion.lift_fac U.ι (N.irreducibleComponentι Z hZ) hsub
  have : IsPreimmersion (lift ≫ U.ι) := by rw [hfac]; infer_instance
  have : IsPreimmersion lift := IsPreimmersion.of_comp lift U.ι
  have hsurj : Function.Surjective lift := by
    intro y
    have hy : U.ι y ∈ Set.range (N.irreducibleComponentι Z hZ) := by rw [hrange]; exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    calc
      U.ι (lift x) = (lift ≫ U.ι) x := (Scheme.Hom.comp_apply lift U.ι x).symm
      _ = N.irreducibleComponentι Z hZ x := congrArg (fun k => k x) hfac
      _ = U.ι y := hx
  have : Surjective lift := ⟨hsurj⟩
  have : IsClosedImmersion lift := IsClosedImmersion.of_isPreimmersion lift (by
    rw [Set.range_eq_univ.mpr hsurj]; exact isClosed_univ)
  have : IsReduced N := TauCeti.AlgebraicGeometry.IsNormalScheme.isReduced N
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsIso lift := isIso_of_isClosedImmersion_of_surjective lift
  rw [← hfac]
  infer_instance

private lemma isNormalScheme_genericCoproduct_normalization
    (D : Scheme.{0}) (ρ : D ⟶ S) [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (hqc : QuasiCompact (Limits.Sigma.desc fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))
    (hqs : QuasiSeparated (Limits.Sigma.desc fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)) :
    let g := Limits.Sigma.desc fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint
    letI : QuasiCompact g := hqc
    letI : QuasiSeparated g := hqs
    TauCeti.AlgebraicGeometry.IsNormalScheme (Scheme.Hom.normalization g) := by
  intro g
  let ι := irreducibleComponents D
  let famSch : ι → Scheme.{0} := fun i =>
    Spec (D.residueField i.property.1.genericPoint)
  let X : Scheme.{0} := ∐ famSch
  have hcover : (⨆ i, (Sigma.ι famSch i).opensRange) = (⊤ : X.Opens) := by
    apply le_antisymm le_top
    intro x _
    let p := (sigmaMk famSch).symm x
    have hxι : (Sigma.ι famSch p.fst) p.snd = x := by
      have h : sigmaMk famSch ⟨p.fst, p.snd⟩ = x := (sigmaMk famSch).apply_symm_apply x
      simpa only [sigmaMk_mk] using h
    exact (TopologicalSpace.Opens.mem_iSup).mpr
      ⟨p.fst, (Scheme.Hom.mem_opensRange).mpr ⟨p.snd, hxι⟩⟩
  let cov : X.OpenCover :=
    Scheme.Cover.mkOfCovers ι famSch (fun i => Sigma.ι famSch i) (fun x => by
      have hx : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : X.Opens) := by rw [hcover]; trivial
      obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hx
      obtain ⟨y, rfl⟩ := (Scheme.Hom.mem_opensRange).mp hi
      exact ⟨i, y, rfl⟩)
  have : IsLocallyNoetherian X :=
    (isLocallyNoetherian_iff_openCover cov).mpr fun i => by
      have : IsLocallyNoetherian (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  have : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover cov).mpr fun i => by
      have : TauCeti.AlgebraicGeometry.IsNormalScheme (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  have : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian ρ
    __ := QuasiCompact.compactSpace_of_compactSpace ρ }
  have : Finite ι := finite_irreducibleComponents_of_isNoetherian.to_subtype
  have : ∀ i : ι, IsAffineHom (D.fromSpecResidueField i.property.1.genericPoint) := by
    intro i
    refine ⟨fun U hU => ?_⟩
    let η : D := i.property.1.genericPoint
    by_cases hη : η ∈ U
    · rw [Scheme.fromSpecResidueField_preimage_eq_top η hη]
      exact isAffineOpen_top _
    · have hbot : D.fromSpecResidueField η ⁻¹ᵁ U = ⊥ := by
        ext y
        constructor
        · intro hy
          have hy' : D.fromSpecResidueField η y ∈ U := by simpa [Scheme.Hom.mem_preimage] using hy
          rw [Scheme.fromSpecResidueField_apply] at hy'
          exact (hη hy').elim
        · intro hy; simp at hy
      rw [hbot]
      exact isAffineOpen_bot _
  have : IsAffineHom g := by
    refine ⟨fun W hW => ?_⟩
    let fam : ι → X.Opens := fun i => (Sigma.ι famSch i).opensRange ⊓ (g ⁻¹ᵁ W)
    have hsup : (⨆ i, fam i) = g ⁻¹ᵁ W := by
      apply le_antisymm (iSup_le fun _ => inf_le_right)
      intro x hx
      have hxTop : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : X.Opens) := by rw [hcover]; trivial
      obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hxTop
      exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨i, ⟨hi, hx⟩⟩
    have haff : ∀ i, IsAffineOpen (fam i) := fun i => by
      let fi := D.fromSpecResidueField i.property.1.genericPoint
      have hpre : IsAffineOpen (fi ⁻¹ᵁ W) := hW.preimage fi
      have himage : (Sigma.ι famSch i) ''ᵁ (fi ⁻¹ᵁ W) = fam i := by
        have hcomp : Sigma.ι famSch i ≫ g = fi :=
          Sigma.ι_comp_desc (fun j : ι => D.fromSpecResidueField j.property.1.genericPoint) i
        rw [← hcomp, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.image_preimage_eq_opensRange_inf (Sigma.ι famSch i) (g ⁻¹ᵁ W)
      rw [← himage]
      exact hpre.image_of_isOpenImmersion (Sigma.ι famSch i)
    have hdisj : Pairwise (Function.onFun Disjoint fam) := fun i j hij =>
      Disjoint.mono inf_le_left inf_le_left (disjoint_opensRange_sigmaι famSch i j hij)
    rw [← hsup]
    exact IsAffineOpen.iSup_of_disjoint haff hdisj
  exact Scheme.Hom.isNormalScheme_normalization g

/-- Every marking of a genus-zero marked map over `Spec ℂ` lifts to a `ℂ`-point on some
normalized projective-line component, where the normalization map induces an isomorphism on
stalks because markings lie in the smooth locus of the source curve. -/
theorem markedMap_lift_marking_to_normalized_component
    (Y : Over S) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 S) n)
    {V : Type} [Fintype V]
    (f : V → (Pline ⟶ Y))
    (hfac : stableMapPointNormalizedFactorization ℂ Y n ξ V f)
    (i : Fin n) :
    ∃ (v : V) (x : S ⟶ (Pline).left) (h : (Pline).left ⟶ ξ.of.obj.curve.total),
      x ≫ (Pline).hom = 𝟙 S ∧
      x ≫ h = ξ.of.obj.curve.marking i ∧
      h ≫ ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 S) = (f v).left ∧
      IsIso (h.stalkMap (x default)) := by
  classical
  let C : Over S := Over.mk ξ.of.obj.curve.toBase
  let gN := Limits.Sigma.desc fun W : irreducibleComponents C.left =>
    C.left.fromSpecResidueField W.property.1.genericPoint
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n ξ
  have : IsReduced ξ.of.obj.curve.total := insts.2.2.1
  have : IsReduced C.left := insts.2.2.1
  have hqc : QuasiCompact gN := insts.2.2.2.2.1
  have hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
  let N := Scheme.Hom.normalization gN
  let ν : N ⟶ C.left := Scheme.Hom.fromNormalization gN
  have hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  obtain ⟨W, hWbij, e, hf⟩ := (stableMapPointNormalizedFactorization_iff ℂ Y n ξ V f).mp hfac
  let U : C.left.Opens := ξ.of.obj.curve.toBase.smoothLocus
  have hisoν : IsIso (AlgebraicGeometry.morphismRestrict ν U) :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_regular_open
      ξ.of.obj.curve.toBase hqc hqs U
      (fun _ hx => Scheme.isRegularAt_of_mem_smoothLocus ξ.of.obj.curve.toBase hx)
  let s : S ⟶ C.left := ξ.of.obj.curve.marking i
  have hsU : Set.range s ⊆ (U : Set C.left) := ξ.of.obj.curve.range_marking_subset_smoothLocus i
  let y : N := (IsOpenImmersion.lift U.ι s (by rwa [Scheme.Opens.range_ι]) ≫
    (asIso (AlgebraicGeometry.morphismRestrict ν U)).inv ≫ (ν ⁻¹ᵁ U).ι) default
  have hy_mem : y ∈ ⋃₀ irreducibleComponents N := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨Z, hZ, hyZ⟩ := Set.mem_sUnion.mp hy_mem
  obtain ⟨v, hv⟩ := hWbij.2 ⟨Z, hZ⟩
  have hnormN : TauCeti.AlgebraicGeometry.IsNormalScheme N :=
    isNormalScheme_genericCoproduct_normalization C.left ξ.of.obj.curve.toBase hqc hqs
  have hopen_comp : IsOpenImmersion (N.irreducibleComponentι (W v).1 (W v).2) :=
    irreducibleComponentι_isOpenImmersion_of_isNormal N (W v).1 (W v).2
  have hmem : y ∈ Set.range (N.irreducibleComponentι (W v).1 (W v).2) := by
    have hr : Set.range (N.irreducibleComponentι (W v).1 (W v).2) = (W v).1 := by
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal (W v).1 (W v).2)).trans rfl
    rw [hr, hv]
    exact hyZ
  obtain ⟨x, hx, hxh, hiso⟩ :=
    lift_section_through_component_iso ξ.of.obj.curve.toBase ν U
      (N.irreducibleComponentι (W v).1 (W v).2) (e v) s
      (ξ.of.obj.curve.marking_comp_toBase i) hsU hmem
  refine ⟨v, x, (e v).inv.left ≫ N.irreducibleComponentι (W v).1 (W v).2 ≫ ν,
    hx, hxh, ?_, hiso⟩
  simpa only [Category.assoc] using (hf v).symm

/-- If the pullback of an ideal sheaf `D` on `Y` along a genus-zero marked map over `Spec ℂ` has
nonzero stalk ideal contained in `𝔪_p^k` at a marking `p`, then on the normalized projective-line
component through `p` the pullback of `D` is nonvanishing generically and contained in `ker(x)^k`
at the lifted `ℂ`-point `x`. -/
theorem markedMap_finite_contact_normalized_component
    (Y : Over S) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 S) n)
    {V : Type} [Fintype V]
    (f : V → (Pline ⟶ Y))
    (hfac : stableMapPointNormalizedFactorization ℂ Y n ξ V f)
    (i : Fin n) (D : Y.left.IdealSheafData) (k : ℕ) :
    letI : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let m : ξ.of.obj.curve.total ⟶ Y.left := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 S)
    let p : ξ.of.obj.curve.total := ξ.of.obj.curve.marking i default
    (D.comap m).stalkIdeal p ≠ ⊥ →
    (D.comap m).stalkIdeal p ≤ IsLocalRing.maximalIdeal (ξ.of.obj.curve.total.presheaf.stalk p) ^ k →
    ∃ (v : V) (x : S ⟶ (Pline).left),
      x ≫ (Pline).hom = 𝟙 S ∧
      (f v).left (genericPoint (Pline).left) ∉ D.support ∧
      D.comap (f v).left ≤ x.ker ^ k := by
  have : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro m p hne hord
  obtain ⟨v, x, h, hx, hxh, hhm, hiso⟩ :=
    markedMap_lift_marking_to_normalized_component Y ξ f hfac i
  have hp : h (x default) = p := by
    change (x ≫ h) default = p
    rw [hxh]
  refine ⟨v, x, hx, ?_, ?_⟩
  · intro hmem
    have hη_supp : genericPoint (Pline).left ∈ (D.comap (f v).left).support := by
      rwa [Scheme.IdealSheafData.support_comap]
    have hη_ne_top : (D.comap (f v).left).stalkIdeal (genericPoint (Pline).left) ≠ ⊤ :=
      (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top _ _).mp hη_supp
    have hfield : IsField ((Pline).left.presheaf.stalk (genericPoint (Pline).left)) :=
      Field.toIsField (Pline).left.functionField
    have hη_bot : (D.comap (f v).left).stalkIdeal (genericPoint (Pline).left) = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      by_contra ha0
      obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha0
      have htop : (D.comap (f v).left).stalkIdeal (genericPoint (Pline).left) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)
      exact hη_ne_top htop
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := (Pline).left)
      (Opens.mem_top (x default))
    have hηU : genericPoint (Pline).left ∈ U := by
      by_contra hnot
      exact (U.isOpen.isClosed_compl.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hnot)
        (by rw [genericPoint_spec]; trivial)) hxU
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ _ hηU] at hη_bot
    have hU_bot : (D.comap (f v).left).ideal ⟨U, hU⟩ = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have h0 : (Pline).left.presheaf.germ U (genericPoint (Pline).left) hηU a = 0 := by
        have hmem' : (Pline).left.presheaf.germ U (genericPoint (Pline).left) hηU a ∈
            ((D.comap (f v).left).ideal ⟨U, hU⟩).map
              ((Pline).left.presheaf.germ U (genericPoint (Pline).left) hηU).hom :=
          Ideal.mem_map_of_mem _ ha
        rw [hη_bot] at hmem'
        exact hmem'
      exact germ_injective_of_isIntegral (Pline).left (genericPoint (Pline).left) hηU
        (h0.trans (map_zero _).symm)
    have hx_bot : (D.comap (f v).left).stalkIdeal (x default) = ⊥ := by
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ (x default) hxU, hU_bot, Ideal.map_bot]
    rw [← hhm, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap] at hx_bot
    have hne' : (D.comap m).stalkIdeal (h (x default)) ≠ ⊥ := by
      rw [hp]; exact hne
    apply hne'
    rw [eq_bot_iff]
    intro a ha
    have h0 : (h.stalkMap (x default)).hom a = 0 := by
      have hmem' : (h.stalkMap (x default)).hom a ∈
          ((D.comap m).stalkIdeal (h (x default))).map (h.stalkMap (x default)).hom :=
        Ideal.mem_map_of_mem _ ha
      rw [hx_bot] at hmem'
      exact hmem'
    have hinj : Function.Injective (h.stalkMap (x default)).hom :=
      (asIso (h.stalkMap (x default))).commRingCatIsoToRingEquiv.injective
    exact hinj (h0.trans (map_zero _).symm)
  · have : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
    have : IsSeparated (Pline).hom := (inferInstance : IsProper (Pline).hom).1
    have : IsClosedImmersion x := Scheme.Hom.isClosedImmersion_of_comp_eq_id x hx
    rw [Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le]
    intro y
    by_cases hy : y = x default
    · subst hy
      rw [← hhm, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap,
        Scheme.IdealSheafData.stalkIdeal_pow, ← Scheme.Hom.ker_stalkMap_of_isClosedImmersion]
      have hker_max : RingHom.ker (x.stalkMap default).hom =
          IsLocalRing.maximalIdeal ((Pline).left.presheaf.stalk (x default)) := by
        ext a
        rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal,
          ← map_mem_nonunits_iff (x.stalkMap default).hom, ← IsLocalRing.mem_maximalIdeal,
          Stacks.EtaleCohomology.maximalIdeal_stalk_spec_field_eq_bot ℂ default]
        rfl
      rw [hker_max]
      have hord' : (D.comap m).stalkIdeal (h (x default)) ≤
          IsLocalRing.maximalIdeal (ξ.of.obj.curve.total.presheaf.stalk (h (x default))) ^ k := by
        rw [hp]; exact hord
      refine (Ideal.map_mono hord').trans ?_
      rw [Ideal.map_pow]
      have hmax_le : (IsLocalRing.maximalIdeal (ξ.of.obj.curve.total.presheaf.stalk (h (x default)))).map
          (h.stalkMap (x default)).hom ≤
          IsLocalRing.maximalIdeal ((Pline).left.presheaf.stalk (x default)) :=
        Ideal.map_le_iff_le_comap.mpr fun a ha =>
          (IsLocalRing.mem_maximalIdeal _).mpr
            ((map_mem_nonunits_iff (h.stalkMap (x default)).hom a).mpr
              ((IsLocalRing.mem_maximalIdeal _).mp ha))
      exact Ideal.pow_right_mono hmax_le k
    · have hy_not_supp : y ∉ x.ker.support := by
        change y ∉ (x.ker.support : Set (Pline).left)
        rw [Scheme.Hom.support_ker, x.isClosedEmbedding.isClosed_range.closure_eq]
        rintro ⟨a, rfl⟩
        exact hy (congrArg x (Subsingleton.elim a default))
      rw [Scheme.IdealSheafData.stalkIdeal_pow,
        Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support _ hy_not_supp, Ideal.top_pow]
      exact le_top

/-- If the pullback of an ideal sheaf `D` on `Y` along a genus-zero marked map over `Spec ℂ` has
infinite contact order at a marking `p`, then the normalized projective-line component through
`p` maps entirely into `D.support` and factors scheme-theoretically through `D.subscheme`. -/
theorem markedMap_infinite_contact_component_in_support
    (Y : Over S) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 S) n)
    {V : Type} [Fintype V]
    (f : V → (Pline ⟶ Y))
    (hfac : stableMapPointNormalizedFactorization ℂ Y n ξ V f)
    (i : Fin n) (D : Y.left.IdealSheafData) :
    let m : ξ.of.obj.curve.total ⟶ Y.left := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 S)
    let p : ξ.of.obj.curve.total := ξ.of.obj.curve.marking i default
    (∀ j : ℕ, (D.comap m).stalkIdeal p ≤
      IsLocalRing.maximalIdeal (ξ.of.obj.curve.total.presheaf.stalk p) ^ j) →
    ∃ (v : V) (x : S ⟶ (Pline).left) (h : (Pline).left ⟶ ξ.of.obj.curve.total),
      x ≫ (Pline).hom = 𝟙 S ∧
      x ≫ h = ξ.of.obj.curve.marking i ∧
      h ≫ m = (f v).left ∧
      (∀ y : (Pline).left, (f v).left y ∈ D.support) ∧
      (∃ g : (Pline).left ⟶ D.subscheme, g ≫ D.subschemeι = (f v).left) := by
  have : IsIntegral (Pline).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  intro m p hinf
  obtain ⟨v, x, h, hx, hxh, hhm, -⟩ :=
    markedMap_lift_marking_to_normalized_component Y ξ f hfac i
  have hp : h (x default) = p := by
    change (x ≫ h) default = p
    rw [hxh]
  have : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  have : IsLocallyNoetherian ξ.of.obj.curve.total :=
    LocallyOfFiniteType.isLocallyNoetherian ξ.of.obj.curve.toBase
  obtain ⟨W, hW, hpW, -⟩ := exists_isAffineOpen_mem_and_subset (X := ξ.of.obj.curve.total)
    (Opens.mem_top p)
  have hnoethW : IsNoetherianRing Γ(ξ.of.obj.curve.total, W) :=
    IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let := ξ.of.obj.curve.total.presheaf.algebra_section_stalk ⟨p, hpW⟩
  have := hW.isLocalization_stalk ⟨p, hpW⟩
  have : IsNoetherianRing (ξ.of.obj.curve.total.presheaf.stalk p) :=
    IsLocalization.isNoetherianRing (hW.primeIdealOf ⟨p, hpW⟩).asIdeal.primeCompl
      (ξ.of.obj.curve.total.presheaf.stalk p) hnoethW
  have hbot_p : (D.comap m).stalkIdeal p = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
      (IsLocalRing.maximalIdeal (ξ.of.obj.curve.total.presheaf.stalk p))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
    exact le_iInf hinf
  have hbot_hp : (D.comap m).stalkIdeal (h (x default)) = ⊥ := by
    rw [hp]; exact hbot_p
  have hbot_x : (D.comap (f v).left).stalkIdeal (x default) = ⊥ := by
    rw [← hhm, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap,
      hbot_hp, Ideal.map_bot]
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := (Pline).left)
    (Opens.mem_top (x default))
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ (x default) hxU] at hbot_x
  have hU_bot : (D.comap (f v).left).ideal ⟨U, hU⟩ = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h0 : (Pline).left.presheaf.germ U (x default) hxU a = 0 := by
      have hmem' : (Pline).left.presheaf.germ U (x default) hxU a ∈
          ((D.comap (f v).left).ideal ⟨U, hU⟩).map
            ((Pline).left.presheaf.germ U (x default) hxU).hom :=
        Ideal.mem_map_of_mem _ ha
      rw [hbot_x] at hmem'
      exact hmem'
    exact germ_injective_of_isIntegral (Pline).left (x default) hxU (h0.trans (map_zero _).symm)
  have hηU : genericPoint (Pline).left ∈ U := by
    by_contra hnot
    exact (U.isOpen.isClosed_compl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hnot)
      (by rw [genericPoint_spec]; trivial)) hxU
  have hη_supp : genericPoint (Pline).left ∈ (D.comap (f v).left).support := by
    rw [Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top,
      Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ _ hηU, hU_bot, Ideal.map_bot]
    exact bot_ne_top
  have hall : ∀ y : (Pline).left, (f v).left y ∈ D.support := fun y => by
    have hy : y ∈ (D.comap (f v).left).support :=
      (genericPoint_specializes y).mem_closed (D.comap (f v).left).support.isClosed hη_supp
    rwa [Scheme.IdealSheafData.support_comap] at hy
  have hlift : ∃ g : (Pline).left ⟶ D.subscheme, g ≫ D.subschemeι = (f v).left :=
    (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
      D (f v).left).mpr (by rintro _ ⟨y, rfl⟩; exact hall y)
  exact ⟨v, x, h, hx, hxh, hhm, hall, hlift⟩

end HodgeAtoms
