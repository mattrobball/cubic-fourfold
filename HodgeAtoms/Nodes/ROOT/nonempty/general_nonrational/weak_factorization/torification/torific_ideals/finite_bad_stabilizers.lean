module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.finite_closedPoints_of_isConstructible_dim_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Algebra.MonoidAlgebra.KrullDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeReduction
import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.Immersions

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The set of nontrivial units stabilizing some nonfixed closed point of `B` in the overlap of
the source and target opens of a birational cobordism is finite. -/
@[blueprint "finite_bad_stabilizers"]
theorem finite_bad_stabilizers
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ) :
    (letI := ClosedPointAction.action b
     {u : Kˣ | u ≠ 1 ∧ ∃ p : closedPoints B, p.val ∈ cob.sourceOpen ∧
        p.val ∈ cob.targetOpen ∧
        p ∉ MulAction.fixedPoints Kˣ (closedPoints B) ∧ u • p = p}).Finite := by
  letI := ClosedPointAction.action b
  haveI : AlgebraicGeometry.IsSeparated (Over.mk b).hom := inferInstanceAs (AlgebraicGeometry.IsSeparated b)
  -- PROBES (remove)
  haveI : AlgebraicGeometry.IsNoetherian 𝐆.left :=
    Stacks.AlgebraicGeometry.Scheme.isNoetherian_of_finiteType K 𝐆.hom
  haveI : TopologicalSpace.NoetherianSpace 𝐆.left :=
    AlgebraicGeometry.IsNoetherian.noetherianSpace
  haveI : AlgebraicGeometry.IsClosedImmersion
      (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left :=
    AlgebraicGeometry.isClosedImmersion_equalizer_ι_left _ _
  haveI : LocallyOfFiniteType
      (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left :=
    (Stacks.AlgebraicGeometry.isClosedImmersion_finiteType_and_isImmersion_locallyOfFiniteType.1 _).1
  haveI : QuasiCompact (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left :=
    (Stacks.AlgebraicGeometry.isClosedImmersion_finiteType_and_isImmersion_locallyOfFiniteType.1 _).2
  haveI : LocallyOfFiniteType (fst 𝐆 (Over.mk b)).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst 𝐆.hom b))
  haveI : QuasiCompact (fst 𝐆 (Over.mk b)).left :=
    inferInstanceAs (QuasiCompact (pullback.fst 𝐆.hom b))
  haveI : LocallyOfFiniteType
      ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫ (fst 𝐆 (Over.mk b)).left) :=
    inferInstance
  haveI : LocallyOfFinitePresentation
      ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫ (fst 𝐆 (Over.mk b)).left) :=
    inferInstance
  haveI : QuasiCompact
      ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫ (fst 𝐆 (Over.mk b)).left) :=
    inferInstance
  have hEhom : (equalizer (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).hom =
      ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫
        (fst 𝐆 (Over.mk b)).left) ≫ 𝐆.hom := by
    rw [← Over.w (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))), Category.assoc,
      Over.w (fst 𝐆 (Over.mk b))]
    rfl
  haveI : LocallyOfFiniteType
      (equalizer (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).hom := by
    rw [hEhom]
    infer_instance
  haveI : QuasiCompact (equalizer (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).hom := by
    rw [hEhom]
    infer_instance
  haveI : CompactSpace 𝐆.left := QuasiCompact.compactSpace_of_compactSpace 𝐆.hom
  have hT : 𝐆.left = Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left K (TauCeti.SplitTorus.characterGroup (Fin 1))
  haveI : IrreducibleSpace (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))) :=
    AlgebraicGeometry.irreducibleSpace_of_isIntegral _
  haveI : IrreducibleSpace 𝐆.left :=
    ((CategoryTheory.Iso.schemeIsoToHomeo (eqToIso hT)).irreducibleSpace_iff).2 inferInstance
  haveI : JacobsonSpace 𝐆.left := LocallyOfFiniteType.jacobsonSpace 𝐆.hom
  have hdimGm : topologicalKrullDim 𝐆.left = 1 := by
    rw [hT, TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec,
      ringKrullDim_eq_of_ringEquiv (ClosedPointAction.coordinateEquiv (R := K)).toRingEquiv,
      TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank]
    simp
  have hproperGm : ∀ F : Set 𝐆.left, IsClosed F → F ≠ Set.univ → F.Finite := by
    intro F hF hne
    obtain ⟨T, hTfin, hTclosed, hTirr, hFunion⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hF
    have htfin : ∀ t ∈ T, t.Finite := by
      intro t ht
      rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · exact Set.finite_empty
      · have htne : t ≠ Set.univ := by
          intro htuniv
          apply hne
          apply Set.eq_univ_of_forall
          intro x
          rw [hFunion]
          exact Set.mem_sUnion.mpr ⟨t, ht, by rw [htuniv]; exact Set.mem_univ x⟩
        have hsing := Stacks.Topology.Dimension.properIrreducibleClosed_eq_singleton hdimGm
          ⟨t, hTirr t ht, hTclosed t ht⟩ htne hy
        have hteq : t = {y} := hsing
        rw [hteq]
        exact Set.finite_singleton _
    rw [hFunion]
    exact hTfin.sUnion htfin
  let pt : Kˣ → 𝐆.left := fun u =>
    ((ClosedPointAction.closedPointEquiv 𝐆.hom) (ClosedPointAction.pointsEquiv.symm u)).val
  have hpt_closed : ∀ u : Kˣ, pt u ∈ closedPoints 𝐆.left := fun u =>
    ((ClosedPointAction.closedPointEquiv 𝐆.hom) (ClosedPointAction.pointsEquiv.symm u)).property
  have hpt_inj : Function.Injective pt := by
    intro u v huv
    apply ClosedPointAction.pointsEquiv.symm.injective
    apply (ClosedPointAction.closedPointEquiv 𝐆.hom).injective
    apply Subtype.ext
    exact huv
  have hpt_eval : ∀ u : Kˣ, pt u =
      (ClosedPointAction.pointsEquiv.symm u).left (IsLocalRing.closedPoint K) := fun u =>
    ClosedPointAction.closedPointEquiv_val 𝐆.hom _
  set twoU : Kˣ := Units.mk0 2 two_ne_zero with htwoUdef
  have htwoUval : (twoU : K) = 2 := rfl
  have hpow_inj : Function.Injective (fun n : ℕ => twoU ^ (n + 1)) := by
    intro a b hab
    have hval : (2 : K) ^ (a + 1) = (2 : K) ^ (b + 1) := by
      have h2 := congrArg Units.val hab
      simpa [Units.val_pow_eq_pow_val, htwoUval] using h2
    have hcast : (((2 : ℕ) ^ (a + 1) : ℕ) : K) = (((2 : ℕ) ^ (b + 1) : ℕ) : K) := by
      push_cast
      exact hval
    have hnat : (2 : ℕ) ^ (a + 1) = (2 : ℕ) ^ (b + 1) := Nat.cast_injective hcast
    have hsucc : a + 1 = b + 1 := Nat.pow_right_injective (by norm_num) hnat
    omega
  have hclosed : ∀ u : Kˣ, IsClosed (Set.range
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left) := by
    intro u
    haveI : AlgebraicGeometry.IsSeparated (Over.mk b).hom :=
      inferInstanceAs (AlgebraicGeometry.IsSeparated b)
    haveI := AlgebraicGeometry.isClosedImmersion_equalizer_ι_left
      (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))
    exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding _).isClosed_range
  have hnotmem : ∀ (u : Kˣ) (q : closedPoints B), u • q ≠ q →
      q.val ∉ Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left := by
    intro u q hq hmem
    obtain ⟨y, hy⟩ := hmem
    apply hq
    apply Subtype.ext
    rw [ClosedPointAction.translation_apply, ← hy]
    have hcond := congrArg Over.Hom.left
      (equalizer.condition (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b)))
    rw [Over.comp_left, Over.comp_left] at hcond
    show ((equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left ≫
      (ClosedPointAction.translation b u).hom.left) y =
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left y
    rw [hcond]
    simp
  have hmem : ∀ (u : Kˣ) (p : closedPoints B), u • p = p →
      p.val ∈ Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left := by
    intro u p hp
    have hcomp : (ClosedPointAction.closedPointEquiv b).symm p ≫
          (ClosedPointAction.translation b u).hom =
        (ClosedPointAction.closedPointEquiv b).symm p ≫ 𝟙 (Over.mk b) := by
      rw [Category.comp_id]
      have h : (ClosedPointAction.closedPointEquiv b).symm p ≫
            (ClosedPointAction.translation b u).hom =
          ClosedPointAction.pointsEquiv.symm u •
            (ClosedPointAction.closedPointEquiv b).symm p := by
        rw [ClosedPointAction.translation_eq, TauCeti.comp_translation_hom, toUnit_unit,
          Category.id_comp]
      rw [h]
      apply (ClosedPointAction.closedPointEquiv b).injective
      rw [← ClosedPointAction.smul_eq b u p, Equiv.apply_symm_apply]
      exact hp
    refine ⟨(equalizer.lift ((ClosedPointAction.closedPointEquiv b).symm p) hcomp).left
      (IsLocalRing.closedPoint K), ?_⟩
    have hlift := congrArg Over.Hom.left
      (equalizer.lift_ι ((ClosedPointAction.closedPointEquiv b).symm p) hcomp)
    rw [Over.comp_left] at hlift
    have hval : ((ClosedPointAction.closedPointEquiv b).symm p).left
        (IsLocalRing.closedPoint K) = p.val := by
      rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
    rw [← hval]
    show ((equalizer.lift ((ClosedPointAction.closedPointEquiv b).symm p) hcomp).left ≫
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)
        (IsLocalRing.closedPoint K) =
      ((ClosedPointAction.closedPointEquiv b).symm p).left (IsLocalRing.closedPoint K)
    rw [hlift]
  set NF : Set B := ⋃ (u : Kˣ) (_ : u ≠ 1),
    (Set.range (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)ᶜ with hNFdef
  have hNFopen : IsOpen NF := by
    rw [hNFdef]
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro _
    exact (hclosed u).isOpen_compl
  have hNFchar : ∀ p : closedPoints B,
      p.val ∈ NF ↔ p ∉ MulAction.fixedPoints Kˣ (closedPoints B) := by
    intro p
    constructor
    · intro hp hfix
      obtain ⟨u, -, hpu⟩ : ∃ u : Kˣ, u ≠ 1 ∧ p.val ∉ Set.range
          (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left := by
        simpa [hNFdef] using hp
      exact hpu (hmem u p (hfix u))
    · intro hp
      obtain ⟨u, hu⟩ : ∃ u : Kˣ, u • p ≠ p := by
        by_contra hcon
        push Not at hcon
        exact hp hcon
      have hu1 : u ≠ 1 := by
        rintro rfl
        simp at hu
      rw [hNFdef]
      exact Set.mem_iUnion₂.mpr ⟨u, hu1, hnotmem u p hu⟩
  set Eobj := equalizer (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b)) with hEobjdef
  set fstE : Eobj.left ⟶ 𝐆.left :=
    (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫ (fst 𝐆 (Over.mk b)).left with hfstEdef
  set sndE : Eobj.left ⟶ B :=
    (equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left ≫ (snd 𝐆 (Over.mk b)).left with hsndEdef
  haveI : TopologicalSpace.NoetherianSpace Eobj.left := by
    haveI : AlgebraicGeometry.IsNoetherian Eobj.left :=
      Stacks.AlgebraicGeometry.Scheme.isNoetherian_of_finiteType K Eobj.hom
    exact AlgebraicGeometry.IsNoetherian.noetherianSpace
  set W : Set Eobj.left :=
    sndE ⁻¹' ((cob.sourceOpen : Set B) ∩ (cob.targetOpen : Set B) ∩ NF) with hWdef
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact ((cob.sourceOpen.isOpen.inter cob.targetOpen.isOpen).inter hNFopen).preimage
      sndE.continuous
  have hWconstr : Topology.IsConstructible W :=
    (TopologicalSpace.NoetherianSpace.isCompact W).isConstructible hWopen
  have hSconstr : Topology.IsConstructible (fstE '' W) :=
    AlgebraicGeometry.Scheme.Hom.isConstructible_image fstE hWconstr
  have hev : ∀ (v : Kˣ) (p : closedPoints B),
      (ClosedPointAction.orbit b p).left (pt v) = (v • p).val := by
    intro v p
    have h1 := ClosedPointAction.orbit_evaluate b v p
    have h2 := congrArg Subtype.val h1
    rw [ClosedPointAction.closedPointEquiv_val, Over.comp_left] at h2
    change (ClosedPointAction.orbit b p).left
        ((ClosedPointAction.pointsEquiv.symm v).left (IsLocalRing.closedPoint K)) =
      (v • p).val at h2
    rwa [← hpt_eval] at h2
  have hmiss : ∀ n : ℕ, pt (twoU ^ (n + 1)) ∉ fstE '' W := by
    intro n hmem
    obtain ⟨e, heW, hfst⟩ := hmem
    have heW' : sndE e ∈ (cob.sourceOpen : Set B) ∩ (cob.targetOpen : Set B) ∩ NF := heW
    have hFclosed : IsClosed (fstE ⁻¹' {pt (twoU ^ (n + 1))}) :=
      (mem_closedPoints_iff.mp (hpt_closed _)).preimage fstE.continuous
    haveI : JacobsonSpace Eobj.left := LocallyOfFiniteType.jacobsonSpace Eobj.hom
    obtain ⟨e', ⟨he'W, he'F⟩, he'closed⟩ := nonempty_inter_closedPoints
      (Z := W ∩ fstE ⁻¹' {pt (twoU ^ (n + 1))})
      ⟨e, heW, Set.mem_preimage.mpr (by rw [hfst]; exact Set.mem_singleton _)⟩
      (hWopen.isLocallyClosed.inter hFclosed.isLocallyClosed)
    have hfst' : fstE e' = pt (twoU ^ (n + 1)) := he'F
    have he'W' : sndE e' ∈ (cob.sourceOpen : Set B) ∩ (cob.targetOpen : Set B) ∩ NF := he'W
    set φe' : 𝟙_ (Over 𝐒) ⟶ Eobj :=
      (ClosedPointAction.closedPointEquiv Eobj.hom).symm ⟨e', he'closed⟩ with hφe'def
    have hφe'pt : φe'.left (IsLocalRing.closedPoint K) = e' := by
      rw [hφe'def, ← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
    set q : 𝟙_ (Over 𝐒) ⟶ 𝐆 ⊗ Over.mk b :=
      φe' ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b)) with hqdef
    set gg : 𝟙_ (Over 𝐒) ⟶ 𝐆 := q ≫ fst 𝐆 (Over.mk b) with hgdef
    set xx : 𝟙_ (Over 𝐒) ⟶ Over.mk b := q ≫ snd 𝐆 (Over.mk b) with hxdef
    have hg : gg = ClosedPointAction.pointsEquiv.symm (twoU ^ (n + 1)) := by
      apply (ClosedPointAction.closedPointEquiv 𝐆.hom).injective
      apply Subtype.ext
      show gg.left (IsLocalRing.closedPoint K) = pt (twoU ^ (n + 1))
      rw [hgdef, hqdef, Over.comp_left, Over.comp_left]
      change (fst 𝐆 (Over.mk b)).left
          ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left
            (φe'.left (IsLocalRing.closedPoint K))) = pt (twoU ^ (n + 1))
      rw [hφe'pt]
      exact hfst'
    set p : closedPoints B := ClosedPointAction.closedPointEquiv b xx with hpdef
    have hpval : p.val = sndE e' := by
      show xx.left (IsLocalRing.closedPoint K) = sndE e'
      rw [hxdef, hqdef, hsndEdef, Over.comp_left, Over.comp_left]
      change (snd 𝐆 (Over.mk b)).left
          ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left
            (φe'.left (IsLocalRing.closedPoint K))) =
        (snd 𝐆 (Over.mk b)).left
          ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left e')
      rw [hφe'pt]
    have hgx : gg • xx = xx := by
      have h1 : gg • xx = q ≫ γ[𝐆, Over.mk b] := by
        rw [hgdef, hxdef, Hom.smul_def, ← comp_lift_assoc]
        congr 1
        rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
      have h2 : q ≫ γ[𝐆, Over.mk b] = xx := by
        rw [hxdef, hqdef, Category.assoc, Category.assoc, equalizer.condition]
      exact h1.trans h2
    have hup : twoU ^ (n + 1) • p = p := by
      have hsmul : ClosedPointAction.pointsEquiv.symm (twoU ^ (n + 1)) • xx = xx := by
        rw [← hg]
        exact hgx
      have hxx : (ClosedPointAction.closedPointEquiv b).symm p = xx := by
        rw [hpdef, Equiv.symm_apply_apply]
      rw [ClosedPointAction.smul_eq, hxx, hsmul]
    have hpNF : p.val ∈ NF := by
      rw [hpval]
      exact ((Set.mem_inter_iff _ _ _).mp he'W').2
    have hpnonfixed : p ∉ MulAction.fixedPoints Kˣ (closedPoints B) :=
      (hNFchar p).mp hpNF
    have hFpclosed : IsClosed ((ClosedPointAction.orbit b p).left ⁻¹' {p.val}) :=
      (mem_closedPoints_iff.mp p.property).preimage (ClosedPointAction.orbit b p).left.continuous
    have hFpne : (ClosedPointAction.orbit b p).left ⁻¹' {p.val} ≠ Set.univ := by
      intro hFpuniv
      obtain ⟨v, hv⟩ : ∃ v : Kˣ, v • p ≠ p := by
        by_contra hcon
        push Not at hcon
        exact hpnonfixed hcon
      have hmemv : pt v ∈ (ClosedPointAction.orbit b p).left ⁻¹' {p.val} := by
        rw [hFpuniv]
        exact Set.mem_univ _
      have hmemveq : (ClosedPointAction.orbit b p).left (pt v) = p.val :=
        Set.mem_singleton_iff.mp hmemv
      exact hv (Subtype.ext ((hev v p).symm.trans hmemveq))
    have hFpfineq := hproperGm _ hFpclosed hFpne
    have hsub2 : Set.range (fun m : ℕ => pt ((twoU ^ (n + 1)) ^ m)) ⊆
        (ClosedPointAction.orbit b p).left ⁻¹' {p.val} := by
      rintro _ ⟨m, rfl⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, hev]
      have hupm : ∀ m : ℕ, (twoU ^ (n + 1)) ^ m • p = p := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ', mul_smul, ihm, hup]
      rw [hupm m]
    have hpow2inj : Function.Injective (fun m : ℕ => (twoU ^ (n + 1)) ^ m) := by
      intro a b hab
      have hval : (2 : K) ^ ((n + 1) * a) = (2 : K) ^ ((n + 1) * b) := by
        have h2 := congrArg Units.val hab
        simpa [Units.val_pow_eq_pow_val, htwoUval, pow_mul] using h2
      have hcast : (((2 : ℕ) ^ ((n + 1) * a) : ℕ) : K) = (((2 : ℕ) ^ ((n + 1) * b) : ℕ) : K) := by
        push_cast
        exact hval
      have hnat : (2 : ℕ) ^ ((n + 1) * a) = (2 : ℕ) ^ ((n + 1) * b) := Nat.cast_injective hcast
      have hmul : (n + 1) * a = (n + 1) * b := Nat.pow_right_injective (by norm_num) hnat
      exact mul_left_cancel₀ (by omega) hmul
    exact (Set.infinite_range_of_injective (hpt_inj.comp hpow2inj)) (hFpfineq.subset hsub2)
  have hBadsub : ∀ u : Kˣ, u ≠ 1 →
      (∃ p : closedPoints B, p.val ∈ cob.sourceOpen ∧ p.val ∈ cob.targetOpen ∧
        p ∉ MulAction.fixedPoints Kˣ (closedPoints B) ∧ u • p = p) →
      pt u ∈ fstE '' W := by
    intro u _ ⟨p, hp1, hp2, hp3, hp4⟩
    set xx : 𝟙_ (Over 𝐒) ⟶ Over.mk b := (ClosedPointAction.closedPointEquiv b).symm p with hxdef
    set gg : 𝟙_ (Over 𝐒) ⟶ 𝐆 := ClosedPointAction.pointsEquiv.symm u with hgdef
    have hgx : gg • xx = xx := by
      apply (ClosedPointAction.closedPointEquiv b).injective
      rw [hxdef, hgdef, ← ClosedPointAction.smul_eq, hp4, Equiv.apply_symm_apply]
    set q : 𝟙_ (Over 𝐒) ⟶ 𝐆 ⊗ Over.mk b := CartesianMonoidalCategory.lift gg xx with hqdef
    have hk : q ≫ γ[𝐆, Over.mk b] = q ≫ snd 𝐆 (Over.mk b) := by
      have h1 : q ≫ γ[𝐆, Over.mk b] = gg • xx := by
        rw [hqdef, ← Hom.smul_def]
      rw [h1, hgx, hqdef, CartesianMonoidalCategory.lift_snd]
    set e0m : 𝟙_ (Over 𝐒) ⟶ Eobj := equalizer.lift q hk with he0def
    have hcomp : e0m ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b)) = q :=
      equalizer.lift_ι q hk
    have hsndE0 : sndE (e0m.left (IsLocalRing.closedPoint K)) = p.val := by
      rw [hsndEdef]
      change (snd 𝐆 (Over.mk b)).left
          ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left
            (e0m.left (IsLocalRing.closedPoint K))) = p.val
      change (((e0m ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))) ≫
          snd 𝐆 (Over.mk b)).left) (IsLocalRing.closedPoint K) = p.val
      rw [show ((e0m ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))) ≫
            snd 𝐆 (Over.mk b)) =
          CartesianMonoidalCategory.lift gg xx ≫ snd 𝐆 (Over.mk b) from by rw [hcomp, hqdef],
        CartesianMonoidalCategory.lift_snd, hxdef,
        ← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
    have hfstE0 : fstE (e0m.left (IsLocalRing.closedPoint K)) = pt u := by
      rw [hfstEdef]
      change (fst 𝐆 (Over.mk b)).left
          ((equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))).left
            (e0m.left (IsLocalRing.closedPoint K))) = pt u
      change (((e0m ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))) ≫
          fst 𝐆 (Over.mk b)).left) (IsLocalRing.closedPoint K) = pt u
      rw [show ((e0m ≫ equalizer.ι (γ[𝐆, Over.mk b]) (snd 𝐆 (Over.mk b))) ≫
            fst 𝐆 (Over.mk b)) =
          CartesianMonoidalCategory.lift gg xx ≫ fst 𝐆 (Over.mk b) from by rw [hcomp, hqdef],
        CartesianMonoidalCategory.lift_fst, hgdef]
      exact (hpt_eval u).symm
    refine ⟨e0m.left (IsLocalRing.closedPoint K), ?_, hfstE0⟩
    rw [hWdef]
    show sndE (e0m.left (IsLocalRing.closedPoint K)) ∈
      (cob.sourceOpen : Set B) ∩ (cob.targetOpen : Set B) ∩ NF
    rw [hsndE0]
    exact ⟨⟨hp1, hp2⟩, (hNFchar p).mpr hp3⟩
  have hfin : {x : 𝐆.left | x ∈ fstE '' W ∧ x ∈ closedPoints 𝐆.left}.Finite :=
    finite_closedPoints_of_isConstructible_dim_one hdimGm hSconstr
      (fun n => hpt_closed _) (hpt_inj.comp hpow_inj) hmiss
  have hsub : pt '' {u : Kˣ | u ≠ 1 ∧ ∃ p : closedPoints B, p.val ∈ cob.sourceOpen ∧
        p.val ∈ cob.targetOpen ∧ p ∉ MulAction.fixedPoints Kˣ (closedPoints B) ∧
        u • p = p} ⊆
      {x : 𝐆.left | x ∈ fstE '' W ∧ x ∈ closedPoints 𝐆.left} := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hBadsub u hu.1 hu.2, hpt_closed u⟩
  exact (hfin.subset hsub).of_finite_image hpt_inj.injOn

end

end HodgeAtoms
