module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Localization.Normal
import StacksFrontier.RingTheory.IntegrallyClosed.Defs
import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleCapRuleGeneric
import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated


public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Classical in
open Classical in
/-- Explicit version of `belowRankTranslationScheme` exposing the affine-line product
`𝔸(PUnit.{u + 1}; N.left)` and its zero section `AffineSpace.homOfVector (𝟙 N.left) (fun _ => 0)`. -/
theorem belowRankTranslationScheme_explicit
    {K : Type u} [Field K] (N : Over (Spec (CommRingCat.of K)))
    (hNint : AlgebraicGeometry.IsIntegral N.left) (hNnorm : IsNormalScheme N.left)
    (hNsep : IsSeparated N.hom) (hNlft : LocallyOfFiniteType N.hom)
    (hNqc : QuasiCompact N.hom)
    (m : ℤ) (hm : 0 ≤ m)
    (hNdim : topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞)) :
    let πT : 𝔸(PUnit.{u + 1}; N.left) ⟶ N.left := 𝔸(PUnit.{u + 1}; N.left) ↘ N.left
    let T : Over (Spec (CommRingCat.of K)) := Over.mk (πT ≫ N.hom)
    let z : N.left ⟶ T.left := AffineSpace.homOfVector (𝟙 N.left) (fun _ => 0)
    ∃ (hi : AlgebraicGeometry.IsIntegral T.left) (hn : IsNormalScheme T.left)
      (hs : IsSeparated T.hom) (hl : LocallyOfFiniteType T.hom)
      (hq : QuasiCompact T.hom) (hnoeth : IsLocallyNoetherian T.left),
      letI : AlgebraicGeometry.IsIntegral T.left := hi
      letI : IsLocallyNoetherian T.left := hnoeth
      ∃ (η : T.left) (t : T.left.functionFieldˣ),
        AlgebraicGeometry.IsClosedImmersion z ∧ z ≫ T.hom = N.hom ∧
        topologicalKrullDim T.left =
          (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        (∀ y : T.left, TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y =
          if y = η then 1 else 0) ∧
        closure {η} = Set.range z := by
  classical
  haveI : AlgebraicGeometry.IsIntegral N.left := hNint
  haveI : IsNormalScheme N.left := hNnorm
  haveI : IsSeparated N.hom := hNsep
  haveI : LocallyOfFiniteType N.hom := hNlft
  haveI : QuasiCompact N.hom := hNqc
  haveI : IsLocallyNoetherian N.left := LocallyOfFiniteType.isLocallyNoetherian N.hom
  -- The product with the affine line, as affine space over `N`.
  let πT : 𝔸(PUnit.{u + 1}; N.left) ⟶ N.left := 𝔸(PUnit.{u + 1}; N.left) ↘ N.left
  have hΓdomain : ∀ U : N.left.affineOpens, Nonempty ↥U.1 →
      IsDomain Γ(N.left, U.1) := by
    intro U hne
    obtain ⟨x, hx⟩ := hne
    haveI : Nonempty ↥U.1.toScheme := ⟨⟨x, hx⟩⟩
    haveI : Nonempty ↥U.1 := ⟨⟨x, hx⟩⟩
    exact Function.Injective.isDomain (N.left.germToFunctionField U.1).hom
      (Scheme.germToFunctionField_injective (X := N.left) U.1)
  have hΓintclosed : ∀ U : N.left.affineOpens, IsIntegrallyClosed Γ(N.left, U.1) := by
    intro U
    apply Stacks.IsIntegrallyClosed.of_forall_localization_maximal
    intro P _
    let q : Spec (CommRingCat.of Γ(N.left, U.1)) := ⟨P, inferInstance⟩
    let xU : ↥U.1.toScheme := U.2.isoSpec.inv.base q
    let e1 := (Spec.stalkIso (CommRingCat.of Γ(N.left, U.1)) q).commRingCatIsoToRingEquiv.symm
    let e2 := (asIso (U.2.isoSpec.inv.stalkMap q)).commRingCatIsoToRingEquiv.symm
    let e3 := (asIso (U.1.ι.stalkMap xU)).commRingCatIsoToRingEquiv.symm
    exact IsIntegrallyClosed.of_equiv (e1.trans (e2.trans e3)).symm
  have hΓnoeth : ∀ U : N.left.affineOpens, IsNoetherianRing Γ(N.left, U.1) :=
    fun U => IsLocallyNoetherian.component_noetherian U
  haveI : IsLocallyNoetherian 𝔸(PUnit.{u + 1}; N.left) :=
    LocallyOfFiniteType.isLocallyNoetherian (πT ≫ N.hom)
  -- Normality of the product: it is normal over every chart `𝔸¹_U`.
  have hn : IsNormalScheme 𝔸(PUnit.{u + 1}; N.left) := by
    refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y => ?_
    obtain ⟨_, ⟨Uo, hUo, rfl⟩, hyU, -⟩ := N.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (πT.base y)) isOpen_univ
    let U : N.left.affineOpens := ⟨Uo, hUo⟩
    haveI : Nonempty ↥U.1 := ⟨⟨πT.base y, hyU⟩⟩
    haveI : IsDomain Γ(N.left, U.1) := hΓdomain U ⟨⟨πT.base y, hyU⟩⟩
    haveI : IsIntegrallyClosed Γ(N.left, U.1) := hΓintclosed U
    haveI : IsNoetherianRing Γ(N.left, U.1) := hΓnoeth U
    haveI hWnorm : IsNormalScheme
        𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1))) := by
      haveI hSpecnorm : IsNormalScheme
          (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))) := by
        haveI : IsIso (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom) := by
          refine ⟨⟨CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom, ?_, ?_⟩⟩ <;>
            ext x <;> simp
        haveI : IsIso (Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) := by
          infer_instance
        haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) := by
          infer_instance
        exact IsNormalScheme.of_isOpenImmersion (Spec.map (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom))
      exact IsNormalScheme.of_isOpenImmersion
        (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).hom
    haveI : IsOpenImmersion U.2.fromSpec :=
      AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec U.2
    have hW := AffineSpace.isPullback_map (n := PUnit.{u + 1}) U.2.fromSpec
    let eW := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback hW.flip
    have hr : U.2.fromSpec.opensRange = U.1 := by
      ext x
      simp [Scheme.Hom.mem_opensRange, U.2.range_fromSpec]
    rw [hr] at eW
    refine ⟨(πT ⁻¹ᵁ U.1).toScheme, (πT ⁻¹ᵁ U.1).ι, inferInstance, ?_, ⟨y, hyU⟩, rfl⟩
    exact IsNormalScheme.of_isOpenImmersion eW.inv
  have hdim : topologicalKrullDim 𝔸(PUnit.{u + 1}; N.left) =
      (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) := by
    let PB := CategoryTheory.Limits.pullback N.hom
      (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    let φ : PB ⟶ 𝔸(PUnit.{u + 1}; N.left) := AffineSpace.homOfVector
      (CategoryTheory.Limits.pullback.fst N.hom
        (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)))
      (fun _ => (CategoryTheory.Limits.pullback.snd N.hom
        (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
        (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit))
    let ψ : 𝔸(PUnit.{u + 1}; N.left) ⟶ PB := CategoryTheory.Limits.pullback.lift πT
      (AffineSpace.map PUnit.{u + 1} N.hom) (AffineSpace.map_over _).symm
    have e1 : ∀ i : PUnit.{u + 1},
        ψ.appTop ((CategoryTheory.Limits.pullback.snd N.hom
          (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
          (AffineSpace.coord (Spec (CommRingCat.of K)) i)) =
          AffineSpace.coord N.left i := by
      intro i
      have h : (ψ ≫ CategoryTheory.Limits.pullback.snd N.hom
              (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
            (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
            (AffineSpace.map PUnit.{u + 1} N.hom).appTop
              (AffineSpace.coord (Spec (CommRingCat.of K)) i) := by
        simp only [ψ]
        rw [CategoryTheory.Limits.pullback.lift_snd]
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
        RingHom.comp_apply, AffineSpace.map_appTop_coord] using h
    have hφψ : φ ≫ ψ = 𝟙 PB := by
      apply CategoryTheory.Limits.pullback.hom_ext
      · simp [φ, ψ, πT]
      · apply AffineSpace.hom_ext
        · simp [φ, ψ, πT, CategoryTheory.Limits.pullback.condition]
        · intro i
          calc ((φ ≫ ψ) ≫ CategoryTheory.Limits.pullback.snd N.hom
                  (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
                  (AffineSpace.coord (Spec (CommRingCat.of K)) i)
              = (φ ≫ ψ).appTop ((CategoryTheory.Limits.pullback.snd N.hom
                  (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
                  (AffineSpace.coord (Spec (CommRingCat.of K)) i)) := by
                simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
                RingHom.comp_apply]
            _ = φ.appTop (ψ.appTop ((CategoryTheory.Limits.pullback.snd N.hom
                  (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
                  (AffineSpace.coord (Spec (CommRingCat.of K)) i))) := by
                simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
                RingHom.comp_apply]
            _ = φ.appTop (AffineSpace.coord N.left i) := by rw [e1 i]
            _ = (𝟙 PB ≫ CategoryTheory.Limits.pullback.snd N.hom
                  (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
                  (AffineSpace.coord (Spec (CommRingCat.of K)) i) := by
                rw [Category.id_comp]
                exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hψφ : ψ ≫ φ = 𝟙 𝔸(PUnit.{u + 1}; N.left) := by
      apply AffineSpace.hom_ext
      · simp [φ, ψ, πT]
      · intro i
        calc ((ψ ≫ φ).appTop (AffineSpace.coord N.left i))
            = ψ.appTop (φ.appTop (AffineSpace.coord N.left i)) := by
              simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
                RingHom.comp_apply]
          _ = ψ.appTop ((CategoryTheory.Limits.pullback.snd N.hom
                (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))).appTop
                (AffineSpace.coord (Spec (CommRingCat.of K)) i)) := by
              simp only [φ, AffineSpace.homOfVector_appTop_coord]
          _ = AffineSpace.coord N.left i := e1 i
    have hdimPB : topologicalKrullDim PB =
        WithBot.some (Int.toNat m : ℕ∞) + 1 := by
      have hPB : PB = CategoryTheory.Limits.pullback N.hom
          (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)) := rfl
      rw [hPB, Stacks.AlgebraicGeometry.topologicalKrullDim_pullback, hNdim,
        Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_of_finite]
      simp
    have hdimTN : topologicalKrullDim 𝔸(PUnit.{u + 1}; N.left) =
        topologicalKrullDim PB := by
      let hX : PB ≃ₜ 𝔸(PUnit.{u + 1}; N.left) :=
        ⟨⟨⇑φ.base, ⇑ψ.base,
          fun x => by
            have hx : ((φ ≫ ψ).base) x = x := by rw [hφψ]; rfl
            rwa [Scheme.Hom.comp_base] at hx,
          fun y => by
            have hy : ((ψ ≫ φ).base) y = y := by rw [hψφ]; rfl
            rwa [Scheme.Hom.comp_base] at hy⟩,
          φ.continuous, ψ.continuous⟩
      exact (IsHomeomorph.topologicalKrullDim_eq ⇑hX hX.isHomeomorph).symm
    rw [hdimTN, hdimPB]
    rw [if_pos (by omega : (0 : ℤ) ≤ m + 1),
      Int.toNat_add hm (by norm_num : (0 : ℤ) ≤ 1)]
    simp
  let z : N.left ⟶ 𝔸(PUnit.{u + 1}; N.left) :=
    AffineSpace.homOfVector (𝟙 N.left) (fun _ => 0)
  have hzπ : z ≫ πT = 𝟙 N.left := AffineSpace.homOfVector_over _ _
  have hz : AlgebraicGeometry.IsClosedImmersion z :=
    isClosedImmersion_of_isSeparated_section πT z hzπ
  have hcoordne :
      (𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤
        (AffineSpace.coord N.left PUnit.unit) ≠ 0 := by
    have h1ne : (1 : Γ(𝔸(PUnit.{u + 1}; N.left), ⊤)) ≠ 0 := by
      intro h10
      have hinj := Scheme.germToFunctionField_injective
        (X := 𝔸(PUnit.{u + 1}; N.left)) (⊤ : (𝔸(PUnit.{u + 1}; N.left)).Opens)
      have h01 : (𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤ 1 =
          (𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤ 0 := by
        rw [h10]
      rw [map_one, map_zero] at h01
      exact one_ne_zero h01
    have hcoord : AffineSpace.coord N.left PUnit.unit ≠
        (0 : Γ(𝔸(PUnit.{u + 1}; N.left), ⊤)) := by
      intro hc
      have hsec := AffineSpace.homOfVector_appTop_coord πT
        (fun _ => (1 : Γ(𝔸(PUnit.{u + 1}; N.left), ⊤))) PUnit.unit
      rw [hc] at hsec
      simp only [RingHom.map_zero] at hsec
      exact h1ne hsec.symm
    have hinj := Scheme.germToFunctionField_injective
      (X := 𝔸(PUnit.{u + 1}; N.left)) (⊤ : (𝔸(PUnit.{u + 1}; N.left)).Opens)
    exact fun h => hcoord (hinj (by rw [h, map_zero]))
  refine ⟨inferInstanceAs (AlgebraicGeometry.IsIntegral 𝔸(PUnit.{u + 1}; N.left)), hn,
    inferInstanceAs (IsSeparated (πT ≫ N.hom)),
    inferInstanceAs (LocallyOfFiniteType (πT ≫ N.hom)),
    inferInstanceAs (QuasiCompact (πT ≫ N.hom)),
    LocallyOfFiniteType.isLocallyNoetherian (πT ≫ N.hom), ?_⟩
  refine ⟨z.base (genericPoint ↥N.left),
    Units.mk0 _ hcoordne, hz, ?_, hdim, ?_, ?_⟩
  · show z ≫ (πT ≫ N.hom) = N.hom
    rw [← Category.assoc, hzπ, Category.id_comp]
  · intro y
    haveI : AlgebraicGeometry.IsIntegral (Over.mk (πT ≫ N.hom)).left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral 𝔸(PUnit.{u + 1}; N.left))
    haveI : IsLocallyNoetherian (Over.mk (πT ≫ N.hom)).left :=
      LocallyOfFiniteType.isLocallyNoetherian (πT ≫ N.hom)
    rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
    show (𝔸(PUnit.{u + 1}; N.left)).ord
        ((𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤
          (AffineSpace.coord N.left PUnit.unit)) y = _
    obtain ⟨_, ⟨Uo, hUo, rfl⟩, hyU, -⟩ := N.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (πT.base y)) isOpen_univ
    let U : N.left.affineOpens := ⟨Uo, hUo⟩
    haveI : Nonempty ↥U.1 := ⟨⟨πT.base y, hyU⟩⟩
    haveI : Nonempty ↥U.1.toScheme := ⟨⟨πT.base y, hyU⟩⟩
    haveI : IsDomain Γ(N.left, U.1) := hΓdomain U ⟨⟨πT.base y, hyU⟩⟩
    haveI : IsIntegrallyClosed Γ(N.left, U.1) := hΓintclosed U
    haveI : IsNoetherianRing Γ(N.left, U.1) := hΓnoeth U
    haveI : IsLocallyNoetherian
        𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1))) :=
      LocallyOfFiniteType.isLocallyNoetherian
        (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))
          ↘ Spec (CommRingCat.of Γ(N.left, U.1)))
    haveI : IsOpenImmersion U.2.fromSpec :=
      AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec U.2
    have hW := AffineSpace.isPullback_map (n := PUnit.{u + 1}) U.2.fromSpec
    haveI : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} U.2.fromSpec) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hW.flip
        (AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec U.2)
    let eW := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback hW.flip
    have hr : U.2.fromSpec.opensRange = U.1 := by
      haveI : IsOpenImmersion U.2.fromSpec :=
        AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec U.2
      ext x
      simp [Scheme.Hom.mem_opensRange, U.2.range_fromSpec]
    have heWι := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_hom_ι hW.flip
    let yV : (πT ⁻¹ᵁ U.2.fromSpec.opensRange).toScheme :=
      ⟨y, by rw [hr]; exact hyU⟩
    let yW : 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1))) := eW.inv.base yV
    have hyW : (AffineSpace.map PUnit.{u + 1} U.2.fromSpec).base yW = y := by
      have h1 : eW.hom.base (eW.inv.base yV) = yV := by
        show eW.hom (eW.inv yV) = yV
        rw [← Scheme.Hom.comp_apply, eW.inv_hom_id]
        rfl
      calc (AffineSpace.map PUnit.{u + 1} U.2.fromSpec).base yW
          = (eW.hom ≫ (πT ⁻¹ᵁ U.2.fromSpec.opensRange).ι).base (eW.inv.base yV) :=
            congrArg (fun g : _ ⟶ 𝔸(PUnit.{u + 1}; N.left) => g.base (eW.inv.base yV)) heWι.symm
        _ = (πT ⁻¹ᵁ U.2.fromSpec.opensRange).ι.base (eW.hom.base (eW.inv.base yV)) := by
            simp [Scheme.Hom.comp_base, Scheme.Hom.comp_apply]
        _ = y := by simp only [h1]; rfl
    -- Transport the order to the affine chart `𝔸¹_U`, then to `Spec Γ(U)[X]`.
    have step1 : (𝔸(PUnit.{u + 1}; N.left)).ord
          ((𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤
            (AffineSpace.coord N.left PUnit.unit)) y =
        (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).ord
          ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤
            (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit)) yW := by
      have hff : AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (AffineSpace.map PUnit.{u + 1} U.2.fromSpec)
            ((𝔸(PUnit.{u + 1}; N.left)).germToFunctionField ⊤
              (AffineSpace.coord N.left PUnit.unit)) =
          (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤
            (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit) := by
        have h := AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap
          (AffineSpace.map PUnit.{u + 1} U.2.fromSpec) ⊤
        have hcoord' := ConcreteCategory.congr_hom h (AffineSpace.coord N.left PUnit.unit)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.preimage_top] at hcoord'
        exact hcoord'.trans (congrArg
          ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤)
          (AffineSpace.map_appTop_coord U.2.fromSpec PUnit.unit))
      rw [← hyW, ← hff]
      exact (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap _ _ _).symm
    have step2 : (𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).ord
          ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤
            (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit)) yW =
        (Spec (CommRingCat.of
          (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).ord
          ((Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)))
          ((AffineSpace.SpecIso PUnit.{u + 1}
            (CommRingCat.of Γ(N.left, U.1))).hom.base yW) := by
      have hff2 : AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).inv
            ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤
              (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit)) =
          (Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)) := by
        have h := AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap
          (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).inv ⊤
        have hcoord' := ConcreteCategory.congr_hom h
          (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.preimage_top] at hcoord'
        exact hcoord'.trans (congrArg
          ((Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤)
          (AffineSpace.SpecIso_inv_appTop_coord
            (CommRingCat.of Γ(N.left, U.1)) PUnit.unit))
      rw [← hff2]
      have hord := TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap
        (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).inv
        ((𝔸(PUnit.{u + 1}; Spec (CommRingCat.of Γ(N.left, U.1)))).germToFunctionField ⊤
          (AffineSpace.coord (Spec (CommRingCat.of Γ(N.left, U.1))) PUnit.unit))
        ((AffineSpace.SpecIso PUnit.{u + 1}
          (CommRingCat.of Γ(N.left, U.1))).hom.base yW)
      simpa [← Scheme.Hom.comp_base] using hord.symm
    have step3 : (Spec (CommRingCat.of
          (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).ord
          ((Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)))
          ((AffineSpace.SpecIso PUnit.{u + 1}
            (CommRingCat.of Γ(N.left, U.1))).hom.base yW) =
        (Spec (CommRingCat.of (Polynomial Γ(N.left, U.1)))).ord
          ((Spec (CommRingCat.of (Polynomial Γ(N.left, U.1)))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso _).inv Polynomial.X))
          ((Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
            ((AffineSpace.SpecIso PUnit.{u + 1}
              (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) := by
      haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) := by
        haveI : IsIso (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom) := by
          refine ⟨⟨CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom, ?_, ?_⟩⟩ <;>
            ext x <;> simp
        haveI : IsIso (Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) := by
          infer_instance
        infer_instance
      have hff3 : AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom))
            ((Spec (CommRingCat.of (Polynomial Γ(N.left, U.1)))).germToFunctionField ⊤
              ((Scheme.ΓSpecIso _).inv Polynomial.X)) =
          (Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)) := by
        have h := AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap
          (Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) ⊤
        have hcoord' := ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso _).inv Polynomial.X)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.Hom.preimage_top] at hcoord'
        have hnat : (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).appTop
              ((Scheme.ΓSpecIso _).inv Polynomial.X) =
            (Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit) := by
          have hnat0 : ((Scheme.ΓSpecIso _).inv ≫
                (Spec.map (CommRingCat.ofHom
                  (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).appTop)
                Polynomial.X =
              (CommRingCat.ofHom
                (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom ≫
                (Scheme.ΓSpecIso _).inv) Polynomial.X := by
            rw [Scheme.ΓSpecIso_inv_naturality]
          simp only [CommRingCat.hom_comp, Function.comp_apply, RingHom.comp_apply,
            CommRingCat.hom_ofHom] at hnat0
          have hψX : (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom
              Polynomial.X = MvPolynomial.X PUnit.unit := by
            have hsymm : (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm
                Polynomial.X = MvPolynomial.X PUnit.unit := by
              apply (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).injective
              simp
            exact hsymm
          rw [hψX] at hnat0
          exact hnat0
        exact hcoord'.trans (congrArg
          ((Spec (CommRingCat.of
            (MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)))).germToFunctionField ⊤) hnat)
      rw [← hff3]
      exact TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap _ _ _
    have step4 := Stacks.Chow.ord_lineCoordinate (CommRingCat.of Γ(N.left, U.1))
      ((Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
        ((AffineSpace.SpecIso PUnit.{u + 1}
          (CommRingCat.of Γ(N.left, U.1))).hom.base yW))
    have hpt : ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
          ((AffineSpace.SpecIso PUnit.{u + 1}
            (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) =
        Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1))
          (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1)))) ↔
        y = z.base (genericPoint ↥N.left) := by
      have hgeniso : ∀ {X Y : Scheme.{u}} [IrreducibleSpace ↥X] [IrreducibleSpace ↥Y]
          (e : X ≅ Y), e.inv.base (genericPoint ↥Y) = genericPoint ↥X := by
        intro X Y _ _ e
        exact genericPoint_eq_of_isOpenImmersion e.inv
      let μ : Spec (CommRingCat.of (Polynomial Γ(N.left, U.1))) ⟶
          𝔸(PUnit.{u + 1}; N.left) :=
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom) ≫
          (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).inv ≫
          AffineSpace.map PUnit.{u + 1} U.2.fromSpec
      have hyμ : μ.base ((Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
            ((AffineSpace.SpecIso PUnit.{u + 1}
              (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) = y := by
        have hcompμ : (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)) ≫
            (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)) = 𝟙 _ := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hring : (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom.comp
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom =
              RingHom.id _ :=
            RingHom.ext fun x =>
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm_apply_apply x
          rw [hring, CommRingCat.ofHom_id, Spec.map_id]
        have hstep : (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)).base
              ((Spec.map (CommRingCat.ofHom
                (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
                ((AffineSpace.SpecIso PUnit.{u + 1}
                  (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) =
            (AffineSpace.SpecIso PUnit.{u + 1}
              (CommRingCat.of Γ(N.left, U.1))).hom.base yW := by
          show (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom))
              ((Spec.map (CommRingCat.ofHom
                (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom))
                ((AffineSpace.SpecIso PUnit.{u + 1}
                  (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) =
            (AffineSpace.SpecIso PUnit.{u + 1}
              (CommRingCat.of Γ(N.left, U.1))).hom.base yW
          rw [← Scheme.Hom.comp_apply, hcompμ]
          rfl
        calc μ.base ((Spec.map (CommRingCat.ofHom
                (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
                ((AffineSpace.SpecIso PUnit.{u + 1}
                  (CommRingCat.of Γ(N.left, U.1))).hom.base yW))
            = (AffineSpace.map PUnit.{u + 1} U.2.fromSpec).base
                ((AffineSpace.SpecIso PUnit.{u + 1}
                  (CommRingCat.of Γ(N.left, U.1))).inv.base
                  ((Spec.map (CommRingCat.ofHom
                    (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)).base
                    ((Spec.map (CommRingCat.ofHom
                      (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom)).base
                      ((AffineSpace.SpecIso PUnit.{u + 1}
                        (CommRingCat.of Γ(N.left, U.1))).hom.base yW)))) := by
              simp [μ, Scheme.Hom.comp_base]
          _ = (AffineSpace.map PUnit.{u + 1} U.2.fromSpec).base
                ((AffineSpace.SpecIso PUnit.{u + 1}
                  (CommRingCat.of Γ(N.left, U.1))).inv.base
                  ((AffineSpace.SpecIso PUnit.{u + 1}
                    (CommRingCat.of Γ(N.left, U.1))).hom.base yW)) := by
              rw [hstep]
          _ = (AffineSpace.map PUnit.{u + 1} U.2.fromSpec).base yW := by
              congr 1
              show ((AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).hom ≫
                (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of Γ(N.left, U.1))).inv) yW = yW
              rw [Iso.hom_inv_id]
              rfl
          _ = y := hyW
      have hline0 : (Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1))).appTop
            ((Scheme.ΓSpecIso _).inv Polynomial.X) = 0 := by
        have hX0 : ((Scheme.ΓSpecIso _).inv ≫
              (Spec.map (CommRingCat.ofHom
                (Polynomial.evalRingHom (0 : Γ(N.left, U.1))))).appTop) Polynomial.X =
            (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Γ(N.left, U.1))) ≫
              (Scheme.ΓSpecIso _).inv) Polynomial.X := by
          rw [Scheme.ΓSpecIso_inv_naturality]
        simp only [CommRingCat.hom_comp, Function.comp_apply, RingHom.comp_apply,
          CommRingCat.hom_ofHom, map_zero] at hX0
        rw [show (Polynomial.evalRingHom (0 : Γ(N.left, U.1))) Polynomial.X = 0 from by simp] at hX0
        simpa using hX0
      have hnatψ : (Spec.map (CommRingCat.ofHom
            (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)).appTop
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X PUnit.unit)) =
          (Scheme.ΓSpecIso _).inv Polynomial.X := by
        have hnat0 : ((Scheme.ΓSpecIso _).inv ≫
              (Spec.map (CommRingCat.ofHom
                (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)).appTop)
              (MvPolynomial.X PUnit.unit) =
            (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom ≫
              (Scheme.ΓSpecIso _).inv) (MvPolynomial.X PUnit.unit) := by
          rw [Scheme.ΓSpecIso_inv_naturality]
        simp only [CommRingCat.hom_comp, Function.comp_apply, RingHom.comp_apply,
          CommRingCat.hom_ofHom] at hnat0
        rw [show (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom
            (MvPolynomial.X PUnit.unit) = Polynomial.X from by
            exact (by simp : (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1})
              (MvPolynomial.X PUnit.unit) = Polynomial.X)] at hnat0
        exact hnat0
      have hμ : Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1)) ≫ μ =
          U.2.fromSpec ≫ z := by
        apply AffineSpace.hom_ext
        · have hcomp : (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom.comp
              (MvPolynomial.C : Γ(N.left, U.1) →+* MvPolynomial PUnit.{u + 1} Γ(N.left, U.1)) =
              (Polynomial.C : Γ(N.left, U.1) →+* Polynomial Γ(N.left, U.1)) :=
            RingHom.ext fun a => by
              show (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1})
                  (MvPolynomial.C a) = Polynomial.C a
              exact AlgEquiv.commutes _ a
          have heval : (Polynomial.evalRingHom (0 : Γ(N.left, U.1))).comp Polynomial.C =
              RingHom.id _ := by
            ext a
            simp
          simp only [μ, Stacks.Chow.lineZero, Category.assoc, AffineSpace.map_over,
            AffineSpace.SpecIso_inv_over_assoc, ← Spec.map_comp_assoc,
            ← CommRingCat.ofHom_comp, RingHom.comp_assoc, hcomp, heval, CommRingCat.ofHom_id,
            Spec.map_id, Category.id_comp]
          have hzπ' : z ≫ 𝔸(PUnit.{u + 1}; N.left) ↘ N.left = 𝟙 N.left := hzπ
          rw [hzπ', Category.comp_id]
        · intro i
          simp only [μ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
            RingHom.comp_apply, AffineSpace.map_appTop_coord,
            AffineSpace.SpecIso_inv_appTop_coord, hnatψ, hline0, z,
            AffineSpace.homOfVector_appTop_coord, map_zero]
      have hμpt : μ.base (Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1))
            (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1))))) =
          z.base (genericPoint ↥N.left) := by
        calc μ.base (Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1))
              (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1))))) =
            ((Stacks.Chow.lineZero (CommRingCat.of Γ(N.left, U.1))) ≫ μ).base
              (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1)))) := by
              rfl
          _ = (U.2.fromSpec ≫ z).base
              (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1)))) := by
              rw [hμ]
          _ = z.base (U.2.fromSpec.base
              (genericPoint ↥(Spec (CommRingCat.of Γ(N.left, U.1))))) := by
              rfl
          _ = z.base (genericPoint ↥N.left) := by
              congr 1
              rw [← U.2.isoSpec_inv_ι]
              exact genericPoint_eq_of_isOpenImmersion _
      constructor
      · intro hzz
        rw [← hyμ, hzz]
        exact hμpt
      · intro hy
        haveI : IsOpenImmersion μ := by
          haveI : IsIso (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom) := by
            refine ⟨⟨CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).symm.toRingHom, ?_, ?_⟩⟩ <;>
              ext x <;> simp
          haveI : IsIso (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)) := by
            infer_instance
          haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
              (MvPolynomial.uniqueAlgEquiv Γ(N.left, U.1) PUnit.{u + 1}).toRingHom)) := by
            infer_instance
          infer_instance
        apply Scheme.Hom.injective μ
        rw [hyμ, hy, hμpt]
    rw [step1, step2, step3, step4]
    by_cases hy : y = z.base (genericPoint ↥N.left)
    · rw [if_pos hy, if_pos (hpt.mpr hy)]
    · rw [if_neg hy, if_neg (fun h => hy (hpt.mp h))]
  · apply le_antisymm
    · refine closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _)) ?_
      exact (AlgebraicGeometry.IsClosedImmersion.iff_isPreimmersion.mp hz).2
    · rintro w ⟨x, rfl⟩
      have hmem : x ∈ closure ({genericPoint ↥N.left} : Set ↥N.left) := by
        rw [genericPoint_closure]
        exact Set.mem_univ x
      have hcont : Continuous z.base := z.continuous
      have himg : z.base '' closure ({genericPoint ↥N.left} : Set ↥N.left) ⊆
          closure (z.base '' {genericPoint ↥N.left}) :=
        hcont.continuousOn.image_closure
      have hximg : z.base x ∈ z.base '' closure ({genericPoint ↥N.left} : Set ↥N.left) :=
        ⟨x, hmem, rfl⟩
      have := himg hximg
      simpa using this

open Classical in
/-- Step of `below_rank_translation_map`: the product of a separated finite-type normal
integral scheme of dimension `m` with the affine line is normal integral of dimension
`m + 1`, and the coordinate of the affine line has a simple zero at the generic point of
the zero section. -/
@[blueprint "below_rank_translation_scheme"]
theorem belowRankTranslationScheme
    {K : Type u} [Field K] (N : Over (Spec (CommRingCat.of K)))
    (hNint : AlgebraicGeometry.IsIntegral N.left) (hNnorm : IsNormalScheme N.left)
    (hNsep : IsSeparated N.hom) (hNlft : LocallyOfFiniteType N.hom)
    (hNqc : QuasiCompact N.hom)
    (m : ℤ) (hm : 0 ≤ m)
    (hNdim : topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞)) :
    ∃ (T : Over (Spec (CommRingCat.of K)))
      (hi : AlgebraicGeometry.IsIntegral T.left) (hn : IsNormalScheme T.left)
      (hs : IsSeparated T.hom) (hl : LocallyOfFiniteType T.hom)
      (hq : QuasiCompact T.hom) (hnoeth : IsLocallyNoetherian T.left),
      letI : AlgebraicGeometry.IsIntegral T.left := hi
      letI : IsLocallyNoetherian T.left := hnoeth
      ∃ (z : N.left ⟶ T.left) (η : T.left) (t : T.left.functionFieldˣ),
        AlgebraicGeometry.IsClosedImmersion z ∧ z ≫ T.hom = N.hom ∧
        topologicalKrullDim T.left =
          (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
        (∀ y : T.left, TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y =
          if y = η then 1 else 0) ∧
        closure {η} = Set.range z := by
  obtain ⟨hi, hn, hs, hl, hq, hnoeth, η, t, hz, hzOver, hdim, hdiv, hη⟩ :=
    belowRankTranslationScheme_explicit N hNint hNnorm hNsep hNlft hNqc m hm hNdim
  exact ⟨Over.mk ((𝔸(PUnit.{u + 1}; N.left) ↘ N.left) ≫ N.hom), hi, hn, hs, hl, hq, hnoeth,
    AffineSpace.homOfVector (𝟙 N.left) (fun _ => 0), η, t, hz, hzOver, hdim, hdiv, hη⟩

end HodgeAtoms.Stack
