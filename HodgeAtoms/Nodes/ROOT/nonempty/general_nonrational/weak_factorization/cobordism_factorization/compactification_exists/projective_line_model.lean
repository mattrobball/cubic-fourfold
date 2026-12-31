module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_model_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_model_charts

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A point with coordinate zero in either chart of the projective line is fixed by the
Laurent scaling family. -/
theorem scaling_lift_zero_point (R : Type u) [CommRing R] {Z : Scheme.{u}}
    (φ : R →+* Γ(Z, ⊤)) (i : Fin 2) (p : Z ⟶ projectiveLine R)
    (hp : p = Z.toSpecΓ ≫ polynomialPoint R φ i 0) (g : Z ⟶ scalingBase R)
    (h : p ≫ (projectiveLine R ↘ Spec (.of R)) = g ≫ scalingToBase R) :
    pullback.lift p g h ≫ scaling R = p := by
  let : Algebra R Γ(Z, ⊤) := φ.toAlgebra
  have hbase : p ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) := by
    rw [hp, Category.assoc, polynomialPoint_over]
  have hT : IsUnit ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
      (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T (R := R) 1).map _
  obtain ⟨t, ht⟩ := hT.map g.appTop.hom
  obtain ⟨q, hq, hqs, e⟩ := exists_scaling_lift_eq_scalingBy R p hbase g h t ht
  have hq' : q = Z.toSpecΓ ≫ polynomialPoint Γ(Z, ⊤) (RingHom.id Γ(Z, ⊤)) i 0 := by
    apply (isPullback_baseChangeProjection R Γ(Z, ⊤)).hom_ext
    · rw [hq, hp, Category.assoc, polynomialPoint_comp_baseChangeProjection, RingHom.id_comp]
      rfl
    · rw [hqs, Category.assoc, polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]
      exact (Category.comp_id _).symm
  rw [e, ← hq, hq', Category.assoc, Category.assoc,
    scalingBy_fixes_polynomialPoint_zero_assoc]

/-- A scheme covered by two open immersions from integral schemes whose images meet is
integral. -/
theorem isIntegral_of_two_charts {P A : Scheme.{u}} [IsIntegral A] (j₀ j₁ : A ⟶ P)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (hcover : Set.range j₀ ∪ Set.range j₁ = Set.univ)
    (hmeet : (Set.range j₀ ∩ Set.range j₁).Nonempty) : IsIntegral P := by
  have hopen : ∀ (j : A ⟶ P) [IsOpenImmersion j], IsOpen (Set.range j) :=
    fun j _ => j.isOpenEmbedding.isOpen_range
  have hirr : ∀ (j : A ⟶ P), IsPreirreducible (Set.range j) := by
    intro j
    rw [← Set.image_univ]
    exact (PreirreducibleSpace.isPreirreducible_univ (X := A)).image _
      j.continuous.continuousOn
  have h0 : Set.range j₀ ⊆ closure (Set.range j₀ ∩ Set.range j₁) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen (hirr j₀) (hopen j₁) hmeet
  have h1 : Set.range j₁ ⊆ closure (Set.range j₀ ∩ Set.range j₁) := by
    rw [Set.inter_comm]
    exact subset_closure_inter_of_isPreirreducible_of_isOpen (hirr j₁) (hopen j₀)
      (by rwa [Set.inter_comm])
  have huniv : closure (Set.range j₀ ∩ Set.range j₁) = Set.univ :=
    Set.univ_subset_iff.mp (hcover ▸ Set.union_subset h0 h1)
  have hI : IsIrreducible (Set.range j₀ ∩ Set.range j₁) :=
    ⟨hmeet, (hirr j₀).open_subset ((hopen j₀).inter (hopen j₁)) Set.inter_subset_left⟩
  have : IrreducibleSpace P := by
    have h := hI.closure
    rw [huniv] at h
    have : PreirreducibleSpace P := ⟨h.2⟩
    exact ⟨⟨h.1.choose⟩⟩
  have hstalk : ∀ x : P, _root_.IsReduced (P.presheaf.stalk x) := by
    intro x
    have hx : x ∈ Set.range j₀ ∪ Set.range j₁ := by
      rw [hcover]
      trivial
    have key : ∀ (j : A ⟶ P) [IsOpenImmersion j], x ∈ Set.range j →
        _root_.IsReduced (P.presheaf.stalk x) := by
      rintro j _ ⟨a, rfl⟩
      exact isReduced_of_injective (j.stalkMap a).hom
        (ConcreteCategory.bijective_of_isIso (j.stalkMap a)).1
    rcases hx with hx | hx
    · exact key j₀ hx
    · exact key j₁ hx
  have : AlgebraicGeometry.IsReduced P := isReduced_of_isReduced_stalk P
  exact isIntegral_of_irreducibleSpace_of_isReduced P

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The projective line over `Y` with its scaling action, the two charts by the affine line,
and the zero sections of the two charts. The first chart is equivariant for the given scaling
action on the affine line over `Y`. -/
theorem exists_projectiveLine_model {Y : Scheme.{0}} (y : Y ⟶ 𝐒)
    (actA : ModObj 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y)))
    (hcoord : letI := actA;
      (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left.appTop
          (AffineSpace.coord Y PUnit.unit) =
        (fst 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left.appTop
            (AffineSpace.coord Y PUnit.unit))
    (hover : letI := actA;
      (γ[𝐆, (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))]).left ≫ (AffineSpace PUnit Y ↘ Y) =
        (snd 𝐆 (Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y))).left ≫
          (AffineSpace PUnit Y ↘ Y)) :
    ∃ (P : Scheme.{0}) (r : P ⟶ Y) (act : ModObj 𝐆 (Over.mk (r ≫ y)))
      (j0 j1 : AffineSpace PUnit Y ⟶ P) (s0 s1 : Y ⟶ P),
      IsProper r ∧ Smooth r ∧ (IsIntegral Y → IsIntegral P) ∧
      IsOpenImmersion j0 ∧ IsOpenImmersion j1 ∧
      j0 ≫ r = AffineSpace PUnit Y ↘ Y ∧ j1 ≫ r = AffineSpace PUnit Y ↘ Y ∧
      IsClosedImmersion s0 ∧ IsClosedImmersion s1 ∧
      s0 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0 ∧
      s1 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j1 ∧
      Set.range j0 = (Set.range s1)ᶜ ∧ Set.range j1 = (Set.range s0)ᶜ ∧
      (letI := act;
        (γ[𝐆, Over.mk (r ≫ y)]).left ≫ r = (snd 𝐆 (Over.mk (r ≫ y))).left ≫ r) ∧
      (∀ J : Over.mk ((AffineSpace PUnit Y ↘ Y) ≫ y) ⟶ Over.mk (r ≫ y), J.left = j0 →
        letI := actA; letI := act; IsModHom 𝐆 J) ∧
      (∀ S : Over.mk y ⟶ Over.mk (r ≫ y), S.left = s0 ∨ S.left = s1 →
        letI := act; (𝐆 ◁ S) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ S) ∧
      (∀ (Z : Scheme.{0}) (a b : Z ⟶ AffineSpace PUnit Y), a ≫ j0 = b ≫ j1 →
        a.appTop (AffineSpace.coord Y PUnit.unit) *
          b.appTop (AffineSpace.coord Y PUnit.unit) = 1) ∧
      (∀ (Z : Scheme.{0}) (a : Z ⟶ AffineSpace PUnit Y),
        IsUnit (a.appTop (AffineSpace.coord Y PUnit.unit)) →
          ∃ b : Z ⟶ AffineSpace PUnit Y, b ≫ j1 = a ≫ j0) := by
  revert hcoord hover
  revert actA
  set A : Scheme.{0} := AffineSpace PUnit Y with hA
  set v : A ⟶ Y := AffineSpace PUnit Y ↘ Y with hv
  set c : Γ(A, ⊤) := AffineSpace.coord Y PUnit.unit with hc
  intro actA hcoord hover
  set str : projectiveLine K ⟶ 𝐒 := projectiveLine K ↘ 𝐒 with hstr
  set p : pullback str y ⟶ projectiveLine K := pullback.fst str y with hpdef
  set r : pullback str y ⟶ Y := pullback.snd str y with hrdef
  have hpr : p ≫ str = r ≫ y := pullback.condition
  have : IsProper str := by
    rw [hstr]
    infer_instance
  have : SmoothOfRelativeDimension 1 str := by
    rw [hstr]
    infer_instance
  have : Smooth str := SmoothOfRelativeDimension.smooth 1 str
  have hrP : IsProper r := by
    rw [hrdef]
    infer_instance
  have hrS : Smooth r := by
    rw [hrdef]
    infer_instance
  obtain ⟨e, act, he, heτ, hact⟩ := exists_scalingAction_projectiveLine (K := K) y
  obtain ⟨j0, hj0, hj0r, hj0range, hj0p⟩ := exists_affineLine_chart K y 1
  obtain ⟨j1, hj1, hj1r, hj1range, hj1p⟩ := exists_affineLine_chart K y 0
  obtain ⟨φ, hφ⟩ : ∃ φ : K →+* Γ(A, ⊤), A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = v ≫ y :=
    ⟨_, (eq_toSpecΓ_comp_specMap_appTop (v ≫ y)).symm⟩
  have h0p : j0 ≫ p = A.toSpecΓ ≫ polynomialPoint K φ 1 c := hj0p φ hφ
  have h1p : j1 ≫ p = A.toSpecΓ ≫ polynomialPoint K φ 0 c := hj1p φ hφ
  have h0r : j0 ≫ r = v := hj0r
  have h1r : j1 ≫ r = v := hj1r
  -- structure maps of points of the affine line
  have hstrpt : ∀ {Z : Scheme.{0}} (a b : Z ⟶ A), a ≫ v = b ≫ v →
      a.appTop.hom.comp φ = b.appTop.hom.comp φ := by
    intro Z a b hab
    have key : ∀ d : Z ⟶ A, Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (d.appTop.hom.comp φ)) =
        d ≫ v ≫ y := by
      intro d
      rw [← hφ, ← Category.assoc d, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
      rfl
    exact congrArg CommRingCat.Hom.hom (ringHom_eq_of_toSpecΓ_comp_specMap
      (CommRingCat.ofHom (a.appTop.hom.comp φ)) (CommRingCat.ofHom (b.appTop.hom.comp φ))
      (by rw [key, key, ← Category.assoc, hab, Category.assoc]))
  have hpt : ∀ {Z : Scheme.{0}} (a : Z ⟶ A) (i : Fin 2) (j : A ⟶ pullback str y),
      j ≫ p = A.toSpecΓ ≫ polynomialPoint K φ i c →
      (a ≫ j) ≫ p = Z.toSpecΓ ≫ polynomialPoint K (a.appTop.hom.comp φ) i (a.appTop c) := by
    intro Z a i j hj
    rw [Category.assoc, hj, comp_toSpecΓ_polynomialPoint]
  -- the zero sections
  have hz : ∀ i : Fin 2, polynomialPoint K (RingHom.id K) i 0 ≫ str = 𝟙 _ := by
    intro i
    rw [hstr, polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]
  have hsc : ∀ i : Fin 2, (y ≫ polynomialPoint K (RingHom.id K) i 0) ≫ str = 𝟙 Y ≫ y := by
    intro i
    rw [Category.assoc, hz, Category.comp_id, Category.id_comp]
  let s : Fin 2 → (Y ⟶ pullback str y) := fun i =>
    pullback.lift (y ≫ polynomialPoint K (RingHom.id K) i 0) (𝟙 Y) (hsc i)
  have hsp : ∀ i, s i ≫ p = y ≫ polynomialPoint K (RingHom.id K) i 0 :=
    fun i => pullback.lift_fst _ _ _
  have hsr : ∀ i, s i ≫ r = 𝟙 Y := fun i => pullback.lift_snd _ _ _
  have hscl : ∀ i, IsClosedImmersion (s i) := fun i =>
    (s i).isClosedImmersion_of_comp_eq_id (hsr i)
  have hsrange : ∀ i, Set.range (s i) =
      p ⁻¹' Set.range (polynomialPoint K (RingHom.id K) i 0) := by
    intro i
    have houter : IsPullback (s i ≫ r) y y (polynomialPoint K (RingHom.id K) i 0 ≫ str) := by
      rw [hsr, hz]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    have hsq : IsPullback (s i) y p (polynomialPoint K (RingHom.id K) i 0) :=
      IsPullback.of_right houter (hsp i) (IsPullback.of_hasPullback str y).flip
    have hseq : s i = hsq.isoPullback.hom ≫
        pullback.fst p (polynomialPoint K (RingHom.id K) i 0) :=
      hsq.isoPullback_hom_fst.symm
    rw [← Scheme.Pullback.range_fst]
    conv_lhs => rw [hseq]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨hsq.isoPullback.hom a, by rw [Scheme.Hom.comp_apply]⟩
    · rintro ⟨b, rfl⟩
      refine ⟨hsq.isoPullback.inv b, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
  have hsj : ∀ (i : Fin 2) (j : A ⟶ pullback str y), j ≫ r = v →
      j ≫ p = A.toSpecΓ ≫ polynomialPoint K φ i c →
      s i = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j := by
    intro i j hjr hjp
    set o : Y ⟶ A := AffineSpace.homOfVector (𝟙 Y) 0 with ho
    have hov : o ≫ v = 𝟙 Y := AffineSpace.homOfVector_over _ _
    have hoc : o.appTop c = 0 := AffineSpace.homOfVector_appTop_coord _ _ _
    apply pullback.hom_ext
    · show s i ≫ p = (o ≫ j) ≫ p
      rw [hpt o i j hjp, hoc, hsp]
      have hy : y = Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (o.appTop.hom.comp φ)) := by
        have h : o ≫ v ≫ y = y := by rw [← Category.assoc, hov, Category.id_comp]
        conv_lhs => rw [← h, ← hφ, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
          ← Spec.map_comp]
        rfl
      conv_lhs => rw [hy]
      rw [Category.assoc, SpecMap_polynomialPoint, RingHom.comp_id, map_zero]
    · show s i ≫ r = (o ≫ j) ≫ r
      rw [hsr, Category.assoc, hjr, hov]
  have hz1 : Set.range (polynomialPoint K (RingHom.id K) 1 0) =
      (Set.range (polynomialChartι K 0))ᶜ := range_polynomialPoint_zero K (by decide)
  have hz0 : Set.range (polynomialPoint K (RingHom.id K) 0 0) =
      (Set.range (polynomialChartι K 1))ᶜ := range_polynomialPoint_zero K (by decide)
  have hrange0 : Set.range j0 = (Set.range (s 0))ᶜ := by
    rw [hj0range, hsrange, hz0, Set.preimage_compl, compl_compl]
  have hrange1 : Set.range j1 = (Set.range (s 1))ᶜ := by
    rw [hj1range, hsrange, hz1, Set.preimage_compl, compl_compl]
  -- overlap and converse
  have hoverlap : ∀ (Z : Scheme.{0}) (a b : Z ⟶ A), a ≫ j0 = b ≫ j1 →
      a.appTop c * b.appTop c = 1 := by
    intro Z a b hab
    have hv' : a ≫ v = b ≫ v := by
      rw [← h0r, ← Category.assoc, hab, Category.assoc, h1r, h0r]
    have h := congrArg (fun k => k ≫ p) hab
    rw [hpt a 1 j0 h0p, hpt b 0 j1 h1p, ← hstrpt a b hv'] at h
    exact mul_eq_one_of_toSpecΓ_polynomialPoint_eq K _ (by decide) _ _ h
  have hconv : ∀ (Z : Scheme.{0}) (a : Z ⟶ A), IsUnit (a.appTop c) →
      ∃ b : Z ⟶ A, b ≫ j1 = a ≫ j0 := by
    intro Z a hu
    obtain ⟨u, hu⟩ := hu
    set b : Z ⟶ A := AffineSpace.homOfVector (a ≫ v) (fun _ => ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)))
      with hb
    have hbv : b ≫ v = a ≫ v := AffineSpace.homOfVector_over _ _
    have hbc : b.appTop c = ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    refine ⟨b, ?_⟩
    apply pullback.hom_ext
    · show (b ≫ j1) ≫ p = (a ≫ j0) ≫ p
      rw [hpt b 0 j1 h1p, hpt a 1 j0 h0p, hbc, hstrpt b a hbv]
      congr 1
      exact (polynomialPoint_rev_of_mul_eq_one K (a.appTop.hom.comp φ) 1
        (a := a.appTop c) (b := ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)))
        (by rw [← hu, Units.mul_inv])).symm
    · show (b ≫ j1) ≫ r = (a ≫ j0) ≫ r
      rw [Category.assoc, Category.assoc, h1r, h0r, hbv]
  -- integrality
  have hint : IsIntegral Y → IsIntegral (pullback str y) := by
    intro hY
    have : IsIntegral A := by
      rw [hA]
      infer_instance
    refine isIntegral_of_two_charts j0 j1 ?_ ?_
    · rw [hj0range, hj1range, ← Set.preimage_union, Set.union_comm,
        range_polynomialChartι_union_range_polynomialChartι, Set.preimage_univ]
    · obtain ⟨y0⟩ : Nonempty Y := inferInstance
      set o : Y ⟶ A := AffineSpace.homOfVector (𝟙 Y) 1 with ho
      have hoc : IsUnit (o.appTop c) := by
        rw [ho, hc, AffineSpace.homOfVector_appTop_coord]
        exact isUnit_one
      obtain ⟨b, hb⟩ := hconv Y o hoc
      refine ⟨(o ≫ j0) y0, ⟨o y0, (Scheme.Hom.comp_apply _ _ _).symm⟩, ⟨b y0, ?_⟩⟩
      rw [← hb, Scheme.Hom.comp_apply]
  -- the action
  have hover' : letI := act;
      (γ[𝐆, Over.mk (r ≫ y)]).left ≫ r = (snd 𝐆 (Over.mk (r ≫ y))).left ≫ r := by
    let := act
    have h := (hact _ (fst 𝐆 (Over.mk (r ≫ y))) (snd 𝐆 (Over.mk (r ≫ y)))).1
    rwa [CategoryTheory.Hom.smul_def, lift_fst_snd, Category.id_comp] at h
  have hfixed : ∀ (i : Fin 2) (S : Over.mk y ⟶ Over.mk (r ≫ y)), S.left = s i →
      letI := act; (𝐆 ◁ S) ≫ γ[𝐆, Over.mk (r ≫ y)] = snd 𝐆 (Over.mk y) ≫ S := by
    intro i S hS
    let := act
    set a : 𝐆 ⊗ Over.mk y ⟶ 𝐆 := fst 𝐆 (Over.mk y) with ha
    set x : 𝐆 ⊗ Over.mk y ⟶ Over.mk (r ≫ y) := snd 𝐆 (Over.mk y) ≫ S with hx
    have hwhisk : (𝐆 ◁ S) ≫ γ[𝐆, Over.mk (r ≫ y)] = a • x := by
      rw [CategoryTheory.Hom.smul_def]
      congr 1
    rw [hwhisk]
    have hxl : x.left = (snd 𝐆 (Over.mk y)).left ≫ s i := by
      rw [hx, Over.comp_left, hS]
    have hsy : (snd 𝐆 (Over.mk y)).left ≫ y = (𝐆 ⊗ Over.mk y).hom := Over.w (snd 𝐆 (Over.mk y))
    obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* Γ(Y, ⊤), Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) = y :=
      ⟨_, (eq_toSpecΓ_comp_specMap_appTop y).symm⟩
    have hyz : y ≫ polynomialPoint K (RingHom.id K) i 0 =
        Y.toSpecΓ ≫ polynomialPoint K ψ i 0 := by
      conv_lhs => rw [← hψ]
      rw [Category.assoc, SpecMap_polynomialPoint, RingHom.comp_id, map_zero]
    have hxp : x.left ≫ p = (𝐆 ⊗ Over.mk y).left.toSpecΓ ≫
        polynomialPoint K ((snd 𝐆 (Over.mk y)).left.appTop.hom.comp ψ) i 0 := by
      rw [hxl, Category.assoc, hsp, hyz]
      refine (comp_toSpecΓ_polynomialPoint K (snd 𝐆 (Over.mk y)).left ψ i 0).trans ?_
      rw [map_zero]
    have hbase : (x.left ≫ p) ≫ str = (a.left ≫ e) ≫ scalingToBase K := by
      rw [Category.assoc, hpr, Category.assoc, he]
      exact (Over.w x).trans (Over.w a).symm
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · show (a • x).left ≫ p = x.left ≫ p
      rw [(hact _ a x).2 hbase]
      exact scaling_lift_zero_point K _ i _ hxp _ _
    · show (a • x).left ≫ r = x.left ≫ r
      exact (hact _ a x).1
  have hequiv : ∀ J : Over.mk (v ≫ y) ⟶ Over.mk (r ≫ y), J.left = j0 →
      letI := actA; letI := act; IsModHom 𝐆 J := by
    intro J hJ
    let := actA
    let := act
    refine ⟨?_⟩
    set a : 𝐆 ⊗ Over.mk (v ≫ y) ⟶ 𝐆 := fst 𝐆 (Over.mk (v ≫ y)) with ha
    set x : 𝐆 ⊗ Over.mk (v ≫ y) ⟶ Over.mk (v ≫ y) := snd 𝐆 (Over.mk (v ≫ y)) with hx
    have hwhisk : (𝐆 ◁ J) ≫ γ[𝐆, Over.mk (r ≫ y)] = a • (x ≫ J) := by
      rw [CategoryTheory.Hom.smul_def]
      congr 1
    change γ[𝐆, Over.mk (v ≫ y)] ≫ J = (𝐆 ◁ J) ≫ γ[𝐆, Over.mk (r ≫ y)]
    rw [hwhisk]
    set m : (𝐆 ⊗ Over.mk (v ≫ y)).left ⟶ A := (γ[𝐆, Over.mk (v ≫ y)]).left with hm
    set xl : (𝐆 ⊗ Over.mk (v ≫ y)).left ⟶ A := x.left with hxl
    have hmv : m ≫ v = xl ≫ v := hover
    have hmc : m.appTop c = a.left.appTop
        (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) * xl.appTop c := hcoord
    have hxJ : (x ≫ J).left = xl ≫ j0 := by
      rw [Over.comp_left, hJ]
    have hbase : ((x ≫ J).left ≫ p) ≫ str = (a.left ≫ e) ≫ scalingToBase K := by
      rw [Category.assoc, hpr, Category.assoc, he]
      exact (Over.w (x ≫ J)).trans (Over.w a).symm
    have hxp : (x ≫ J).left ≫ p = (𝐆 ⊗ Over.mk (v ≫ y)).left.toSpecΓ ≫
        polynomialPoint K (xl.appTop.hom.comp φ) 1 (xl.appTop c) := by
      rw [hxJ]
      exact hpt xl 1 j0 h0p
    have key : ∀ (q : (𝐆 ⊗ Over.mk (v ≫ y)).left ⟶ projectiveLine K)
        (h : q ≫ str = (a.left ≫ e) ≫ scalingToBase K),
        q = (𝐆 ⊗ Over.mk (v ≫ y)).left.toSpecΓ ≫
          polynomialPoint K (xl.appTop.hom.comp φ) 1 (xl.appTop c) →
        pullback.lift q (a.left ≫ e) h ≫ scaling K =
          (𝐆 ⊗ Over.mk (v ≫ y)).left.toSpecΓ ≫
            polynomialPoint K (xl.appTop.hom.comp φ) 1
              ((a.left ≫ e).appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv
                (LaurentPolynomial.T 1)) * xl.appTop c) := by
      intro q h hq
      subst hq
      exact scaling_lift_polynomialPoint K _ _ _ h
    have hτ : (a.left ≫ e).appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv
          (LaurentPolynomial.T 1)) =
        a.left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
      rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply, heτ]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · show (γ[𝐆, Over.mk (v ≫ y)] ≫ J).left ≫ p = (a • (x ≫ J)).left ≫ p
      rw [(hact _ a (x ≫ J)).2 hbase, key _ hbase hxp, hτ, ← hmc, Over.comp_left, hJ,
        ← hm, ← hstrpt m xl hmv]
      exact hpt m 1 j0 h0p
    · show (γ[𝐆, Over.mk (v ≫ y)] ≫ J).left ≫ r = (a • (x ≫ J)).left ≫ r
      rw [(hact _ a (x ≫ J)).1, Over.comp_left, hJ, ← hm, hxJ, Category.assoc, Category.assoc,
        h0r, hmv]
  exact ⟨pullback str y, r, act, j0, j1, s 1, s 0, hrP, hrS, hint, hj0, hj1, h0r, h1r, hscl 1,
    hscl 0, hsj 1 j0 h0r h0p, hsj 0 j1 h1r h1p, hrange0, hrange1, hover', hequiv,
    fun S hS => hS.elim (hfixed 1 S) (hfixed 0 S), hoverlap, hconv⟩

end HodgeAtoms

end
