module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_representability_alg_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Algebra.SymmetricAlgebra.Away
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.translation_left_of_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.mem_range_occurring

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Fiber image criterion: a `K`-rational point of the affine projective bundle
of `V` represented by a nonzero functional `φ` satisfying
`φ.comp (j.comp f) = φ` factors through the projective-bundle map induced by
`f : V →ₗ[K] W`, from the rational point represented by `φ.comp j`. -/
private lemma affineProjective_map_factor_of_dual_comp_eq
    {K V W : Type u} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (j : W →ₗ[K] V)
    (hf : Submodule.span K (Set.range f) = ⊤)
    (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
      q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _})
    (φ : Module.Dual K V) (hφ : φ ≠ 0)
    (hqφ : (q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
      RingHom.ker (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
          (Polynomial.X : Polynomial K))).toRingHom)
    (hcomp : φ.comp (j.comp f) = φ) :
    ∃ qW : {qW : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K W //
        qW ≫ AlgebraicGeometry.affineProjectiveBundle.π K W = 𝟙 _},
      qW.1 ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf = q.1 := by
  obtain ⟨e, hclass, hnat⟩ :=
    exists_nativeProjective_rationalPoint_dualProjectivization_comparison K
  have hrep : e V q = Projectivization.mk K φ hφ := (hclass V q φ hφ).1.mpr hqφ
  have hψ : φ.comp j ≠ 0 := by
    intro h0
    apply hφ
    have h1 : (φ.comp j).comp f = 0 := by
      rw [h0]
      simp
    rw [LinearMap.comp_assoc, hcomp] at h1
    exact h1
  let qW : {qW : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K W //
      qW ≫ AlgebraicGeometry.affineProjectiveBundle.π K W = 𝟙 _} :=
    (e W).symm (Projectivization.mk K (φ.comp j) hψ)
  have hqW : e W qW = Projectivization.mk K (φ.comp j) hψ := by simp [qW]
  refine ⟨qW, ?_⟩
  have hnat' := hnat W V f hf qW.1 qW.2
  have hdual : f.dualMap (φ.comp j) = φ := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hcomp x
    simp only [LinearMap.comp_apply] at hx
    simp [LinearMap.dualMap_apply, hx]
  have hmap : Projectivization.map f.dualMap
        (LinearMap.dualMap_injective_iff.mpr <| by
          apply LinearMap.range_eq_top.mp
          apply le_antisymm
          · exact le_top
          · calc
              ⊤ = Submodule.span K (Set.range f) := hf.symm
              _ ≤ LinearMap.range f := Submodule.span_le.mpr <|
                Set.range_subset_iff.mpr fun v => LinearMap.mem_range_self f v)
        (e W ⟨qW.1, qW.2⟩) = Projectivization.mk K φ hφ := by
    have hqW' : e W ⟨qW.1, qW.2⟩ = Projectivization.mk K (φ.comp j) hψ := hqW
    rw [hqW', Projectivization.map_mk]
    simp only [hdual]
  have hsub : (⟨qW.1 ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf, by
        rw [Category.assoc, AlgebraicGeometry.affineProjectiveBundle.map_π]
        simpa [Category.assoc] using qW.2⟩ :
        {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _}) = q := by
    apply (e V).injective
    rw [hnat', hmap, hrep]
  exact congrArg Subtype.val hsub

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- For every compactified-cobordism datum `data`, every closed point `z` of the scheme-theoretic
fixed locus of its open cobordism `B` maps via the compactification open immersion and the given
equivariant closed immersion into `P_{X₂}(Sym E)` to a point in the image of a unique canonical
closed immersion `P_{X₂}(Sym E_b) ↪ P_{X₂}(Sym E)` for a character `b ∈ ℤ` of the `G_m` character
lattice. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points"]
theorem pureWeightFixedPoints
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
    let C := data.nativeCompactification
    letI := C.actionX₂
    letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
    letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let D : CharacterWeightDecomposition x₂ C.E C.linearization C.actionX₂_trivial :=
      CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let i : Z ⟶ Over.mk v := rep.choose_spec.choose
    let Eb : ℤ → X₂.Modules := fun b => (D.summand b).toSheafOfModules
    letI : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
      (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
        C.actionX₂_trivial D).choose
    letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    ∀ z : Z.left, IsClosed ({z} : Set Z.left) →
      ∃! b : ℤ,
        (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈ Set.range (emb b) := by
  intro C rep D Z i Eb emb
  letI : ModObj 𝐆 (Over.mk x₂) := C.actionX₂
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  have hleaf2 := characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E
    C.linearization C.actionX₂_trivial D
  have hqc : ∀ b : ℤ, (Eb b).IsQuasicoherent := hleaf2.choose
  letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqc
  haveI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) :=
    fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
  have hdisj : ∀ b c : ℤ, b ≠ c →
      Disjoint (Set.range ⇑(emb b)) (Set.range ⇑(emb c)) := hleaf2.choose_spec.2.2.2
  intro z hz
  haveI : IsClosedImmersion i.left := rep.choose_spec.choose_spec.1
  haveI : LocallyOfFiniteType (i.left ≫ v) := inferInstance
  set zs : 𝐒 ⟶ Z.left := pointOfClosedPoint (i.left ≫ v) z hz with hzsdef
  have hzs_apply : zs (IsLocalRing.closedPoint K) = z :=
    pointOfClosedPoint_apply (i.left ≫ v) z hz _
  have hzs_comp : zs ≫ (i.left ≫ v) = 𝟙 𝐒 := pointOfClosedPoint_comp _ _ _
  set zOver : 𝟙_ (Over 𝐒) ⟶ Z := Over.homMk zs (by
    show zs ≫ Z.hom = 𝟙 𝐒
    rw [← Over.w i]
    exact hzs_comp) with hzOverdef
  set fOver : 𝟙_ (Over 𝐒) ⟶ Over.mk v := zOver ≫ i with hfOverdef
  have hfOverfixed : (𝐆 ◁ fOver) ≫ ModObj.smul (M := 𝐆) (X := Over.mk v) =
      snd 𝐆 (𝟙_ (Over 𝐒)) ≫ fOver :=
    (rep.choose_spec.choose_spec.2 _ fOver).mpr ⟨zOver, rfl⟩
  set jOver : Over.mk v ⟶ Over.mk C.compactification.p :=
    Over.homMk C.compactification.j C.compactification.obj.ι_π with hjOverdef
  letI : ModObj 𝐆 (Over.mk C.compactification.p) := C.actionVbar
  have hjEq : (𝐆 ◁ jOver) ≫ ModObj.smul (M := 𝐆) (X := Over.mk C.compactification.p) =
      ModObj.smul (M := 𝐆) (X := Over.mk v) ≫ jOver := by
    haveI : IsModHom 𝐆 jOver := C.equivariant_compactification
    exact (IsModHom.smul_hom (f := jOver)).symm
  have heFixed : (𝐆 ◁ (fOver ≫ jOver)) ≫
      ModObj.smul (M := 𝐆) (X := Over.mk C.compactification.p) =
      snd 𝐆 (𝟙_ (Over 𝐒)) ≫ (fOver ≫ jOver) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hjEq, ← Category.assoc, hfOverfixed,
      Category.assoc]
  haveI : LocallyOfFiniteType C.compactification.p := by
    haveI := C.smoothVbar
    infer_instance
  set xiHat : closedPoints C.compactification.Xbar :=
    ClosedPointAction.closedPointEquiv C.compactification.p (fOver ≫ jOver) with hxiHatdef
  have hfOverleft : fOver.left (IsLocalRing.closedPoint K) = i.left z := by
    show i.left (zOver.left (IsLocalRing.closedPoint K)) = i.left z
    congr 1
  have hcomp : (fOver ≫ jOver).left (IsLocalRing.closedPoint K) =
      C.compactification.j (i.left z) := by
    show jOver.left (fOver.left (IsLocalRing.closedPoint K)) =
      C.compactification.j (i.left z)
    rw [hfOverleft]
    rfl
  have hxiHatval : xiHat.val = C.compactification.j (i.left z) := by
    rw [hxiHatdef, ClosedPointAction.closedPointEquiv_val]
    exact hcomp
  have hxiHatfixed : (letI := ClosedPointAction.action C.compactification.p
      xiHat ∈ MulAction.fixedPoints Kˣ (closedPoints C.compactification.Xbar)) := by
    intro u
    apply Subtype.ext
    rw [ClosedPointAction.translation_apply, hxiHatval]
    rw [← hcomp]
    exact translation_left_of_fixed (fOver ≫ jOver) heFixed u (IsLocalRing.closedPoint K)
  obtain ⟨b, hb⟩ := fixedPoint_occurringWeights_singleton v normal x₁ x₂ φ hφ B data xiHat hxiHatfixed
  have hpt : C.projectiveEmbedding.left xiHat.val =
      (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z := by
    rw [hxiHatval]
    simp [Scheme.Hom.comp_apply]
  have hconv : ∀ c : ℤ,
      (c ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
        ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z)) ↔
      c ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial
        (CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
          C.actionX₂_trivial) (C.projectiveEmbedding.left xiHat.val) := by
    intro c
    rw [hpt]
  have hbmem : b ∈ occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial D
      ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z) :=
    (hconv b).mpr (by rw [hb]; exact Set.mem_singleton b)
  have hbocc : ∀ c : ℤ, c ≠ b → c ∉ occurringCharacterWeights x₂ C.E C.linearization
      C.actionX₂_trivial D
      ((i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z) := by
    intro c hc hcmem
    have hcmem' := (hconv c).mp hcmem
    rw [hb] at hcmem'
    exact hc (Set.mem_singleton_iff.mp hcmem')
  have hmemrange : (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) z ∈
      Set.range (emb b) :=
    mem_range_projectiveBundleMap_of_occurring x₂ C.E C.linearization C.actionX₂_trivial D
      b hqc _ hbmem hbocc
  exact ⟨b, hmemrange, fun c hc => by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj c b hne) hc) hmemrange⟩

end

end HodgeAtoms
