module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Compactification.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A smooth complete compactification of a birational cobordism over an algebraically closed field `K` with disjoint fixed endpoint embeddings, an equivariant projective embedding into the projective bundle of a linearized coherent sheaf over X₂, and an invariant projective morphism to X₂ restricting to φ and the identity at the endpoints. (D. Abramovich, K. Karu, K. Matsuki, J. Włodarczyk, Torification and factorization of birational maps, arXiv:math/9904135v4, §2.) -/
@[blueprint "change.261c50457ad7f699e1ad0bef"]
structure CompactifiedCobordism
    {V : Scheme} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ) where
  compactification : TauCeti.Compactification v
  isIntegralVbar : AlgebraicGeometry.IsIntegral compactification.Xbar
  smoothVbar : Smooth compactification.p
  actionVbar : ModObj 𝐆 (Over.mk compactification.p)
  actionVbar_effective :
    letI := actionVbar
    ∀ u : Kˣ, (ClosedPointAction.translation compactification.p u).hom =
      𝟙 (Over.mk compactification.p) → u = 1
  denseRange_compactification : DenseRange compactification.j
  equivariant_compactification :
    letI := actionVbar
    IsModHom 𝐆 (Over.homMk (U := Over.mk v) (V := Over.mk compactification.p)
      compactification.j compactification.obj.ι_π)
  endpoint₁ : Over.mk x₁ ⟶ Over.mk compactification.p
  endpoint₂ : Over.mk x₂ ⟶ Over.mk compactification.p
  endpoint₁_closedImmersion : IsClosedImmersion endpoint₁.left
  endpoint₂_closedImmersion : IsClosedImmersion endpoint₂.left
  endpoints_disjoint : Disjoint (Set.range endpoint₁.left) (Set.range endpoint₂.left)
  endpoint₁_boundary : Disjoint (Set.range endpoint₁.left) (Set.range compactification.j)
  endpoint₂_boundary : Disjoint (Set.range endpoint₂.left) (Set.range compactification.j)
  compactification_complement :
    Set.range compactification.j = (Set.range endpoint₁.left ∪ Set.range endpoint₂.left)ᶜ
  endpoint₁_fixed :
    letI := actionVbar
    (𝐆 ◁ endpoint₁) ≫ ModObj.smul (M := 𝐆) (X := Over.mk compactification.p) =
      snd 𝐆 (Over.mk x₁) ≫ endpoint₁
  endpoint₂_fixed :
    letI := actionVbar
    (𝐆 ◁ endpoint₂) ≫ ModObj.smul (M := 𝐆) (X := Over.mk compactification.p) =
      snd 𝐆 (Over.mk x₂) ≫ endpoint₂
  sourceOpen_limit_endpoint₁ :
    let (j, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ∀ (x : closedPoints V) (hx : x.val ∈ B.sourceOpen),
      ∃ f : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶ Over.mk compactification.p,
        j false ≫ f =
          ClosedPointAction.orbit v x ≫
            Over.homMk (U := Over.mk v) (V := Over.mk compactification.p)
              compactification.j compactification.obj.ι_π ∧
        (zeroSection ≫ f).left (IsLocalRing.closedPoint K) =
          endpoint₁.left (B.kappa1.hom (B.piMinus.left ⟨x.val, hx⟩))
  targetOpen_limit_endpoint₂ :
    let (j, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ∀ (x : closedPoints V) (hx : x.val ∈ B.targetOpen),
      ∃ f : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒 ⟶ Over.mk compactification.p,
        j true ≫ f =
          ClosedPointAction.orbit v x ≫
            Over.homMk (U := Over.mk v) (V := Over.mk compactification.p)
              compactification.j compactification.obj.ι_π ∧
        (zeroSection ≫ f).left (IsLocalRing.closedPoint K) =
          endpoint₂.left (B.kappa2.hom (B.piPlus.left ⟨x.val, hx⟩))
  actionX₂ : ModObj 𝐆 (Over.mk x₂)
  actionX₂_trivial :
    letI := actionX₂
    (Over.forget 𝐒).map (ModObj.smul (M := 𝐆) (X := Over.mk x₂)) =
      (Over.forget 𝐒).map (snd 𝐆 (Over.mk x₂))
  E : X₂.Modules
  isCoherentE : SheafOfModules.IsCoherent E
  linearization :
    letI := actionX₂
    @CoherentLinearizationGeneral 𝐒 𝐆 inferInstance X₂ x₂ inferInstance E
  actionBundle :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := isCoherentE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    ModObj 𝐆 (Over.mk (E.projectiveBundleπ ≫ x₂))
  actionBundle_over_X₂ :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := isCoherentE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    letI := actionBundle
    (Over.forget 𝐒).map (ModObj.smul (M := 𝐆) (X := Over.mk (E.projectiveBundleπ ≫ x₂))) ≫
        E.projectiveBundleπ =
      (Over.forget 𝐒).map (snd 𝐆 (Over.mk (E.projectiveBundleπ ≫ x₂))) ≫
        E.projectiveBundleπ
  actionBundle_linearization :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := isCoherentE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    letI := actionX₂
    letI := actionBundle
    let q := (Over.forget 𝐒).map (snd 𝐆 (Over.mk x₂))
    let P_over := Over.mk (E.projectiveBundleπ ≫ x₂)
    let π_over : P_over ⟶ Over.mk x₂ := Over.homMk E.projectiveBundleπ rfl
    let p₁ := (Over.forget 𝐒).map (snd 𝐆 P_over)
    let p₂ := (Over.forget 𝐒).map (𝐆 ◁ π_over)
    have hpb : p₁ ≫ E.projectiveBundleπ = p₂ ≫ q := by
      change (snd 𝐆 P_over ≫ π_over).left = ((𝐆 ◁ π_over) ≫ snd 𝐆 (Over.mk x₂)).left
      rw [whiskerLeft_snd]
    (Over.forget 𝐒).map (ModObj.smul (M := 𝐆) (X := P_over)) =
      pullback.lift p₁ p₂ hpb ≫ inducedProjectiveBundleAction x₂ E linearization
  projectiveEmbedding :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := isCoherentE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    Over.mk compactification.p ⟶ Over.mk (E.projectiveBundleπ ≫ x₂)
  projectiveEmbedding_closedImmersion :
    IsClosedImmersion projectiveEmbedding.left
  projectiveEmbedding_projective :
    IsGrothendieckProjective projectiveEmbedding.left
  projectiveEmbedding_equivariant :
    letI := actionVbar
    letI := actionBundle
    IsModHom 𝐆 projectiveEmbedding
  pi₂ : Over.mk compactification.p ⟶ Over.mk x₂
  pi₂_projective : IsGrothendieckProjective pi₂.left
  pi₂_invariant :
    letI := actionVbar
    (ModObj.smul (M := 𝐆) (X := Over.mk compactification.p)) ≫ pi₂ =
      snd 𝐆 (Over.mk compactification.p) ≫ pi₂
  projectiveEmbedding_over_X₂ :
    letI : E.IsQuasicoherent :=
      (by
      let : SheafOfModules.IsCoherent E := isCoherentE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
    projectiveEmbedding.left ≫ E.projectiveBundleπ = pi₂.left
  pi₂_endpoint₂ : endpoint₂.left ≫ pi₂.left = 𝟙 X₂
  pi₂_endpoint₁_restricts :
    φ.source.ι ≫ endpoint₁.left ≫ pi₂.left = φ.toPartialMap.hom
  pi₂_endpoint₁ :
    (endpoint₁.left ≫ pi₂.left).toRationalMap = φ.toRationalMap
  pi₂_sourceOpen :
    B.sourceOpen.ι ≫ compactification.j ≫ pi₂.left =
      B.piMinus.left ≫ B.kappa1.hom ≫ endpoint₁.left ≫ pi₂.left
  pi₂_targetOpen :
    B.targetOpen.ι ≫ compactification.j ≫ pi₂.left = B.piPlus.left ≫ B.kappa2.hom

end

end HodgeAtoms


