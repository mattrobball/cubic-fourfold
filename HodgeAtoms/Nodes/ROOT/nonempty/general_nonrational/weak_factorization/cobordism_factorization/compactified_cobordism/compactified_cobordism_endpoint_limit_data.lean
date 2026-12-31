module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.CompactifiedCobordism
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- Over an algebraically closed field `K`, for a native birational cobordism `C` and a
compactified cobordism `D` over `C`, endpoint-limit data gives source and target open domains.
For every `S`-scheme `T` and map `f : T ⟶ D.compactification`, factoring `f` through the
source domain is equivalent to an extension of its actual `Gₘ`-orbit over the `t` affine-line
chart (whose chart inclusion sends the coordinate to `t`) with zero restriction factoring
through `D.endpoint₁`. Factoring `f` through the target domain is equivalent to such an orbit
extension over the `t⁻¹` chart (whose chart inclusion sends the coordinate to `t⁻¹`) with zero
restriction factoring through `D.endpoint₂`. The data includes the
resulting whole-domain chart extensions and endpoint-limit diagrams, the pullback intersections
with the native open part identified with `C.sourceOpen` and `C.targetOpen`, and the quotient
limits on those intersections identified with `C.piMinus` and `C.piPlus` composed with the
endpoint isomorphisms of `C`, together with their intersection limit diagrams. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.compactified_cobordism_endpoint_limit_data"]
structure CompactifiedCobordismEndpointLimitData
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (C : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordism v normal x₁ x₂ φ hφ C) where
  sourceDomain : D.compactification.Xbar.Opens
  targetDomain : D.compactification.Xbar.Opens
  source_universal_property :
    letI := D.actionVbar
    let (j, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ∀ (T : Over 𝐒) (f : T ⟶ Over.mk D.compactification.p),
      Set.range f.left ⊆ Set.range sourceDomain.ι ↔
        ∃ (F : 𝐀 ⊗ T ⟶ Over.mk D.compactification.p) (g : T ⟶ Over.mk x₁),
          whiskerRight (j false) T ≫ F =
            whiskerLeft 𝐆 f ≫ ModObj.smul (M := 𝐆) (X := Over.mk D.compactification.p) ∧
          ((λ_ T).inv ≫ whiskerRight zeroSection T) ≫ F = g ≫ D.endpoint₁
  target_universal_property :
    letI := D.actionVbar
    let (j, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ∀ (T : Over 𝐒) (f : T ⟶ Over.mk D.compactification.p),
      Set.range f.left ⊆ Set.range targetDomain.ι ↔
        ∃ (F : 𝐀 ⊗ T ⟶ Over.mk D.compactification.p) (g : T ⟶ Over.mk x₂),
          whiskerRight (j true) T ≫ F =
            whiskerLeft 𝐆 f ≫ ModObj.smul (M := 𝐆) (X := Over.mk D.compactification.p) ∧
          ((λ_ T).inv ≫ whiskerRight zeroSection T) ≫ F = g ≫ D.endpoint₂
  sourceChartExtension :
    𝐀 ⊗ Over.mk (sourceDomain.ι ≫ D.compactification.p) ⟶ Over.mk D.compactification.p
  targetChartExtension :
    𝐀 ⊗ Over.mk (targetDomain.ι ≫ D.compactification.p) ⟶ Over.mk D.compactification.p
  sourceChartExtension_fac :
    letI := D.actionVbar
    let (j, _, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    whiskerRight (j false) (Over.mk (sourceDomain.ι ≫ D.compactification.p)) ≫
        sourceChartExtension =
      whiskerLeft 𝐆 (Over.homMk sourceDomain.ι rfl) ≫
        ModObj.smul (M := 𝐆) (X := Over.mk D.compactification.p)
  targetChartExtension_fac :
    letI := D.actionVbar
    let (j, _, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    whiskerRight (j true) (Over.mk (targetDomain.ι ≫ D.compactification.p)) ≫
        targetChartExtension =
      whiskerLeft 𝐆 (Over.homMk targetDomain.ι rfl) ≫
        ModObj.smul (M := 𝐆) (X := Over.mk D.compactification.p)
  sourceLimitMap : Over.mk (sourceDomain.ι ≫ D.compactification.p) ⟶ Over.mk x₁
  targetLimitMap : Over.mk (targetDomain.ι ≫ D.compactification.p) ⟶ Over.mk x₂
  sourceLimit_diagram :
    let (_, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ((λ_ (Over.mk (sourceDomain.ι ≫ D.compactification.p))).inv ≫ whiskerRight zeroSection _) ≫
        sourceChartExtension = sourceLimitMap ≫ D.endpoint₁
  targetLimit_diagram :
    let (_, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ((λ_ (Over.mk (targetDomain.ι ≫ D.compactification.p))).inv ≫ whiskerRight zeroSection _) ≫
        targetChartExtension = targetLimitMap ≫ D.endpoint₂
  sourceIntersection : D.compactification.j ⁻¹ᵁ sourceDomain = C.sourceOpen
  targetIntersection : D.compactification.j ⁻¹ᵁ targetDomain = C.targetOpen
  sourceOpenToDomain :
    Over.mk (C.sourceOpen.ι ≫ v) ⟶ Over.mk (sourceDomain.ι ≫ D.compactification.p)
  sourceOpenToDomain_fac :
    sourceOpenToDomain.left ≫ sourceDomain.ι = C.sourceOpen.ι ≫ D.compactification.j
  targetOpenToDomain :
    Over.mk (C.targetOpen.ι ≫ v) ⟶ Over.mk (targetDomain.ι ≫ D.compactification.p)
  targetOpenToDomain_fac :
    targetOpenToDomain.left ≫ targetDomain.ι = C.targetOpen.ι ≫ D.compactification.j
  sourceQuotientLimit_eq :
    sourceOpenToDomain ≫ sourceLimitMap = C.piMinus ≫ Over.homMk (V := Over.mk x₁) C.kappa1.hom C.kappa1_over
  targetQuotientLimit_eq :
    targetOpenToDomain ≫ targetLimitMap = C.piPlus ≫ Over.homMk (V := Over.mk x₂) C.kappa2.hom C.kappa2_over
  sourceIntersectionLimit_diagram :
    let (_, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ((λ_ (Over.mk (C.sourceOpen.ι ≫ v))).inv ≫ whiskerRight zeroSection _) ≫
        (whiskerLeft 𝐀 sourceOpenToDomain ≫ sourceChartExtension) =
      (C.piMinus ≫ Over.homMk (V := Over.mk x₁) C.kappa1.hom C.kappa1_over) ≫ D.endpoint₁
  targetIntersectionLimit_diagram :
    let (_, zeroSection, _, _, _, _, _, _, _, _, _) :=
      (OrbitLimits.construction v normal).val
    ((λ_ (Over.mk (C.targetOpen.ι ≫ v))).inv ≫ whiskerRight zeroSection _) ≫
        (whiskerLeft 𝐀 targetOpenToDomain ≫ targetChartExtension) =
      (C.piPlus ≫ Over.homMk (V := Over.mk x₂) C.kappa2.hom C.kappa2_over) ≫ D.endpoint₂

end

end HodgeAtoms
