module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import Hironaka.Algebra.SymmetricAlgebra.Away

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))



/-- A fixed closed point of the cobordism lies on a component of the scheme-theoretic fixed locus,
and its only occurring weight is the character weight of that component. -/
@[blueprint "closed_fixed_point_weight"]
theorem closedFixedPoint_weight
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
    let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
      C.actionX₂_trivial
    let occ : C.compactification.Xbar → Set ℤ := fun ξ =>
      occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W
        (C.projectiveEmbedding.left ξ)
    let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
    let e := fixedComponentEquiv v rep
    let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    letI := ClosedPointAction.action v
    ∀ (y : closedPoints V) (hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V)),
      ∃ z : Z.left, e (ConnectedComponents.mk z) = ConnectedComponents.mk ⟨y, hy⟩ ∧
        occ (C.compactification.j y.val) = {w z} := by
  dsimp only
  intro y hy
  let C := data.nativeCompactification
  letI := C.actionX₂
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
  let rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f := by
    obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
      @fixedPointFunctor_representable_algClosed K _ _ (Over.mk v) _
        ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
    exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
  let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
  let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
  let e := fixedComponentEquiv v rep
  let i : Z ⟶ Over.mk v := rep.choose_spec.choose
  obtain ⟨zClosed, hiy0, hcomp⟩ := fixedComponentEquiv_lift v rep y hy
  have hiy : i.left zClosed.val = y.val := hiy0
  refine ⟨zClosed.val, hcomp, ?_⟩
  let D := W
  let Eb : ℤ → X₂.Modules := fun b => (D.summand b).toSheafOfModules
  have hleaf2 :=
    characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
      C.actionX₂_trivial D
  let hqc : ∀ b : ℤ, (Eb b).IsQuasicoherent := hleaf2.choose
  have hmem : letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqc
      letI : ∀ b : ℤ,
          Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
        have : Epi (D.projection b) :=
          SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
        epi_comp _ _
      let emb b :=
        Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
          ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
      C.projectiveEmbedding.left (C.compactification.j y.val) ∈ Set.range (emb (w zClosed.val)) := by
    letI : ∀ b : ℤ, (Eb b).IsQuasicoherent := hqc
    letI : ∀ b : ℤ,
        Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
      have : Epi (D.projection b) :=
        SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb b :=
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    have hsubset :
        (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) ''
            connectedComponent zClosed.val ⊆ Set.range (emb (w zClosed.val)) :=
      ((fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data zClosed.val
        (w zClosed.val)).mpr rfl)
    have hpt_eq :
        (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) zClosed.val =
          C.projectiveEmbedding.left (C.compactification.j y.val) := by
      change C.projectiveEmbedding.left (C.compactification.j (i.left zClosed.val)) =
        C.projectiveEmbedding.left (C.compactification.j y.val)
      rw [hiy]
    have hin :
        (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) zClosed.val ∈
          (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) ''
            connectedComponent zClosed.val :=
      Set.mem_image_of_mem _ (mem_connectedComponent (x := zClosed.val))
    exact hpt_eq ▸ hsubset hin
  exact occurringCharacterWeights_of_summand_point x₂ C.E C.linearization
    C.actionX₂_trivial D (w zClosed.val) hqc _ hmem

end

end HodgeAtoms
