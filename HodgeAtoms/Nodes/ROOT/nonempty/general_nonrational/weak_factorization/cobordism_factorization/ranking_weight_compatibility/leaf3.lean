module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The character weight assigned to a point of the fixed locus is the unique character whose
weight-summand projectivization contains its connected component. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3"]
theorem fixedComponentCharacterWeight_spec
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
    let Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    let i : Z ⟶ Over.mk v := rep.choose_spec.choose
    let D := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization C.actionX₂_trivial
    let Eb : ℤ → X₂.Modules := fun b => (D.summand b).toSheafOfModules
    letI : ∀ b : ℤ, (Eb b).IsQuasicoherent :=
      (characterWeightSummand_projectiveBundle_closedImmersions x₂ C.E C.linearization
        C.actionX₂_trivial D).choose
    letI : ∀ b : ℤ, Epi ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b) := fun b =>
      have : Epi (D.projection b) := SplitEpi.epi ⟨(D.summand b).ι, D.inclusion_projection b⟩
      epi_comp _ _
    let emb : (b : ℤ) → (Eb b).projectiveBundle ⟶ C.E.projectiveBundle := fun b =>
      Scheme.Modules.projectiveBundleMap (𝟙 X₂) C.E (Eb b)
        ((Scheme.Modules.pullbackId X₂).hom.app C.E ≫ D.projection b)
    ∀ (z : Z.left) (b : ℤ),
      (i.left ≫ C.compactification.j ≫ C.projectiveEmbedding.left) '' connectedComponent z ⊆
        Set.range (emb b) ↔
      b = fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z := by
  dsimp only
  intro z b
  have h := (oneWeightComponent v normal x₁ x₂ φ hφ B data z).choose_spec
  exact ⟨fun hb => h.2 b hb, fun hb => hb ▸ h.1⟩

end

end HodgeAtoms
