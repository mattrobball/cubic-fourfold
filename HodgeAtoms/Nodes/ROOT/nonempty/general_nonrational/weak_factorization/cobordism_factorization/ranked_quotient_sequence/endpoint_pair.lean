module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.minus_endpoint_semistable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.plus_endpoint_semistable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.end_weights

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- With a single wall, the semistable loci on its two sides are the source and target opens. -/
theorem single_wall_semistable
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme.{0}} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B)
    (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
    (m : ℕ) (a : Fin m → ℤ)
    (c : RelativeGitChamberCoordinateData v normal x₁ x₂ φ hφ B data m a) :
    letI := data.nativeCompactification.actionVbar
    letI := data.nativeCompactification.actionX₂
    letI := Mod.scalarRestriction (splitTorusOverSpecIso ℂ (Fin 1)).hom.hom.hom
      (Over.mk data.nativeCompactification.compactification.p)
    letI := Mod.scalarRestriction (splitTorusOverSpecIso ℂ (Fin 1)).hom.hom.hom (Over.mk x₂)
    letI := data.nativeCompactification.isCoherentE
    letI := SheafOfModules.IsCoherent.isQuasicoherent data.nativeCompactification.E
    letI := LocallyOfFiniteType.isLocallyNoetherian x₂
    letI := AlgebraicGeometry.Scheme.isCoherent_unit X₂
    letI := data.nativeCompactification.projectiveEmbedding_closedImmersion
    letI := quadraticVeroneseMap_isClosedImmersion
      (⟨data.nativeCompactification.E, inferInstance⟩ : QuasicoherentSheaf X₂)
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    letI rep : ∃ (F : Over 𝐒) (i : F ⟶ Over.mk v),
        IsClosedImmersion i.left ∧
        ∀ (T : Over 𝐒) (f : T ⟶ Over.mk v),
          f ∈ (fixedPointFunctor 𝐆 (Over.mk v)).obj (Opposite.op T) ↔
            ∃ g : T ⟶ F, g ≫ i = f := by
      obtain ⟨F, i, hclosed, _, _, _, _, hpoints⟩ :=
        @fixedPointFunctor_representable_algClosed ℂ _ _ (Over.mk v) _
          ‹IsSeparated v› ‹LocallyOfFiniteType v› ‹QuasiCompact v›
      exact ⟨F, i, hclosed, fun T => (hpoints T).2⟩
    letI Z : Over 𝐒 := schemeFixedLocus 𝐆 (Over.mk v) rep
    letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v
    letI e := fixedComponentEquiv v rep
    letI L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
    ∀ (_hχ : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) =
        2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)
      (_hrange : Set.range χ.toFun = Set.range a) (_hm : m = 1) (j : Fin m)
      (hr₁ : a j - 1 ∈ c.1.2.chamber.twists) (hr₂ : a j + 1 ∈ c.1.2.chamber.twists),
      c.1.2.chamber.semistableLocus (a j - 1) hr₁ =
          data.nativeCompactification.compactification.j.opensFunctor.obj B.sourceOpen ∧
        c.1.2.chamber.semistableLocus (a j + 1) hr₂ =
          data.nativeCompactification.compactification.j.opensFunctor.obj B.targetOpen := by
  refine fun hχ hrange hm j hr₁ hr₂ => ?_
  subst hm
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have surj : ∀ {rep : _} {w : (schemeFixedLocus 𝐆 (Over.mk v) rep).left → ℤ},
      (∀ z : (schemeFixedLocus 𝐆 (Over.mk v) rep).left,
        χ.toFun (fixedComponentEquiv v rep (ConnectedComponents.mk z)) = w z) →
      ∀ F, ∃ z, χ.toFun F = w z := by
    intro rep w h F
    obtain ⟨C₀, rfl⟩ := (fixedComponentEquiv v rep).surjective F
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C₀
    exact ⟨z, h z⟩
  obtain ⟨F, hF⟩ := (Set.ext_iff.1 hrange (a 0)).2 ⟨0, rfl⟩
  obtain ⟨z, hz⟩ := surj hχ F
  have hbound := endpointWeights_outside_fixedWeights v normal x₁ x₂ φ hφ B data z
  have h2 : 2 * fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z = a 0 :=
    hz.symm.trans hF
  refine ⟨?_, ?_⟩
  · obtain ⟨hr', h⟩ := minusEndpointSemistable v normal x₁ x₂ φ hφ B data χ 1 a c hχ hrange
      (fun ξ b hb => by
        have h1 := hbound.1 ξ b hb
        change 2 * b < a 0
        omega)
    exact h
  · obtain ⟨hr', h⟩ := plusEndpointSemistable v normal x₁ x₂ φ hφ B data χ 1 a c hχ hrange
      (fun ξ b hb => by
        have h1 := hbound.2 ξ b hb
        change a 0 < 2 * b
        omega)
    exact h

end HodgeAtoms
