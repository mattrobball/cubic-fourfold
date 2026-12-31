module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.RankCutPiece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_point_odd_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.open_eq_image_of_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.minus_locus_of_weights_extreme
public import HodgeAtoms.Nodes.Concepts.RankCutPiece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.closed_fixed_point_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.orbit_limit_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Extreme variant of `minusLocus_open`: the smaller fixed component is replaced by the
endpoint bound that every occurring weight at the endpoint copy of `X₁`, doubled, lies
below `A`; for a point with no zero limit, `sourceOpenTargetOpen_endpointWeight` transfers
this to its least occurring weight. Then `SS` is the image under `j` of an open of the
rank-cut piece at `A`, whose closed points are those of the piece with no limit at zero
inside the piece. -/
@[blueprint "minus_locus_open_extreme"]
theorem minusLocus_open_extreme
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
    ∀ (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
      (_ : ∀ z : Z.left, χ.toFun (e (ConnectedComponents.mk z)) = 2 * w z)
      (A k : ℤ) (_ : A = 2 * k)
      (ha : ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
        χ.toFun F = A)
      (_ : ∀ ξ : X₁, ∀ b ∈ occ (C.endpoint₁.left ξ), 2 * b < A)
      (SS : C.compactification.Xbar.Opens)
      (_ : ∀ ξ, ξ ∈ SS ↔ ∃ b ∈ occ ξ, ∃ b' ∈ occ ξ, 2 * b ≤ A - 1 ∧ A - 1 ≤ 2 * b'),
      ∃ W' : V.Opens, W' ≤ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧
        (∀ x : closedPoints V, x.val ∈ W' ↔
          x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧
            ¬∃ y : closedPoints V,
              y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧ L false x y) ∧
        SS = C.compactification.j.opensFunctor.obj W' := by
  intro C W occ rep Z w e L χ hχ A k hk ha hz SS crit
  letI := C.actionX₂
  letI : SheafOfModules.IsCoherent C.E := C.isCoherentE
  letI : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  haveI : JacobsonSpace C.compactification.Xbar :=
    LocallyOfFiniteType.jacobsonSpace C.compactification.p
  obtain ⟨F₀, hF₀⟩ := id ha
  obtain ⟨cz₀, hcz₀⟩ := e.surjective F₀
  obtain ⟨z₀, hz₀c⟩ := ConnectedComponents.surjective_coe cz₀
  have hz₀ : 2 * w z₀ = A :=
    (hχ z₀).symm.trans ((congrArg χ.toFun ((congrArg e hz₀c).trans hcz₀)).trans hF₀)
  have hmem := sourceOpenTargetOpen_endpointWeight v normal x₁ x₂ φ hφ B data
  have hstrict : ∀ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) →
      (¬∃ y, L false x y) → ∀ b₀ bInf : ℤ,
        IsLeast (occ (C.compactification.j x.val)) b₀ →
        IsGreatest (occ (C.compactification.j x.val)) bInf → 2 * b₀ < A := by
    intro x hx hno b₀ _bInf hl _hg
    have hxmem : x.val ∈ B.sourceOpen := (hmem.1 x).mpr hno
    obtain ⟨ξ, hξ⟩ := hmem.2.2.1 x hx hxmem b₀ hl
    exact hz ξ b₀ hξ
  have hkey := minusLocus_iff_of_weights_extreme (P := closedPoints V) (Zt := Z.left)
    (MulAction.fixedPoints Kˣ (closedPoints V)) ConnectedComponents.mk χ.toFun
    (fun z => e (ConnectedComponents.mk z)) w (fun x => occ (C.compactification.j x.val)) L
    (fun x => x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha)
    (fun x => C.compactification.j x.val ∈ SS) A k hk (fun x => crit _) hχ
    (closedFixedPoint_weight v normal x₁ x₂ φ hφ B data)
    (orbitLimit_weight v normal x₁ x₂ φ hφ B data)
    (boundaryLimit_weight_bound v normal x₁ x₂ φ hφ B data)
    (fixedPoint_selfLimit v normal)
    (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
    (rankCutPiece_spec v normal x₁ x₂ φ hφ B χ (some A) ha)
    z₀ hz₀ hstrict
  exact open_eq_image_of_closedPoints C.compactification.j SS _
    (fun x => ¬∃ y : closedPoints V,
      y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧ L false x y)
    hkey
    (fun ζ hζr hζS => by
      obtain ⟨b, hb, b', hb', h1, h2⟩ := (crit ζ.val).1 hζS
      exact boundaryPoint_not_between_weights v normal x₁ x₂ φ hφ B data ζ hζr
        (A - 2) (k - 1) (by omega) ⟨b, hb, b', hb', by omega, by omega⟩)

end

end HodgeAtoms
