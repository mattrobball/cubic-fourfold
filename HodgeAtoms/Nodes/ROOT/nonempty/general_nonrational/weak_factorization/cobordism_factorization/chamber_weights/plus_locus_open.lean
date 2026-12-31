module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.plus_locus_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_point_odd_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.open_eq_image_of_closed_points
public import HodgeAtoms.Nodes.Concepts.RankCutPiece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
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

/-- Let `χ` be a ranking equal to twice the fixed-component character weights and `A` an even
attained rank below the doubled weight of some fixed component. An open `SS` of the compactification
whose points are those where `A + 1` lies between twice two occurring weights is the image under
`j` of an open of the rank-cut piece at `A`, whose closed points are those of the piece with no
limit at infinity inside the piece. -/
@[blueprint "plus_locus_open"]
theorem plusLocus_open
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
      (_ : Nonempty Z.left → ∃ z₁ : Z.left, A < 2 * w z₁)
      (SS : C.compactification.Xbar.Opens)
      (_ : ∀ ξ, ξ ∈ SS ↔ ∃ b ∈ occ ξ, ∃ b' ∈ occ ξ, 2 * b ≤ A + 1 ∧ A + 1 ≤ 2 * b'),
      ∃ W' : V.Opens, W' ≤ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧
        (∀ x : closedPoints V, x.val ∈ W' ↔
          x.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧
            ¬∃ y : closedPoints V,
              y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧ L true x y) ∧
        SS = C.compactification.j.opensFunctor.obj W' := by
  intro C W occ rep Z w e L χ hχ A k hk ha hz SS crit
  haveI : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  haveI : JacobsonSpace C.compactification.Xbar :=
    LocallyOfFiniteType.jacobsonSpace C.compactification.p
  exact open_eq_image_of_closedPoints C.compactification.j SS _
    (fun x => ¬∃ y : closedPoints V,
      y.val ∈ rankCutPiece v normal x₁ x₂ φ hφ B χ (some A) ha ∧ L true x y)
    (plusLocus_closedPoints v normal x₁ x₂ φ hφ B data χ hχ A k hk ha hz
      (fun x => C.compactification.j x.val ∈ SS) (fun x => crit _))
    (fun ζ hζr hζS => boundaryPoint_not_between_weights v normal x₁ x₂ φ hφ B data ζ hζr
      A k hk ((crit ζ.val).1 hζS))

end

end HodgeAtoms
