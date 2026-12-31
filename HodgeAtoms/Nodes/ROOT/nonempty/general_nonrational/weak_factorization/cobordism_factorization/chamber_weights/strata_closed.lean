module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.strata_closed_of_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_self_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.closed_fixed_point_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.orbit_limit_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.boundary_limit_weight_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weights_topology

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Rank the components of the fixed closed-point locus of a compactified cobordism by their
character weight. For every integer `r` the closed points with a limit at `0` in a component of
weight above `r` form a closed set, and so do those with a limit at `∞` in a component of weight
below `r`. -/
@[blueprint "strata_closed"]
theorem isClosed_strata_of_characterWeight
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (data : CompactifiedCobordismNodeData v normal x₁ x₂ φ hφ B) :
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
    letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
    let e := fixedComponentEquiv v rep
    ∀ f : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)) → ℤ,
      (∀ z : Z.left, f (e (ConnectedComponents.mk z)) =
        fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z) →
      (∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : r < f F),
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F)) ∧
      ∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : f F < r),
        (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) := by
  intro rep Z e f hf
  let C := data.nativeCompactification
  let := C.actionX₂
  let : SheafOfModules.IsCoherent C.E := C.isCoherentE
  let : C.E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent C.E
  let : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
  let W := CharacterWeightDecomposition.ofLinearization x₂ C.E C.linearization
    C.actionX₂_trivial
  let g : closedPoints V → C.E.projectiveBundle := fun x =>
    C.projectiveEmbedding.left (C.compactification.j x.val)
  have hg : Continuous g := (Scheme.Hom.continuous _).comp
    ((Scheme.Hom.continuous _).comp continuous_subtypeVal)
  let occ : closedPoints V → Set ℤ := fun x =>
    occurringCharacterWeights x₂ C.E C.linearization C.actionX₂_trivial W (g x)
  let w := fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data
  let L := (OrbitLimits.construction v normal).val.2.2.2.2.2.1
  have hocc : ∀ b, IsOpen {x | b ∈ occ x} := fun b =>
    (occurringWeightSet_isOpen x₂ C.E C.linearization C.actionX₂_trivial W b).preimage hg
  have hfix : ∀ y (hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V)), ∃ z : Z.left,
      e (ConnectedComponents.mk z) = ConnectedComponents.mk ⟨y, hy⟩ ∧ occ y = {w z} :=
    closedFixedPoint_weight v normal x₁ x₂ φ hφ B data
  have horbit := orbitLimit_weight v normal x₁ x₂ φ hφ B data
  have hbound := boundaryLimit_weight_bound v normal x₁ x₂ φ hφ B data
  have hself := fixedPoint_selfLimit v normal
  have huniq : ∀ (b : Bool) (x y z : closedPoints V), L b x y → L b x z → y = z :=
    (OrbitLimits.construction v normal).property.2.2.2.2.2.2.2.2.1
  have hno : ∀ (b : Bool) (U : V.Opens),
      (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 b U →
      IsOpen {x : closedPoints V | ¬∃ y, L b x y} := by
    intro b U hU
    have h1 : {x : closedPoints V | ¬∃ y, L b x y} = {x : closedPoints V | x.val ∈ U} := by
      refine Eq.trans ?_ hU
      ext x
      exact not_congr ⟨fun ⟨_, f, _⟩ => ⟨f⟩, fun ⟨f⟩ => ⟨_, f, rfl⟩⟩
    rw [h1]
    exact U.isOpen.preimage continuous_subtypeVal
  refine ⟨fun r => ?_, fun r => ?_⟩
  · refine isClosed_strata_of_weights (P := closedPoints V)
      (MulAction.fixedPoints Kˣ (closedPoints V)) ConnectedComponents.mk f
      (fun z : Z.left => e (ConnectedComponents.mk z)) w occ (L false) hf hocc
      (hno false B.sourceOpen B.sourceOpen_represents_no_limit) hfix (fun x hx => ?_)
      (hself false) (huniq false) r
    obtain ⟨b₀, bInf, hl, hG, -, h0, -⟩ := horbit x hx
    exact ⟨b₀, hl, h0, fun z => (hbound x hx b₀ bInf hl hG z).1⟩
  · have h := isClosed_strata_of_weights (P := closedPoints V)
      (MulAction.fixedPoints Kˣ (closedPoints V)) ConnectedComponents.mk (fun F => -f F)
      (fun z : Z.left => e (ConnectedComponents.mk z)) (fun z => -w z)
      (fun x => {b | -b ∈ occ x}) (L true) (fun z => congrArg Neg.neg (hf z))
      (fun b => hocc (-b))
      (hno true B.targetOpen B.targetOpen_represents_no_limit)
      (fun y hy => by
        obtain ⟨z, hz, ho⟩ := hfix y hy
        refine ⟨z, hz, ?_⟩
        ext b
        rw [Set.mem_ofPred_eq, ho, Set.mem_singleton_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg])
      (fun x hx => by
        obtain ⟨b₀, bInf, hl, hG, -, -, h1⟩ := horbit x hx
        refine ⟨-bInf, ⟨?_, fun b hb => ?_⟩, fun y hy => ?_, fun z hz => ?_⟩
        · rw [Set.mem_ofPred_eq, neg_neg]
          exact hG.1
        · exact neg_le.mp (hG.2 hb)
        · obtain ⟨hy', z, hz, hw⟩ := h1 y hy
          exact ⟨hy', z, hz, congrArg Neg.neg hw⟩
        · exact neg_le_neg ((hbound x hx b₀ bInf hl hG z).2 hz))
      (hself true) (huniq true) (-r)
    simp only [neg_lt_neg_iff] at h
    exact h

end HodgeAtoms
