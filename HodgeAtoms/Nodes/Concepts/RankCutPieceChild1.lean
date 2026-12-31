module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.ClosedPointAction

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Over an algebraically closed field `K`, the open realization of the rank cut: its closed points are precisely those
outside the negative-limit strata below the selected rank and the positive-limit
strata above it. With no fixed components the realization is the whole cobordism.
This is the open-stratum assertion in AKMW, §2.2. -/
@[blueprint "change.bef1ba488c8f2841fc8caf39"]
theorem rankCutPiece_open_exists
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ) :
    letI := ClosedPointAction.action v
    ∀ (χ : collapsibilityRanking v normal x₁ x₂ φ hφ B)
      (a : Option ℤ)
      (ha : match a with
        | none => MulAction.fixedPoints Kˣ (closedPoints V) = ∅
        | some r => ∃ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)), χ.toFun F = r),
      ∃ U : V.Opens,
        match a with
        | none => U = ⊤
        | some r =>
          let (_, _, _, _, _, _, _, _, attracting, repelling, _) :=
            (OrbitLimits.construction v normal).val
          ∀ x : closedPoints V,
            x.val ∈ U ↔
              (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
                χ.toFun F < r → x ∉ repelling F) ∧
              (∀ F : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)),
                r < χ.toFun F → x ∉ attracting F) := by
  refine fun χ a ha => ?_
  cases a with
  | none => exact ⟨⊤, rfl⟩
  | some r =>
    have hclosed := (χ.isClosed_repelling r).union (χ.isClosed_attracting r)
    obtain ⟨Oset, hOopen, hO⟩ := isOpen_induced_iff.mp hclosed.isOpen_compl
    refine ⟨⟨Oset, hOopen⟩, fun x => ?_⟩
    have hxU : x.val ∈ (⟨Oset, hOopen⟩ : V.Opens) ↔
        ¬(x ∈ (⋃ F, ⋃ (_ : χ.toFun F < r),
            (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F) ∨
          x ∈ (⋃ F, ⋃ (_ : r < χ.toFun F),
            (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F)) := Set.ext_iff.mp hO x
    refine hxU.trans ⟨fun h => ⟨fun F hF hm => h (Or.inl (Set.mem_iUnion₂.mpr ⟨F, hF, hm⟩)),
      fun F hF hm => h (Or.inr (Set.mem_iUnion₂.mpr ⟨F, hF, hm⟩))⟩, fun h hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨F, hF, hm⟩ := Set.mem_iUnion₂.mp hx
      exact h.1 F hF hm
    · obtain ⟨F, hF, hm⟩ := Set.mem_iUnion₂.mp hx
      exact h.2 F hF hm

end HodgeAtoms
