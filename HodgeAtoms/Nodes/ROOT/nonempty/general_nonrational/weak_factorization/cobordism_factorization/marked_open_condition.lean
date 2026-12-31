module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.Blocks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The marked-open condition over `ℂ` (`K = ℂ`): the open `UB` of the overlap is
contained in the intersection of the endpoint opens, is `ℂˣ`-invariant on
closed points, has trivial stabilizers there, and descends via `fMinus` to
`κ₁⁻¹(U)`, the preimage of the open `U` of `X₁` under the endpoint
isomorphism `κ₁ = B.kappa1 : Qminus ≅ X₁`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition"]
def markedOpenCondition
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (U : X₁.Opens)
    (UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens) : Prop :=
  letI : IsIntegral B.Qminus := B.geometricMinus.1
  letI : IsIntegral B.Qplus := B.geometricPlus.1
  letI : IsIntegral ((Over.forget 𝐒).obj (Over.mk B.qminus)) := B.geometricMinus.1
  letI : IsIntegral ((Over.forget 𝐒).obj (Over.mk B.qplus)) := B.geometricPlus.1
  let Z := B.sourceOpen ⊓ B.targetOpen
  let i : UB.toScheme ⟶ V := UB.ι ≫ Z.ι
  let fMinus : Z.toScheme ⟶ B.Qminus :=
    V.homOfLE (show Z ≤ B.sourceOpen from inf_le_left) ≫ B.piMinus.left
  letI : LocallyOfFiniteType v := inferInstance
  (Set.range i ⊆ (B.sourceOpen : Set V) ∩ (B.targetOpen : Set V)) ∧
  (letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v;
    MulAction.IsInvariantBlock ℂˣ {x : closedPoints V | x.val ∈ Set.range i}) ∧
  (letI : MulAction ℂˣ (closedPoints V) := ClosedPointAction.action v;
    ∀ x : closedPoints V,
      x.val ∈ Set.range i → MulAction.stabilizer ℂˣ x = ⊥) ∧
  (fMinus '' (UB : Set Z.toScheme) = B.kappa1.hom ⁻¹' (U : Set X₁))

end HodgeAtoms
