module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import HodgeAtoms.Nodes.Concepts.CollapsibilityRanking.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.strata_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4
import Mathlib.Topology.Connected.Clopen

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The character weights of the linearized coherent sheaf define a strict ranking on
connected components of the fixed closed-point locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility"]
theorem rankingWeightCompatibility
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
    ∃ χ : collapsibilityRanking v normal x₁ x₂ φ hφ B,
      ∀ z : Z.left,
        χ.toFun (e (ConnectedComponents.mk z)) =
          fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z := by
  intro rep Z e
  have hconst : ∀ z z' : Z.left,
      ConnectedComponents.mk z = ConnectedComponents.mk z' →
      fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z =
        fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z' := by
    intro z z' hmk
    have hcomp : connectedComponent z = connectedComponent z' :=
      ConnectedComponents.coe_eq_coe.mp hmk
    have hspec := fixedComponentCharacterWeight_spec v normal x₁ x₂ φ hφ B data
    have hz := (hspec z
      (fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)).mpr rfl
    rw [hcomp] at hz
    exact (hspec z'
      (fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z)).mp hz
  let wbar : ConnectedComponents Z.left → ℤ :=
    Quotient.lift (fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data)
      (fun z z' hzz => hconst z z' (ConnectedComponents.coe_eq_coe.mpr hzz))
  have hwbar : ∀ z : Z.left, wbar (ConnectedComponents.mk z) =
      fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z :=
    fun z => rfl
  let f := fun a => wbar (e.symm a)
  have hf_mk : ∀ z : Z.left, f (e (ConnectedComponents.mk z)) =
      fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data z := by
    intro z
    show wbar (e.symm (e (ConnectedComponents.mk z))) = _
    rw [Equiv.symm_apply_apply]
    exact hwbar z
  obtain ⟨hleaf, -⟩ := orbitLimits_characterWeight v normal x₁ x₂ φ hφ B data
  have hf : ∀ {a b},
      (let (_, _, _, _, _, _, _, _, _, _, prec) :=
        (OrbitLimits.construction v normal).val; prec a b) → f a < f b := by
    intro a b hab
    obtain ⟨cz, hcz⟩ := ConnectedComponents.surjective_coe (α := Z.left) (e.symm a)
    obtain ⟨cz', hcz'⟩ := ConnectedComponents.surjective_coe (α := Z.left) (e.symm b)
    have ha : a = e (ConnectedComponents.mk cz) := by
      rw [← Equiv.apply_symm_apply e a, ← hcz]
    have hb : b = e (ConnectedComponents.mk cz') := by
      rw [← Equiv.apply_symm_apply e b, ← hcz']
    have hlt := hleaf cz cz' (by rw [ha, hb] at hab; exact hab)
    have hfa : f a = fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data cz := by
      rw [ha]; exact hf_mk cz
    have hfb : f b = fixedComponentCharacterWeight v normal x₁ x₂ φ hφ B data cz' := by
      rw [hb]; exact hf_mk cz'
    rw [hfa, hfb]
    exact hlt
  obtain ⟨hA, hR⟩ := isClosed_strata_of_characterWeight v normal x₁ x₂ φ hφ B data f hf_mk
  obtain ⟨χ, hχ⟩ := collapsibilityRanking_exists v normal x₁ x₂ φ hφ B f hf hA hR
  refine ⟨χ, fun z => ?_⟩
  rw [hχ]
  exact hf_mk z

end

end HodgeAtoms
