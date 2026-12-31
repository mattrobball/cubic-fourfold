module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.tangent_index.structure_sheaf_unit.pullback_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Set.Card

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On an isomorphic fibre the component through the extra mark, if contracted by
the map to the target, has at least four special points. -/
theorem no_exceptional_of_extraMark_iso {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n+1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase) (hs : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hb : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hx : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl V) r hb δ hδ)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (hi : IsIso (pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by simpa using hb.symm) (by simp)))
    (E : Set (F.pullback t).curve.total) (hE : (F.pullback t).IsContractedComponent E)
    (hm : (F.pullback t).curve.marking 0 (IsLocalRing.closedPoint K) ∈ E) :
    specialPointCount (F.pullback t).curve hE.mem_irreducibleComponents.1.genericPoint ≠ 3 := by
  obtain ⟨-, hmap, -, hmarks, -⟩ :=
    (extraMarkFiberDescription_iff (Nat.succ_pos n) F G (Iso.refl V) r hb δ hδ).mp hx
  have hmap' : r ≫ G.map = F.map := by simpa using hmap
  let A := (F.pullback t).curve
  let B := (G.pullback t).curve
  let f : A.total ⟶ B.total := pullback.map F.curve.toBase t G.curve.toBase t r
    (𝟙 _) (𝟙 _) (by simpa using hb.symm) (by simp)
  have hfiso : IsIso f := hi
  have hcompat : f ≫ (G.pullback t).map = (F.pullback t).map ∧
      ∀ i : Fin n, A.marking i.succ ≫ f = B.marking i :=
    prestableMap_pullback_compat (F := F) (G := G) hb hmap' Fin.succ hmarks t
  have hf : f ≫ B.toBase = A.toBase := by
    change f ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase
    rw [← (G.pullback t).w, ← Category.assoc, hcompat.1, (F.pullback t).w]
  -- The component still maps to a single point after transport to the stable curve.
  have hD : (G.pullback t).IsContractedComponent (f '' E) := by
    refine (PrestableMap.isContractedComponent_iff (G.pullback t)).2 ⟨?_, ?_⟩
    · exact Stacks.Homeomorph.image_mem_irreducibleComponents
        (Scheme.homeoOfIso (asIso f)) hE.mem_irreducibleComponents
    · have heq : ⇑(G.pullback t).map ∘ ⇑f = ⇑(F.pullback t).map := by
        funext y
        exact (Scheme.Hom.comp_apply f (G.pullback t).map y).symm.trans
          (congrArg (fun g : A.total ⟶ pullback q t => g y) hcompat.1)
      rw [← Set.image_comp, heq]
      exact hE.subsingleton_image
  let A₀ := A.reindex (Fin.succEmb n)
  let old := {y : A.total | y ∈ E ∧ (y ∉ A.toBase.smoothLocus ∨
    ∃ i : Fin n, y ∈ Set.range (A.marking i.succ))}
  let full := {y : A.total | y ∈ E ∧ (y ∉ A.toBase.smoothLocus ∨
    ∃ i : Fin (n+1), y ∈ Set.range (A.marking i))}
  have hle : 3 ≤ old.ncard := by
    refine le_trans (contractedComponent_fibre_specialPoint_ncard_ge_three G hG hs K t hD) ?_
    have hpull : ∀ x : B.total, x ∈ f '' E → (CategoryTheory.inv f) x ∈ E := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      exact hy
    exact @ncard_specialSet_le_of_isIso K _ n n A₀ B _ _ f hfiso hf id
      hcompat.2 E (f '' E) hpull
      (finite_specialSet_of_component (C := A₀) hE.mem_irreducibleComponents)
  have hstrict : old ⊂ full := by
    constructor
    · rintro y ⟨hy, h | ⟨i, hi'⟩⟩
      · exact ⟨hy, Or.inl h⟩
      · exact ⟨hy, Or.inr ⟨i.succ, hi'⟩⟩
    · intro hsub
      let x := A.marking 0 (IsLocalRing.closedPoint K)
      have hx0 : x ∈ Set.range (A.marking 0) := ⟨_, rfl⟩
      have hxold : x ∈ old := hsub ⟨hm, Or.inr ⟨0, hx0⟩⟩
      rcases hxold.2 with hns | ⟨i, hi'⟩
      · exact hns (A.range_marking_subset_smoothLocus 0 hx0)
      · exact Set.disjoint_left.mp (A.pairwise_disjoint_range i.succ_ne_zero) hi' hx0
  have hlt := Set.ncard_lt_ncard hstrict
    (finite_specialSet_of_component (C := A) hE.mem_irreducibleComponents)
  have : AlgebraicGeometry.IsNoetherian A.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K A.toBase
  rw [specialPointCount_eq_ncard_of_component (C := A) (hF K t) hE.mem_irreducibleComponents]
  exact (lt_of_le_of_lt hle hlt).ne'

end HodgeAtoms.Stack
