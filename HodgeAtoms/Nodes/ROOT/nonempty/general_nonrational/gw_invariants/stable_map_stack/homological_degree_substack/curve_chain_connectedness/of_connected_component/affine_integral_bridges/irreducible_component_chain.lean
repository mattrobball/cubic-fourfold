module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (𝟙 S)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges.irreducible_component_chain"]
theorem exists_irreducibleComponentChain
    (T : Over S) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (x y : P ⟶ T)
    (hxy : connectedComponent (x.left (⊥ : PrimeSpectrum ℂ)) =
      connectedComponent (y.left (⊥ : PrimeSpectrum ℂ))) :
    ∃ (m : ℕ), 1 ≤ m ∧
      ∃ C : Fin (m + 1) → Set T.left,
        (∀ i, C i ∈ irreducibleComponents T.left) ∧
        x.left (⊥ : PrimeSpectrum ℂ) ∈ C 0 ∧
        y.left (⊥ : PrimeSpectrum ℂ) ∈ C (Fin.last m) ∧
        ∀ i : Fin m,
          (C (Fin.castSucc i) ∩ C (Fin.succ i)).Nonempty := by
  let X := T.left
  let x₀ : X := x.left (⊥ : PrimeSpectrum ℂ)
  let y₀ : X := y.left (⊥ : PrimeSpectrum ℂ)
  have hNoeth : IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian T.hom
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace T.hom
  }
  have hfinite : (irreducibleComponents X).Finite :=
    @NoetherianSpace.finite_irreducibleComponents X _
      (@IsNoetherian.noetherianSpace X hNoeth)
  have hclosed : ∀ A ∈ irreducibleComponents X, IsClosed A :=
    fun A hA => isClosed_of_mem_irreducibleComponents A hA
  have hcover : ⋃₀ (irreducibleComponents X) = (Set.univ : Set X) :=
    sUnion_irreducibleComponents
  obtain ⟨A, hA, hxA⟩ : ∃ A ∈ irreducibleComponents X, x₀ ∈ A := by
    have hx : x₀ ∈ ⋃₀ (irreducibleComponents X) := by rw [hcover]; simp
    exact Set.mem_sUnion.mp hx
  let adj : Set X → Set X → Prop := fun A B =>
    A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧ (A ∩ B).Nonempty
  let reach : Set (Set X) :=
    {B | B ∈ irreducibleComponents X ∧ Relation.ReflTransGen adj A B}
  let U : Set X := ⋃₀ reach
  let V : Set X := ⋃₀ (irreducibleComponents X \ reach)
  have hreachfinite : reach.Finite := hfinite.subset (by
    intro B hB
    exact hB.1)
  have hUclosed : IsClosed U := hreachfinite.isClosed_sUnion (by
    intro B hB
    exact hclosed B hB.1)
  have hVclosed : IsClosed V := (hfinite.sdiff).isClosed_sUnion (by
    intro B hB
    exact hclosed B hB.1)
  have hcompl : Uᶜ = V := by
    ext z
    constructor
    · intro hz
      have hzcover : z ∈ ⋃₀ (irreducibleComponents X) := by rw [hcover]; simp
      obtain ⟨B, hB, hzB⟩ := Set.mem_sUnion.mp hzcover
      have hnot : B ∉ reach := by
        intro hBr
        exact hz (Set.mem_sUnion.mpr ⟨B, hBr, hzB⟩)
      exact Set.mem_sUnion.mpr ⟨B, ⟨hB, hnot⟩, hzB⟩
    · intro hz hzU
      obtain ⟨B, hB, hzB⟩ := Set.mem_sUnion.mp hz
      obtain ⟨A', hAr, hzA⟩ := Set.mem_sUnion.mp hzU
      have hstep : adj A' B := ⟨hAr.1, hB.1, ⟨z, hzA, hzB⟩⟩
      have hBr : B ∈ reach := ⟨hB.1, hAr.2.tail hstep⟩
      exact hB.2 hBr
  have hUeq : U = Vᶜ := by
    simpa using congrArg (fun W : Set X => Wᶜ) hcompl
  have hUopen : IsOpen U := hUeq ▸ hVclosed.isOpen_compl
  have hxU : x₀ ∈ U := Set.mem_sUnion.mpr ⟨A, ⟨hA, Relation.ReflTransGen.refl⟩, hxA⟩
  have hccU : connectedComponent x₀ ⊆ U := by
    intro z hz
    by_contra hzU
    have hparts : connectedComponent x₀ ⊆ U ∪ Uᶜ := by intro w hw; simp
    obtain ⟨w, hw, hwU, hwV⟩ :=
      isPreconnected_connectedComponent U Uᶜ hUopen hUclosed.isOpen_compl hparts
        ⟨x₀, mem_connectedComponent, hxU⟩ ⟨z, hz, hzU⟩
    exact hwV hwU
  have hycc : y₀ ∈ connectedComponent x₀ := by
    rw [hxy]
    exact mem_connectedComponent
  have hyU : y₀ ∈ U := hccU hycc
  obtain ⟨B, hBr, hyB⟩ := Set.mem_sUnion.mp hyU
  have hpath : Relation.ReflTransGen adj A B := hBr.2
  have path_spec : ∀ {D : Set X}, Relation.ReflTransGen adj A D →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ C : Fin (m + 1) → Set X,
        (∀ i, C i ∈ irreducibleComponents X) ∧ C 0 = A ∧
        C (Fin.last m) = D ∧
        (∀ i : Fin m, (C (Fin.castSucc i) ∩ C (Fin.succ i)).Nonempty) := by
    intro D hAD
    induction hAD with
    | refl =>
        refine ⟨1, by omega, fun _ => A, ?_, rfl, rfl, ?_⟩
        · intro i
          exact hA
        · intro i
          exact ⟨x₀, hxA, hxA⟩
    | @tail D E hAD hDE ih =>
        obtain ⟨m, hm, C, hCi, hstart, hend, hadj⟩ := ih
        let C' : Fin ((m + 1) + 1) → Set X :=
          Fin.lastCases E (fun i => C i)
        refine ⟨m + 1, by omega, C', ?_, ?_, ?_, ?_⟩
        · intro i
          induction i using Fin.lastCases with
          | last => simpa [C'] using hDE.2.1
          | cast i => simpa [C'] using hCi i
        · change Fin.lastCases E (fun i => C i) (0 : Fin ((m + 1) + 1)) = A
          have hz : (0 : Fin ((m + 1) + 1)) = Fin.castSucc (0 : Fin (m + 1)) := by
            apply Fin.ext
            rfl
          rw [hz, Fin.lastCases_castSucc]
          exact hstart
        · simp [C']
        · intro i
          induction i using Fin.lastCases with
          | last => simpa [C', hend] using hDE.2.2
          | cast i =>
              change (C' i.castSucc.castSucc ∩ C' i.succ.castSucc).Nonempty
              simpa only [C', Fin.lastCases_castSucc] using hadj i
  obtain ⟨m, hm, C, hCi, hstart, hend, hadj⟩ := path_spec hpath
  refine ⟨m, hm, C, hCi, ?_, ?_, hadj⟩
  · rw [hstart]
    exact hxA
  · rw [hend]
    exact hyB


end HodgeAtoms.ConnectedCurveChain

