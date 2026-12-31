module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A single blowup `b : X' ⟶ X` of a nonsingular variety along a smooth center `C`
(support not all of `X`) disjoint from an open `V` is a chain of blowups away from `V`
(`projective_reduction.blowup_chain`) of length one. -/
theorem blowupChain_single {X X' : Scheme.{0}} (sX : X ⟶ 𝐒) (s' : X' ⟶ 𝐒)
    (hXint : IsIntegral X) (hXsep : Scheme.IsSeparated X) (hXft : FiniteType sX)
    (hXsm : Smooth sX)
    (hInt : IsIntegral X') (hSep : Scheme.IsSeparated X') (hFT : FiniteType s')
    (hSm : Smooth s')
    (b : X' ⟶ X) (hb : s' = b ≫ sX) (V : X.Opens) (C : X.IdealSheafData)
    (hC : C.support ≠ ⊤) (hCsm : Smooth (C.subschemeι ≫ sX))
    (hCV : Disjoint (C.support : Set X) (V : Set X))
    (e : X' ≅ C.blowUp) (he : e.hom ≫ C.blowUpπ = b) :
    Nonempty {c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      X X' sX s' hXint hXsep hXft hXsm hInt hSep hFT hSm b hb V // c.length = 1} := by
  let vertex : Fin 2 → Scheme.{0} := Fin.cons X (fun _ : Fin 1 => X')
  let structureMap : (j : Fin 2) → vertex j ⟶ 𝐒 :=
    fun j => Fin.cases (motive := fun j => vertex j ⟶ 𝐒) sX (fun _ => s') j
  let composite : (j : Fin 2) → vertex j ⟶ X :=
    fun j => Fin.cases (motive := fun j => vertex j ⟶ X) (𝟙 X) (fun _ => b) j
  let step : (j : Fin 1) → vertex j.succ ⟶ vertex j.castSucc :=
    fun j => Fin.cases (motive := fun j => vertex j.succ ⟶ vertex j.castSucc) b
      (fun i => i.elim0) j
  let center : (j : Fin 1) → (vertex j.castSucc).IdealSheafData :=
    fun j => Fin.cases (motive := fun j => (vertex j.castSucc).IdealSheafData) C
      (fun i => i.elim0) j
  refine ⟨⟨{
    length := 1
    vertex := vertex
    structureMap := structureMap
    vertex_integral := fun j => Fin.cases hXint (fun _ => hInt) j
    vertex_separated := fun j => Fin.cases hXsep (fun _ => hSep) j
    vertex_finite_type := fun j => Fin.cases hXft (fun _ => hFT) j
    vertex_smooth := fun j => Fin.cases hXsm (fun _ => hSm) j
    start := rfl
    finish := rfl
    start_structure := rfl
    finish_structure := rfl
    step := step
    step_over := fun j => Fin.cases hb (fun i => i.elim0) j
    center := center
    center_nonzero := fun j => Fin.cases (fun h => hC (by
        rw [show (C : X.IdealSheafData) = 0 from h, Scheme.IdealSheafData.zero_eq_bot,
          Scheme.IdealSheafData.support_bot])) (fun i => i.elim0) j
    center_closed_immersion := fun j => Fin.cases
      (inferInstance : IsClosedImmersion C.subschemeι) (fun i => i.elim0) j
    center_smooth := fun j => Fin.cases hCsm (fun i => i.elim0) j
    blowup_iso := fun j => Fin.cases ⟨e, he⟩ (fun i => i.elim0) j
    composite := composite
    composite_start := rfl
    composite_step := fun j => Fin.cases (Category.comp_id b).symm (fun i => i.elim0) j
    composite_finish := rfl
    centers_avoid_open := fun j => Fin.cases (by
        change Disjoint (Set.range C.subschemeι) (Set.preimage (𝟙 X : X ⟶ X) (V : Set X))
        rw [Scheme.IdealSheafData.range_subschemeι]
        exact hCV) (fun i => i.elim0) j }, rfl⟩⟩

end HodgeAtoms
