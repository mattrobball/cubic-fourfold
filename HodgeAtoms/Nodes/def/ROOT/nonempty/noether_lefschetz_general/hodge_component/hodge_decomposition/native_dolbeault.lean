module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.closed_representative
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.exact_iff

@[expose] public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TauCeti

namespace HodgeAtoms

/-- Dolbeault isomorphism on a compact Kähler manifold, on the library carriers: the library
Hodge piece `H^{p,q}` of complex de Rham cohomology is complex-linearly equivalent to Dolbeault
cohomology, and a closed form of type `(p,q)` is `∂bar`-closed and its de Rham class goes to its
Dolbeault class. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault"]
theorem hodgePieceDolbeaultEquiv
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p q : ℕ) :
    ∃ e : complexDeRhamCohomology.hodgePiece (SmoothAlmostComplexStructure.ofComplexManifold E M)
        (p + q) p q ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q,
      ∀ (φ : complexClosedForms 𝓘(ℝ, E) M (p + q))
        (hφ : φ.val ∈ (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q),
        ∃ hD : (⟨φ.val, hφ⟩ : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms
            (F := ℂ) p q) ∈ Dolbeault.closedForms E M ℂ p q,
          e ⟨complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ,
              complexDeRhamCohomology.mk_mem_hodgePiece _
                (((SmoothAlmostComplexStructure.ofComplexManifold E M).mem_typeForms
                  p q φ.val).1 hφ)⟩ =
            dolbeaultCohomology.mk p q ⟨⟨φ.val, hφ⟩, hD⟩ := by
  classical
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let Z := complexClosedForms 𝓘(ℝ, E) M (p + q)
  let T := J.typeForms (F := ℂ) p q
  let C := T.comap Z.subtype
  let H := complexDeRhamCohomology.hodgePiece J (p + q) p q
  let Zbar := Dolbeault.closedForms E M ℂ p q
  have closedBar (φ : Z) (hφ : φ.val ∈ T) : (⟨φ.val, hφ⟩ : T) ∈ Zbar := by
    apply (Dolbeault.mem_closedForms p q _).2
    have hType := (J.mem_typeForms p q φ.val).1 hφ
    rw [hType.delBar_eq, (mem_complexClosedForms 𝓘(ℝ, E) φ.val).1 φ.property, map_zero]
  let toType : C →ₗ[ℂ] T :=
    (Z.subtype.comp C.subtype).codRestrict T fun α => (Submodule.mem_comap).1 α.property
  let toClosedBar : C →ₗ[ℂ] Zbar :=
    toType.codRestrict Zbar fun α => closedBar α.val (Submodule.mem_comap.1 α.property)
  let d := (complexDeRhamCohomology.mk 𝓘(ℝ, E) (M := M) (p + q)).comp C.subtype
  let toH : C →ₗ[ℂ] H :=
    d.codRestrict H fun α => complexDeRhamCohomology.mk_mem_hodgePiece J
      ((J.mem_typeForms p q α.val.val).1 (Submodule.mem_comap.1 α.property))
  let toD := (dolbeaultCohomology.mk (E := E) (M := M) (F := ℂ) p q).comp toClosedBar
  have hH : Function.Surjective toH := by
    intro x
    obtain ⟨φ, hφ, hClass⟩ :=
      (complexDeRhamCohomology.mem_hodgePiece_iff J rfl x.val).1 x.property
    refine ⟨⟨φ, Submodule.mem_comap.2 ((J.mem_typeForms p q φ.val).2 hφ)⟩, ?_⟩
    exact Subtype.ext hClass
  have hD : Function.Surjective toD := by
    intro x
    obtain ⟨α, hα⟩ := dolbeaultCohomology.mk_surjective (E := E) (M := M) (F := ℂ) p q x
    obtain ⟨β, hβ, hExact⟩ := kahlerDolbeault_closedRepresentative σ hσ p q α
    let c : C := ⟨⟨β.val, hβ⟩, Submodule.mem_comap.2 β.property⟩
    refine ⟨c, ?_⟩
    rw [← hα]
    exact (dolbeaultCohomology.mk_eq_iff p q (toClosedBar c) α).2 hExact
  have hKer : LinearMap.ker toH = LinearMap.ker toD := by
    ext α
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hH0 : toH α = 0 ↔ α.val.val ∈ complexExactForms 𝓘(ℝ, E) M (p + q) := by
      rw [Subtype.ext_iff]
      exact complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) (p + q) α.val
    rw [hH0]
    exact (kahlerDolbeault_exact_iff σ hσ p q (toType α) α.val.property).trans
      (dolbeaultCohomology.mk_eq_zero_iff p q (toClosedBar α)).symm
  -- Provide the instances explicitly for the quotients of this nested submodule.
  let : AddCommGroup C :=
    @Submodule.addCommGroup ℂ Z _ (Submodule.addCommGroup Z) (Submodule.module Z) C
  let : Module ℂ C := Submodule.module C
  let eH := toH.quotKerEquivOfSurjective hH
  let eD := toD.quotKerEquivOfSurjective hD
  let e := eH.symm.trans ((Submodule.quotEquivOfEq _ _ hKer).trans eD)
  refine ⟨e, ?_⟩
  intro φ hφ
  let α : C := ⟨φ, Submodule.mem_comap.2 hφ⟩
  refine ⟨closedBar φ hφ, ?_⟩
  change e (toH α) = toD α
  simp [e, eH, eD]

end HodgeAtoms
