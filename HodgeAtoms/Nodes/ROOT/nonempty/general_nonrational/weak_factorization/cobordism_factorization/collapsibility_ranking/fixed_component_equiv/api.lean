module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_equiv

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Lift a torus-fixed closed point of `V` to a closed point of the scheme-theoretic fixed locus
`Z`, matching underlying points via the representing immersion and matching connected components
via `fixedComponentEquiv`. -/
theorem fixedComponentEquiv_lift
    {K : Type} [Field K] [IsAlgClosed K]
    {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    [ModObj (Grp.X (C := Over (Spec (CommRingCat.of K)))
      (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (rep : ∃ (F : Over (Spec (CommRingCat.of K))) (i : F ⟶ Over.mk v),
      IsClosedImmersion i.left ∧
      ∀ (T : Over (Spec (CommRingCat.of K))) (f : T ⟶ Over.mk v),
        f ∈ (fixedPointFunctor
          (Grp.X (C := Over (Spec (CommRingCat.of K)))
            (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (Over.mk v)).obj (Opposite.op T) ↔
          ∃ g : T ⟶ F, g ≫ i = f) :
    let S := Spec (CommRingCat.of K)
    let G := Grp.X (C := Over S) (TauCeti.SplitTorus.groupScheme K (Fin 1))
    let Z : Over S := schemeFixedLocus G (Over.mk v) rep
    let i : Z ⟶ Over.mk v := rep.choose_spec.choose
    letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
    ∀ (y : closedPoints V) (hy : y ∈ MulAction.fixedPoints Kˣ (closedPoints V)),
      ∃ z : closedPoints Z.left,
        i.left z.val = y.val ∧
          fixedComponentEquiv v rep (ConnectedComponents.mk z.val) =
            ConnectedComponents.mk ⟨y, hy⟩ := by
  intro S G Z i y hy
  let eHomeo := (fixedComponentComparison v rep).choose
  let z : closedPoints Z.left := eHomeo.symm ⟨y, hy⟩
  refine ⟨z, ?_, ?_⟩
  · have hval := (fixedComponentComparison v rep).choose_spec.choose_spec.1 z
    have hy_eq : eHomeo z = ⟨y, hy⟩ := Homeomorph.apply_symm_apply eHomeo ⟨y, hy⟩
    rw [hy_eq] at hval
    exact hval.symm
  · have hmk := (fixedComponentComparison v rep).choose_spec.choose_spec.2.1 z
    have hy_eq : eHomeo z = ⟨y, hy⟩ := Homeomorph.apply_symm_apply eHomeo ⟨y, hy⟩
    -- `fixedComponentEquiv` is the chosen component bijection.
    change (fixedComponentComparison v rep).choose_spec.choose
        (ConnectedComponents.mk z.val) =
      ConnectedComponents.mk ⟨y, hy⟩
    rw [hmk, hy_eq]

end HodgeAtoms
