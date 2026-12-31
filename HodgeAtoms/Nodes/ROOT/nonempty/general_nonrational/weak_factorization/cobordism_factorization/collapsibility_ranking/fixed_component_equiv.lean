module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.collapsibility_ranking.fixed_component_comparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- The canonical bijection from connected components of the scheme-theoretic fixed locus `Z`
to connected components of the `Kˣ`-fixed closed points of `V`, extracted from
`fixedComponentComparison`. -/
@[blueprint "fixed_component_equiv"]
noncomputable def fixedComponentEquiv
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
    letI : MulAction Kˣ (closedPoints V) := ClosedPointAction.action v
    ConnectedComponents Z.left ≃
      ConnectedComponents ↥(MulAction.fixedPoints Kˣ (closedPoints V)) :=
  (fixedComponentComparison v rep).choose_spec.choose

end HodgeAtoms
