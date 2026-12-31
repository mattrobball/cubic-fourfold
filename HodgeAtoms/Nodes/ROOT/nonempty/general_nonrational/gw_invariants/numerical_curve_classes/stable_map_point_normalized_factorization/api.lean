module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Describe the factorization by an indexing of the components of the normalization,
isomorphisms with the projective line, and the induced maps to the target. -/
theorem stableMapPointNormalizedFactorization_iff
    (K : Type u) [Field K] [IsAlgClosed K]
    (Y : Over (Spec (.of K))) (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of K))) n)
    (V : Type)
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K))) ⟶ Y)) :
    stableMapPointNormalizedFactorization K Y n ξ V g ↔
  let C : Over (Spec (.of K)) := Over.mk ξ.of.obj.curve.toBase
  let gN := Limits.Sigma.desc fun W : irreducibleComponents C.left =>
    C.left.fromSpecResidueField W.property.1.genericPoint
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents K Y.hom n ξ
  let hqc : QuasiCompact gN := insts.2.2.2.2.1
  letI : QuasiCompact gN := hqc
  let hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
  letI : QuasiSeparated gN := hqs
  let N := Scheme.Hom.normalization gN
  let ν : N ⟶ C.left := Scheme.Hom.fromNormalization gN
  let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : IsNoetherian N := hNoeth
  ∃ (W : V → irreducibleComponents N), Function.Bijective W ∧
    ∃ (e : ∀ v, Over.mk ((N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫
        ξ.of.obj.curve.toBase) ≅
        Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))),
      ∀ v, (g v).left = (e v).inv.left ≫ (N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫
        ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 (Spec (.of K))) := by
  rfl

end HodgeAtoms
