module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Homology.Additive
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- The smooth Dolbeault complex `D_p` of a complex manifold `Y`: the nonnegative cochain
complex of sheaves of complex vector spaces on `Y` whose degree-`r` sheaf has sections
`A^{p,r}(U) = HodgeAtoms.smoothFormsOfTypePQ U p r` on every open `U`, with restriction maps
the existing `HodgeAtoms.openRestrictionTypePQ` (read on the open `V ≤ U`), and whose
differential on `U` is Tau Ceti’s `delBarType` at type `(p,r)`, i.e. `∂̄(α) = π_{p,r+1}(d α)`.
The sheaf laws, naturality of the differentials and the square-zero equations are part of the
construction. The defining property of `D_p` (stated in its child lemma
`HodgeAtoms.dolbeaultSheafComplex_globalSections`) says that, after forgetting complex scalars with
Mathlib's `forget₂ (ModuleCat ℂ) AddCommGrpCat` (applied sheafwise via `sheafCompose`), the
global-sections complex `Γ(Y, -)` has in each degree `r` the group
`A^{p,r}(Y)`, and under these identifications its differential is `∂̄_{p,r}` on `Y`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex"]
noncomputable def HodgeAtoms.dolbeaultSheafComplex
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)) ℕ :=
  CochainComplex.of
    (fun r => (⟨HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r,
            HodgeAtoms.dolbeaultFormsPresheaf_isSheaf (E := E) Y p r⟩ :
              Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)))
    (HodgeAtoms.dolbeaultSheafDifferential (E := E) Y p)
    (by
      intro r
      apply CategoryTheory.Sheaf.hom_ext
      ext U φ
      exact TauCeti.SmoothAlmostComplexStructure.delBarType_delBarType_ofComplexManifold p r φ)

end
