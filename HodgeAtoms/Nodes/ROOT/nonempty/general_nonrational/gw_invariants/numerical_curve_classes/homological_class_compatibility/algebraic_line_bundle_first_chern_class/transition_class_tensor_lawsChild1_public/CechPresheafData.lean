module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Oka.Topology.Sheaves.Cohomology.Cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechIncl

/-!
# The extension of `ℤ_Y` by `F` attached to a Čech 1-cochain

For a sheaf `F` of abelian groups on a topological space `Y`, a family of opens `U : ι → Opens Y`
and a Čech 1-cochain `g = (g_ij)`, `g_ij ∈ F(U_i ∩ U_j)`, this is the short complex of sheaves
`0 → F → E_g → ℤ_Y → 0` whose middle term is the sheafification of the presheaf
`V ↦ {(n, (s_i)_i) : n ∈ ℤ, s_i ∈ F(V ∩ U_i), s_j - s_i = n • g_ij on V ∩ U_i ∩ U_j}`;
`F → E_g` is `t ↦ (0, (t|_{V ∩ U_i})_i)` and `E_g → ℤ_Y` is `(n, s) ↦ n`. When `g` is a cocycle
and `U` covers `Y` this is the extension (the `F`-torsor glued from the trivial torsors by the
`g_ij`) whose Yoneda class is the image of `[g] ∈ Ȟ¹(U, F)` in `H¹(Y, F) = Ext¹(ℤ_Y, F)`. On `U_k`
the section `σ_k = (1, (g_ki)_i)` has degree one and `σ_i - σ_j = g_ij`.

The presheaf, the inclusion of `F` into it and the degree map are canonical: they are determined
by `F`, `U` and `g` alone. They are defined here (`cechPresheaf`, `cechIncl`, `cechDegree`), and
`CechPresheafData` is the record of them, required to be these canonical ones.

The cochain `g` is an Oka Čech cochain `TopCat.Presheaf.CechCochain U F.obj 1`.
Its pair components evaluate the cochain on the ordered pair and transport to the binary
intersection. The comparison with sheaf cohomology uses the corresponding degree-one
cochain of Mathlib's Čech complex.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-! ### The canonical Čech presheaf of a 1-cochain -/

open TopCat.Presheaf (CechCochain cechOpen)








/-! ### Comparison with Mathlib's Čech complex -/


/-! ### The data of the Čech presheaf -/

/-- Implementation data for the Čech presheaf of an Oka Čech 1-cochain `g`, with pair components
`g_ij = cechPair g i j`. The data are the presheaf `P` of the solutions
`(n, (s_i))` of `s_j - s_i = n • g_ij` on `V ∩ U_i ∩ U_j`, the morphism of presheaves `incl` from
`F` to `P` sending `t` to `(0, (t|_{V ∩ U_i})_i)`, the morphism of presheaves `degree` from `P` to
the constant presheaf of integers on `Y` sending `(n, (s_i))` to `n`, the equation that the
composite of `incl` and `degree` is zero, and, for every open `V`, the identification of the
sections of `P` over `V` with the subgroup of `ℤ × Π_i F(V ∩ U_i)` of these solutions. The
presheaf, the two morphisms and the sections are required to be the canonical ones. -/
@[blueprint "HodgeAtoms.CechPresheafData"]
structure CechPresheafData {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type w} (U : ι → Opens Y)
    (g : CechCochain (X := TopCat.of Y) U F.obj 1) where
  presheaf : TopCat.Presheaf AddCommGrpCat.{max u w} (TopCat.of Y)
  incl : F.obj ⋙ AddCommGrpCat.uliftFunctor.{w, u} ⟶ presheaf
  degree : presheaf ⟶ (Functor.const (Opens Y)ᵒᵖ).obj
    (AddCommGrpCat.of (ULift.{max u w} ℤ))
  incl_degree : incl ≫ degree = 0
  sections (V : Opens Y) : AddSubgroup (ℤ × ∀ i, F.obj.obj (op (V ⊓ U i)))
  presheaf_obj (V : Opens Y) : presheaf.obj (op V) = AddCommGrpCat.of (sections V)
  presheaf_eq : presheaf = cechPresheaf F U g
  incl_eq : incl = presheaf_eq ▸ cechIncl F U g
  degree_eq : degree = presheaf_eq ▸ cechDegree F U g
  sections_eq (V : Opens Y) : sections V = cechSections F U g V



end HodgeAtoms

