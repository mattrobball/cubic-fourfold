module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Oka.Topology.Sheaves.Cohomology.Cech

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

/-- Send an Oka Čech 1-cochain to Mathlib's degree-one term by transporting
each section from the intersection to the categorical product of the opens. -/
noncomputable abbrev cechSigmaOfMathlib {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y)
    (g : CechCochain (X := TopCat.of Y) U F.obj 1) :
    ((CategoryTheory.cechComplexFunctor (C := Opens Y) (A := AddCommGrpCat.{u}) U).obj
      F.obj).X 1 :=
  (Limits.Pi.lift (fun σ : Fin 2 → ι => AddCommGrpCat.ofHom
    { toFun := fun n : ULift.{u} ℤ =>
        n.down • F.obj.map (homOfLE (show (∏ᶜ fun a => U (σ a)) ≤
          cechOpen (X := TopCat.of Y) U σ from le_iInf fun a => leOfHom (Limits.Pi.π _ a))).op
          (g σ)
      map_zero' := by simp
      map_add' := fun m n => by simp [add_smul] })) (ULift.up 1)

/-! ### The data of the Čech presheaf -/




end HodgeAtoms

