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




/-- The additive subgroup of `ℤ × Π_i F(V ∩ U_i)` of the solutions `(n, (s_i))` of
`s_j - s_i = n • g_ij` on `V ∩ U_i ∩ U_j`: the sections of the Čech presheaf of `g` over `V`.
Here `g` is an Oka Čech 1-cochain with the indexed component `g ![i, j]` supplying `g_ij`. -/
abbrev cechSections {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type v} (U : ι → Opens Y)
    (g : CechCochain (X := TopCat.of Y) U F.obj 1)
    (V : Opens Y) : AddSubgroup (ℤ × ∀ i, F.obj.obj (op (V ⊓ U i))) :=
  let hj : ∀ (V : Opens Y) i j, V ⊓ U i ⊓ U j ≤ V ⊓ U j := fun _ _ _ =>
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  let hi : ∀ (V : Opens Y) i j, V ⊓ U i ⊓ U j ≤ V ⊓ U i := fun _ _ _ => inf_le_left
  let σ : ∀ i j : ι, Fin 2 → ι := fun i j => ![i, j]
  let A : ∀ i j : ι, Opens Y := fun i j =>
    cechOpen (X := TopCat.of Y) U (σ i j)
  let hg : ∀ (V : Opens Y) i j,
      V ⊓ U i ⊓ U j ≤ A i j := fun _ _ _ =>
    le_iInf fun a => by
      fin_cases a
      · simpa [σ] using (inf_le_left.trans inf_le_right)
      · simp [σ]
  { carrier := {p | ∀ i j,
      (F.obj.map (homOfLE (hi V i j)).op).hom (p.2 i) +
      p.1 • (F.obj.map (homOfLE (hg V i j)).op).hom (g (σ i j)) =
      (F.obj.map (homOfLE (hj V i j)).op).hom (p.2 j)}
    zero_mem' := by intro i j; simp
    add_mem' := by
      intro a b ha hb i j
      simp only [Prod.snd_add, Pi.add_apply, map_add, Prod.fst_add, add_smul]
      rw [← ha i j, ← hb i j]; abel
    neg_mem' := by
      intro a ha i j
      simp only [Prod.snd_neg, Pi.neg_apply, map_neg, Prod.fst_neg, neg_smul]
      rw [← ha i j]; abel }




/-! ### Comparison with Mathlib's Čech complex -/


/-! ### The data of the Čech presheaf -/




end HodgeAtoms

