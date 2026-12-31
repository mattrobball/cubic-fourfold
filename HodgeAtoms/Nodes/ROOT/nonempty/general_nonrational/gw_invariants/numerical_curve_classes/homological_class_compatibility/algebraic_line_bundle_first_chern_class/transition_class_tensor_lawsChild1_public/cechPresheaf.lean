module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Oka.Topology.Sheaves.Cohomology.Cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechSections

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





/-- The Čech presheaf of the 1-cochain `g = (g_ij)`: the presheaf of abelian groups on the opens of
`Y` whose sections over an open `V` are the solutions `(n, (s_i))` of `s_j - s_i = n • g_ij` on
`V ∩ U_i ∩ U_j`. -/
abbrev cechPresheaf {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type v} (U : ι → Opens Y)
    (g : CechCochain (X := TopCat.of Y) U F.obj 1) :
    TopCat.Presheaf AddCommGrpCat.{max u v} (TopCat.of Y) :=
  have res_res : ∀ {A B C : Opens Y} (h₁ : A ≤ B) (h₂ : B ≤ C) x,
      (F.obj.map (homOfLE h₁).op).hom
        ((F.obj.map (homOfLE h₂).op).hom x) =
      (F.obj.map (homOfLE (h₁.trans h₂)).op).hom x := by
    intro A B C h₁ h₂ x
    change (F.obj.map (homOfLE h₂).op ≫ F.obj.map (homOfLE h₁).op).hom x = _
    rw [← F.obj.map_comp]
    rfl
  have res_id : ∀ {A : Opens Y} (h : A ≤ A) x,
      (F.obj.map (homOfLE h).op).hom x = x := by
    intro A h x
    change (F.obj.map (𝟙 (op A))).hom x = x
    rw [F.obj.map_id]
    rfl
  let resE : ∀ {V W : Opens Y}, W ≤ V → cechSections F U g V →+ cechSections F U g W := fun {V W} hWV =>
    { toFun := fun p => (⟨(p.1.1, fun i =>
        (F.obj.map (homOfLE (inf_le_inf_right (U i) hWV)).op).hom (p.1.2 i)), by
        intro i j
        have k : W ⊓ U i ⊓ U j ≤ V ⊓ U i ⊓ U j :=
          inf_le_inf_right _ (inf_le_inf_right _ hWV)
        have h := congrArg ((F.obj.map (homOfLE k).op).hom) (p.2 i j)
        simp only [map_add, map_zsmul, res_res] at h ⊢
        rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp] at h
        exact h⟩ :
        {x // x ∈ (cechSections F U g W : Set (ℤ × ∀ i, F.obj.obj (op (W ⊓ U i))))}),
      map_zero' := by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun i => ?_)
        exact map_zero _
      map_add' := by
        intro a b
        apply Subtype.ext
        refine Prod.ext rfl (funext fun i => ?_)
        exact map_add _ _ _ }
  { obj := fun V => AddCommGrpCat.of (cechSections F U g V.unop)
    map := fun {V W} h => AddCommGrpCat.ofHom (resE (leOfHom h.unop))
    map_id := by
      intro V
      refine AddCommGrpCat.ext fun p => Subtype.ext (Prod.ext rfl (funext fun i => ?_))
      exact res_id _ _
    map_comp := by
      intro V W Z a b
      refine AddCommGrpCat.ext fun p => Subtype.ext (Prod.ext rfl (funext fun i => ?_))
      exact (res_res _ _ _).symm }



/-! ### Comparison with Mathlib's Čech complex -/


/-! ### The data of the Čech presheaf -/




end HodgeAtoms

