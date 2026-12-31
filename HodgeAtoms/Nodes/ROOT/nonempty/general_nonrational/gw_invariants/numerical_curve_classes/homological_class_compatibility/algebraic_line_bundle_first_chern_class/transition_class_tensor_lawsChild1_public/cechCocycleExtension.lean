module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Oka.Topology.Sheaves.Cohomology.Cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCocyclePresheafData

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



/-- In an arbitrary common universe `u`, the short complex `F → E_g → ℤ_Y` of sheaves of abelian
groups attached to a Čech 1-cochain `g_ij ∈ F(U_i ∩ U_j)`: `E_g` is the sheafification of the
presheaf of pairs `(n, (s_i)_i)` with
`n ∈ ℤ`, `s_i ∈ F(V ∩ U_i)` and `s_j - s_i = n • g_ij` on `V ∩ U_i ∩ U_j`, the first map is
`t ↦ (0, (t|)_i)` and the second map is `(n, s) ↦ n` into the constant sheaf `ℤ_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1"]
noncomputable def cechCocycleExtension {Y : Type u} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u})
    {ι : Type u} (U : ι → Opens Y)
    (g : CechCochain (X := TopCat.of Y) U F.obj 1) :
    ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{u}) :=
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let pack := cechCocyclePresheafData F U g
  let P := pack.presheaf
  let α := pack.incl
  let β := pack.degree
  let lift : F.obj ⟶ F.obj ⋙ AddCommGrpCat.uliftFunctor.{u, u} :=
    { app := fun V => AddCommGrpCat.ofHom AddEquiv.ulift.symm.toAddMonoidHom
      naturality := by intro V W h; rfl }
  let f : F ⟶ (presheafToSheaf J AddCommGrpCat.{u}).obj P :=
    ObjectProperty.homMk (lift ≫ α ≫ toSheafify J P)
  let g' : (presheafToSheaf J AddCommGrpCat.{u}).obj P ⟶
      (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    (presheafToSheaf J AddCommGrpCat.{u}).map β
  ShortComplex.mk f g' (by
    apply Sheaf.hom_ext
    change lift ≫ (α ≫ (toSheafify J P ≫ sheafifyMap J β)) = 0
    rw [← toSheafify_naturality, ← Category.assoc, ← Category.assoc]
    change (lift ≫ (pack.incl ≫ pack.degree)) ≫
      toSheafify J ((Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))) = 0
    rw [pack.incl_degree]
    simp)

end HodgeAtoms

