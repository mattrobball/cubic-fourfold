module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_cell_cube.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

/-- Maps to a fibre product of schemes over a stack have at most one two-cell. -/
theorem affineObstruction_product_thin {T U : Scheme.{u}} {S : SchPseudofunctor.{u}}
    (f : Rep T ⟶ S) (g : Rep U ⟶ S) (K : SchPseudofunctor.{u})
    (x y : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) (μ ν : x ⟶ y) :
    μ = ν := by
  obtain ⟨μ⟩ := μ
  obtain ⟨ν⟩ := ν
  congr 1
  apply Pseudofunctor.StrongTrans.Modification.ext
  funext A
  apply Cat.Hom₂.ext
  ext z
  apply CategoricalPullback.Hom.ext
  · exact Subsingleton.elim (α := (((((x.app A).toFunctor.obj z).fst).down : Discrete (A.as.unop ⟶ T)) ⟶
      ((((y.app A).toFunctor.obj z).fst).down : Discrete (A.as.unop ⟶ T)))) _ _
  · exact Subsingleton.elim (α := (((((x.app A).toFunctor.obj z).snd).down : Discrete (A.as.unop ⟶ U)) ⟶
      ((((y.app A).toFunctor.obj z).snd).down : Discrete (A.as.unop ⟶ U)))) _ _

set_option hygiene false in
set_option quotPrecheck false in

local notation "Fst" q:max => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" q:max => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q

/-- Over a scheme, compatible identifications of the two projections
suffice to compare diagonal squares when the first target has thin fibres. -/
theorem affineObstruction_pair_cube
    {T : Scheme.{u}} {Y Z D A A' C C' : SchPseudofunctor.{u}} (q : Y ⟶ Rep T)
    (ht : ∀ (x y : C ⟶ Y) (μ ν : x ⟶ y), μ = ν)
    {δ : Y ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q}
    {δ' : Z ⟶ D} {m : Z ⟶ Y} {n : D ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q}
    (ε : m ≫ δ ≅ δ' ≫ n)
    {i : A ⟶ A'} {j : C ⟶ C'} {a : C ⟶ A} {b : C' ⟶ A'} (ew : a ≫ i ≅ j ≫ b)
    {t : A ⟶ Y} {k : A' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q} (σ : t ≫ δ ≅ i ≫ k)
    {s : C ⟶ Z} {l : C' ⟶ D} (τ : s ≫ δ' ≅ j ≫ l)
    (Θ : s ≫ m ≅ a ≫ t)
    (μ : (l ≫ n) ≫ Fst q ≅ (b ≫ k) ≫ Fst q)
    (ν : (l ≫ n) ≫ Snd q ≅ (b ≫ k) ≫ Snd q) :
    ∃ β : l ≫ n ≅ b ≫ k, TwoCellCubeCommutes (B := SchPseudofunctor.{u}) ε ew σ τ Θ β := by
  obtain ⟨β, -, -⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u, u + 1} q q) (μA := μ) (μB := ν)
    (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u}) q q C').2
    (schemeStack_twoCell_eq C' _ _ _ _)
  refine ⟨β, (twoCellCubeCommutes_iff (B := SchPseudofunctor.{u}) ε ew σ τ Θ β).mpr ?_⟩
  apply Iso.ext
  have hh : ∀ (x y : C ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q) (u v : x ⟶ y), u = v := by
    intro x y u v
    have hu := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u}) q q C).2
      x y (u ▷ Fst q) (u ▷ Snd q) (schemeStack_twoCell_eq C _ _ _ _)
    exact hu.unique ⟨rfl, rfl⟩ ⟨ht _ _ _ _, ht _ _ _ _⟩
  exact hh _ _ _ _

end HodgeAtoms.Stack
