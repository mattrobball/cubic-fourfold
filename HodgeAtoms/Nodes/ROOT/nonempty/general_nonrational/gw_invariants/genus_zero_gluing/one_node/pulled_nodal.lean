module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_deligne_mumford_of_fiberwiseEquiv
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.models.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q

/-- **The curves of a family of stable maps.** The universal prestable curve pulled back to a separated
Deligne–Mumford stack of finite type with a map to the stable maps is a Deligne–Mumford stack and a
proper flat family of nodal curves. -/
theorem PrestableTheory.pulled_isProperNodalFamily {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) {M' B' : StackOver (Spec (.of ℂ))} (hM' : IsSeparatedDMFiniteType M')
    (p' : StackOver.Hom M' B') (g : StackOver.Hom M' (stableMapDMRealization Y n β))
    (b : StackOver.Hom B' T.base)
    (_ : Cell(M'.X, T.B; g.left.vcomp T.p, p'.left.vcomp b.left)) :
    ∃ _ : IsDeligneMumford (twoFibreProductStack p'.left (pulledCurves b.left T.q)),
      IsProperNodalFamily (U := twoFibreProductStack p'.left (pulledCurves b.left T.q)) (M := M'.X)
        fst(p'.left,pulledCurves b.left T.q) := by
  have cell : Cell(M'.X, T.B; g.left.vcomp T.p, p'.left.vcomp b.left) :=
    ‹Cell(M'.X, T.B; g.left.vcomp T.p, p'.left.vcomp b.left)›
  set πh : StackInGroupoids.Hom (twoFibreProductStack T.p T.q)
        (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst T.p T.q with hπh
  set π'h : StackInGroupoids.Hom
        (twoFibreProductStack p'.left (pulledCurves b.left T.q)) M'.X :=
      TauCeti.Stack.twoFiberProduct.fst p'.left (pulledCurves b.left T.q) with
    hπ'h
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) πh :=
    isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian T.p T.q) T.flat
  have hπrepr : IsRepresentableWith (fun _ _ _ => True) πh := by
    refine ⟨hflat.1, hflat.2.1, fun W t => ?_⟩
    obtain ⟨R, -⟩ := hflat.2.2 W t
    exact ⟨R, trivial⟩
  obtain ⟨sq_at, eρ, hpt⟩ := pulledFamilyMap_cartesian T.p T.q p'.left g.left b.left cell
  obtain ⟨sq_at', -⟩ := exists_twoCartesianSquareAt_swap
    (A := twoFibreProductStack p'.left (pulledCurves b.left T.q))
    (f := fst(T.p, T.q)) (g := g.left)
    (k := pulledFamilyMap T.p T.q p'.left g.left b.left cell)
    (p := fst(p'.left, pulledCurves b.left T.q)) sq_at
  have hsq : IsTwoCartesian π'h
      (pulledFamilyMap T.p T.q p'.left g.left b.left cell) g.left πh :=
    ⟨sq_at'.square, sq_at'.apex_eq, sq_at'.fst_heq, sq_at'.snd_heq⟩
  have hDMW : IsDeligneMumford (twoFibreProductStack g.left πh) :=
    twoFibreProductStack_isDeligneMumford g.left πh
      hM'.1 T.theory.hM.isAlgebraicStack T.theory.hU.isAlgebraicStack hπrepr
  obtain ⟨eW, heW⟩ : ∃ eW : StackInGroupoids.Hom
        (twoFibreProductStack p'.left (pulledCurves b.left T.q))
        (twoFibreProductStack g.left πh), eW.IsFiberwiseEquiv := by
    obtain ⟨eW, he, -, -⟩ := exists_apex_equivalence_both_edges hsq
      (stackTwoFibreProductCartesianCell_isTwoCartesian g.left πh)
    exact ⟨eW, (StackInGroupoids.Hom.isFiberwiseEquiv_iff eW).2
      fun W' => he (Opposite.op W')⟩
  have hDM' : IsDeligneMumford
      (twoFibreProductStack p'.left (pulledCurves b.left T.q)) :=
    isDeligneMumford_of_fiberwiseEquiv eW heW hDMW
  exact ⟨hDM', isProperNodalFamily_of_models hM' hsq hflat T.prestableModels⟩

end HodgeAtoms.Stack
