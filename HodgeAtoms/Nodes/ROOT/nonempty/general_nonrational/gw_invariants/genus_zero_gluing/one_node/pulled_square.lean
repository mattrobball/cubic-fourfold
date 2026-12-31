module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cube
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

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


/-- The universal prestable curve is representable and flat. -/
theorem PrestableTheory.flat {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) : IsRepresentableWith (HoldsViaSome @Flat) T.q := by
  have h1 := T.universal (fun {D E} (p) (q) =>
    (D = T.B ∧ E = T.C) ∧ HEq p T.p ∧ HEq q T.q)
    ⟨⟨rfl, rfl⟩, HEq.rfl, HEq.rfl⟩
  rw [stableMapUniversalSquareWith_eq] at h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, _,
    ⟨hB, hC⟩, _, he⟩ := h1
  have trans : ∀ {B C : StackInGroupoids.{0}} (q : StackInGroupoids.Hom C B),
      IsRepresentableWith (HoldsViaSome @Flat) q → B = T.B → C = T.C → HEq q T.q →
      IsRepresentableWith (HoldsViaSome @Flat) T.q := by
    intro B C q h hB hC he
    cases hB
    cases hC
    cases eq_of_heq he
    exact h
  exact trans _ hq hB hC he

/-- The universal family pulls back along any map over the prestable base.
The second projection cell is compatible with the first one. -/
theorem pulledFamilyMap_cartesian {M B C M' B' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (p' : StackInGroupoids.Hom M' B') (g : StackInGroupoids.Hom M' M)
    (b : StackInGroupoids.Hom B' B) (c : Cell(M', B; g.vcomp p, p'.vcomp b)) :
    let q' := pulledCurves b q
    let iC := snd(b,q)
    let θ := pulledFamilyMap p q p' g b c
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p' q').toSchPseudofunctor)
          fst(p,q) g θ fst(p',q'))
      (eρ : Cell(twoFibreProductStack p' q', C; θ ≫ snd(p,q), snd(p',q') ≫ iC)),
      ∀ T x,
        (p.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (c.hom.as.app T).toNatTrans.app (((fst(p',q')).app T).toFunctor.obj x) ≫
            (b.app T).toFunctor.map (((twoFibreProductComm p' q').hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            ((twoFibreProductComm b q).inv.as.app T).toNatTrans.app
              (((snd(p',q')).app T).toFunctor.obj x) := by
  intro q' iC θ
  obtain ⟨hc, hd⟩ := exists_twoCartesianSquareAt_swap
    (A := twoFibreProductStack b q) (f := b) (g := q)
    (k := q') (p := iC)
    (TwoCartesianSquareAt.mk (stackTwoFibreProductCartesianSquare b q) rfl HEq.rfl HEq.rfl)
  rw [cartesianSquareCell_eq_comm (TwoCartesianSquareAt.mk _ _ _ _), TwoCartesianSquareAt.comm_mk_self,
    (stackTwoFibreProductCartesianCell b q).2.2.2.2.1] at hd
  have cube := twoCartesianSquareAt_cubeFirst p q p' q' g iC b c
    (twoFibreProductComm b q).symm hc hd
  rw [twoFiberProductCubeMap_def, twoFiberProductCubeCell_def] at cube
  obtain ⟨sq, eρ, hpt, -⟩ := cube
  exact ⟨sq, eρ, hpt⟩

end HodgeAtoms.Stack
