module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_component
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "δ(" Q "," f ")" => dualPullbackIsoOfIso ((f).base)
  _ _ (stackFiniteLocallyFree_trans Q f)

theorem coneSpecialization_zeroNatural {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hi : Stack.IsClosedImmersion i)
    {N : StackFiniteLocallyFreeModule F} (ν : StackConormalSurjection i N)
    {T T' : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X)
    (t' : StackInGroupoids.Hom (schemeStack T') X)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    {x x' : F.toSchPseudofunctor.CoGrothendieck}
    (m : (map i).obj x ⟶ schemePointObject t) (m' : (map i).obj x' ⟶ schemePointObject t')
    (j : x.base ⟶ T) (j' : x'.base ⟶ T')
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsClosedImmersion j']
    (hj : j = m.base)
    {f : (N.pullback x).dual.obj ⟶ j.conormal.obj}
    {g : (N.pullback x').dual.obj ⟶ j'.conormal.obj}
    (hf : ∀ (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : x ⟶ A.u) (b : schemePointObject t ⟶ schemePointObject A.t)
      (_ : (map i).map a ≫ A.arrow = m ≫ b) (sq : j ≫ b.base = a.base ≫ A.immersion),
      δ(N,a).hom ≫ f = (pullback a.base).map (ν.map A hA) ≫ conormalSquareMap sq)
    (hg : ∀ (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : x' ⟶ A.u) (b : schemePointObject t' ⟶ schemePointObject A.t)
      (_ : (map i).map a ≫ A.arrow = m' ≫ b) (sq : j' ≫ b.base = a.base ≫ A.immersion),
      δ(N,a).hom ≫ g = (pullback a.base).map (ν.map A hA) ≫ conormalSquareMap sq)
    (a : x' ⟶ x) (b : schemePointObject t' ⟶ schemePointObject t)
    (e : (map i).map a ≫ m = m' ≫ b) (s : IsPullback j' a.base b.base j) :
    (pullback a.base).map f ≫ conormalCartesianMap s = δ(N,a).hom ≫ g := by
  obtain ⟨y,c,hc,hy⟩ := exists_terminal_arrow_of_isClosedImmersion hi t
  let C : ClosedBaseChangeChart i := ⟨T,t,y,c,hc,hy⟩
  obtain ⟨l,hl,-⟩ := (terminal_arrow_iff c).mp hy x m
  have u : j ≫ 𝟙 T = l.base ≫ C.immersion := by
    rw [Category.comp_id, hj]
    exact congrArg (fun k => k.base) hl.symm
  have v : j' ≫ (b.base ≫ 𝟙 T) = (a ≫ l).base ≫ C.immersion := by
    change _ = (a.base ≫ l.base) ≫ _
    rw [Category.assoc, ← u, ← Category.assoc, s.w, Category.assoc]
  have h := hf C ht l (𝟙 _) (hl.trans (Category.comp_id _).symm) u
  rw [conormalCartesianMap_eq_conormalSquareMap]
  apply Eq.symm
  apply (coneSpecialization_zeroPaste N a l s.w u v h).mpr
  exact hg C ht (a ≫ l) (b ≫ 𝟙 _) (by
    change (map i).map (a ≫ l) ≫ c = _
    rw [Functor.map_comp, Category.assoc, hl, e, Category.comp_id]) v
end HodgeAtoms
