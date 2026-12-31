module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_component
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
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
variable {W M : StackInGroupoids.{u}} {hM : IsDeligneMumford M}
  {r : ℕ} {Q : StackFiniteLocallyFreeModule M} {N : StackFiniteLocallyFreeModule W}
  (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
  (w : StackInGroupoids.Hom W M)


theorem coneSpecialization_zeroIntersection (hw : Stack.IsClosedImmersion w)
    (z : StackInGroupoids.Hom W D.total) (hz : z = w.vcomp D.zero)
    (A : ClosedBaseChangeChart z)
    (x : M.toSchPseudofunctor.CoGrothendieck)
    (c : (map D.zero).obj x ⟶ schemePointObject A.t)
    (y : W.toSchPseudofunctor.CoGrothendieck)
    (b : (map w).obj y ⟶ (map D.proj).obj (schemePointObject A.t))
    (S : Scheme.{u}) (f : S ⟶ A.T)
    (hc : ∃ g : S ⟶ x.base, g ≫ c.base = f)
    (hb : ∃ g : S ⟶ y.base, g ≫ b.base = f) :
    ∃ g : S ⟶ A.u.base, g ≫ A.immersion = f := by
  obtain ⟨g,hg⟩ := hc
  obtain ⟨l,hl⟩ := hb
  let Y := Pseudofunctor.CoGrothendieck.domainCartesianLift (F := W.toSchPseudofunctor) y.fiber l
  let a : Y ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber l
  obtain ⟨k,hk,-⟩ := StackBigFlatSite.factor_over _ M.isGroupoid
    ((map w).map a ≫ b) ((map D.proj).map c) g (hg.trans hl.symm)
  have aux {X : StackInGroupoids.{u}} {x y : X.toSchPseudofunctor.CoGrothendieck} (h : x = y) :
      (eqToHom h).base = eqToHom (congrArg (fun z => z.base) h) := by subst h; rfl
  have cb {X : StackInGroupoids.{u}} {x y z : X.toSchPseudofunctor.CoGrothendieck}
      (a : x ⟶ y) (b : y ⟶ z) : (a ≫ b).base = a.base ≫ b.base := rfl
  have d : map D.zero ⋙ map D.proj = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  let v : (map w).obj Y ⟶ x := k ≫ eqToHom (Functor.congr_obj d x)
  have hv : v.base = g := by
    unfold v
    rw [cb, aux]
    exact (Category.comp_id k.base).trans hk
  have e : map z = map w ⋙ map D.zero :=
    (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
  let m : (map z).obj Y ⟶ schemePointObject A.t :=
    eqToHom (Functor.congr_obj e Y) ≫ (map D.zero).map v ≫ c
  obtain ⟨t,ht,-⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian Y m
  refine ⟨t.base, (congrArg (fun u => u.base) ht).trans ?_⟩
  unfold m
  rw [cb, aux]
  exact (Category.id_comp (v.base ≫ c.base)).trans ((congrArg (· ≫ c.base) hv).trans hg)

end HodgeAtoms
