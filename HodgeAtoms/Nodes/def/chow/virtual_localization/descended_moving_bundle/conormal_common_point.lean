module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.common_smooth_point_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext

/-!
# Values of a conormal surjection at a common point of two charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

theorem StackConormalSurjection.pullback_eq_of_common_refinement {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {N : StackFiniteLocallyFreeModule F}
    (Q : StackConormalSurjection f N)
    {x p : F.toSchPseudofunctor.CoGrothendieck} {y z : X.toSchPseudofunctor.CoGrothendieck}
    {k : x.base ⟶ y.base} {j : p.base ⟶ z.base}
    [AlgebraicGeometry.IsClosedImmersion k] [AlgebraicGeometry.IsClosedImmersion j]
    {ι₀ : (CoGrothendieck.map f).obj x ⟶ y} {γ : (CoGrothendieck.map f).obj p ⟶ z}
    (hγ : γ.base = j) {u : p ⟶ x} {e : z ⟶ y}
    (eu : (CoGrothendieck.map f).map u ≫ ι₀ = γ ≫ e)
    (su : IsPullback j u.base e.base k)
    (D : ClosedBaseChangeChart f) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    {t : p ⟶ D.u} {w : z ⟶ schemePointObject D.t}
    (et : (CoGrothendieck.map f).map t ≫ D.arrow = γ ≫ w)
    (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    {a : x ⟶ A.u} {b : y ⟶ schemePointObject A.t}
    (ea : (CoGrothendieck.map f).map a ≫ A.arrow = ι₀ ≫ b)
    (sa : IsPullback k a.base (show y.base ⟶ A.T from b.base) A.immersion)
    (l : schemePointObject D.t ⟶ schemePointObject A.t) (el : w ≫ l = e ≫ b) :
    ∃ st : IsPullback j t.base (show z.base ⟶ D.T from w.base) D.immersion,
    (dualPullbackIsoOfIso u.base (N.pullback x) (N.pullback p)
      (stackFiniteLocallyFree_trans N u)).inv ≫ (Scheme.Modules.pullback u.base).map
        ((dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback x)
          (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map (Q.map A hA) ≫ conormalCartesianMap sa) ≫
      conormalCartesianMap su =
    (dualPullbackIsoOfIso t.base (N.pullback D.u) (N.pullback p)
      (stackFiniteLocallyFree_trans N t)).inv ≫
      (Scheme.Modules.pullback t.base).map (Q.map D hD) ≫ conormalCartesianMap st := by
  obtain ⟨d, ed, _⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian D.u (D.arrow ≫ l)
  have sd : IsPullback D.immersion d.base (show D.T ⟶ A.T from l.base) A.immersion :=
    (isPullback_of_terminal_arrows A.arrow A.cartesian D.arrow D.cartesian l d ed.symm).flip
  obtain ⟨m, _, unique⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian p (γ ≫ e ≫ b)
  have eq : u ≫ a = t ≫ d := by
    refine (unique _ ?_).trans (unique _ ?_).symm
    · dsimp only
      rw [Functor.map_comp, Category.assoc, ea, ← Category.assoc, eu, Category.assoc]
    · dsimp only
      rw [Functor.map_comp, Category.assoc, ed, ← Category.assoc, et, Category.assoc, el]
  have he : e.base ≫ (show y.base ⟶ A.T from b.base) =
      (show z.base ⟶ D.T from w.base) ≫ (show D.T ⟶ A.T from l.base) :=
    congrArg (fun h : z ⟶ schemePointObject A.t => h.base) el.symm
  have ht : u.base ≫ a.base = t.base ≫ d.base := congrArg (fun h => h.base) eq
  have st : IsPullback j t.base (show z.base ⟶ D.T from w.base) D.immersion := by
    have s := su.paste_vert sa
    rw [ht, he] at s
    have hh : γ.base ≫ (show z.base ⟶ D.T from w.base) = t.base ≫ D.immersion :=
      congrArg (fun h => h.base) et.symm
    exact IsPullback.of_bot s ((congrArg (· ≫ (show z.base ⟶ D.T from w.base)) hγ.symm).trans hh) sd
  refine ⟨st, ?_⟩
  have h := dual_to_conormal_pullback_comp N (i := A.immersion) t d sd st (u ≫ a)
    eq he (su.paste_vert sa) (Q.map A hA)
  rw [Q.naturality D A hD hA d l ed sd, Iso.inv_hom_id_assoc] at h
  exact (dual_to_conormal_pullback_comp N (i := A.immersion) u a sa su (u ≫ a) rfl
    (show e.base ≫ (show y.base ⟶ A.T from b.base) = _ from rfl) (su.paste_vert sa)
    (Q.map A hA)).trans h.symm

/-- Let `Q` be a conormal surjection of a closed immersion `f`, and let `ιx` be an arrow over a closed
immersion from the image of a test point `x` to a test point `y`. If `ιx` is the base change of two smooth
charts `A` and `B` of `f` along arrows from `x` and `y`, then the pullbacks to `x` of the values of `Q` on
`A` and `B` are equal. The point `y` need not be smooth over the target. -/
theorem StackConormalSurjection.pullback_eq_of_common_point {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hf : Stack.IsClosedImmersion f)
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection f N)
    {x : F.toSchPseudofunctor.CoGrothendieck} {y : X.toSchPseudofunctor.CoGrothendieck}
    (ιx : (Pseudofunctor.CoGrothendieck.map f).obj x ⟶ y)
    {k : x.base ⟶ y.base} (hk : ιx.base = k) [AlgebraicGeometry.IsClosedImmersion k]
    (A B : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (a : x ⟶ A.u) (a' : y ⟶ schemePointObject A.t)
    (ha : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = ιx ≫ a')
    (sqa : IsPullback k (show x.base ⟶ A.u.base from a.base)
      (show y.base ⟶ A.T from a'.base) A.immersion)
    (b : x ⟶ B.u) (b' : y ⟶ schemePointObject B.t)
    (hb : (Pseudofunctor.CoGrothendieck.map f).map b ≫ B.arrow = ιx ≫ b')
    (sqb : IsPullback k (show x.base ⟶ B.u.base from b.base)
      (show y.base ⟶ B.T from b'.base) B.immersion) :
    (dualPullbackIsoOfIso (show x.base ⟶ A.u.base from a.base) (N.pullback A.u) (N.pullback x) (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show x.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫ conormalCartesianMap sqa =
      (dualPullbackIsoOfIso (show x.base ⟶ B.u.base from b.base) (N.pullback B.u) (N.pullback x) (stackFiniteLocallyFree_trans N b)).inv ≫
          (Scheme.Modules.pullback (show x.base ⟶ B.u.base from b.base)).map (Q.map B hB) ≫ conormalCartesianMap sqb := by
  obtain ⟨D, l, r, z, e, w, hD, he, hs, el, er⟩ :=
    common_smooth_point_chart hf A B hA hB a' b'
  let p := CoGrothendieck.domainCartesianLift x.fiber (pullback.fst k e.base)
  let u : p ⟶ x := CoGrothendieck.cartesianLift x.fiber (pullback.fst k e.base)
  let j : p.base ⟶ z.base := pullback.snd k e.base
  have : AlgebraicGeometry.IsClosedImmersion j :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion (pullback.snd k e.base))
  have su : IsPullback j u.base e.base k := (IsPullback.of_hasPullback k e.base).flip
  obtain ⟨γ, hγ, eu⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    ((CoGrothendieck.map f).map u ≫ ιx) e j
    (su.w.trans (congrArg (u.base ≫ ·) hk.symm))
  obtain ⟨t, et, _⟩ := (terminal_arrow_iff D.arrow).mp D.cartesian p (γ ≫ w)
  obtain ⟨st, h₁⟩ := StackConormalSurjection.pullback_eq_of_common_refinement Q hγ eu.symm su D hD et A hA ha sqa l el
  obtain ⟨_, h₂⟩ := StackConormalSurjection.pullback_eq_of_common_refinement Q hγ eu.symm su D hD et B hB hb sqb r er
  have : Flat u.base := inferInstanceAs (Flat (pullback.fst k e.base))
  have : Surjective u.base := inferInstanceAs (Surjective (pullback.fst k e.base))
  have : IsIso (conormalCartesianMap su) := relativeAmbientDifferenceFlatConormalIso su
  refine hom_ext_of_flat_family_addCompose (X := fun _ : PUnit.{u+1} => p.base)
    (fun _ => u.base) (fun s => ⟨PUnit.unit, u.base.surjective s⟩) _ _ (fun _ => ?_)
  exact (cancel_mono (conormalCartesianMap su)).mp ((cancel_epi
    (dualPullbackIsoOfIso u.base (N.pullback x) (N.pullback p)
      (stackFiniteLocallyFree_trans N u)).inv).mp (h₁.trans h₂.symm))

end HodgeAtoms
