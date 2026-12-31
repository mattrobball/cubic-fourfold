module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_geometry
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_natural
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_sum
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_intersection
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_joint
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_cover_descent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_vertical
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_horizontal
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
variable {W M : StackInGroupoids.{u}} {hM : IsDeligneMumford M}
  {r : ℕ} {Q : StackFiniteLocallyFreeModule M} {N : StackFiniteLocallyFreeModule W}
  (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
  (w : StackInGroupoids.Hom W M)

set_option backward.isDefEq.respectTransparency false
theorem coneSpecialization_zeroCancel (hw : Stack.IsClosedImmersion w)
    (ν : StackConormalSurjection w N)
    (z : StackInGroupoids.Hom W D.total) (hz : z = w.vcomp D.zero)
    (ξ : StackConormalSurjection D.zero Q) (hzero : Stack.IsClosedImmersion D.zero)
    (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) (A.t.vcomp D.proj))
    (m : (map D.zero).obj ((map w).obj A.u) ⟶ schemePointObject A.t)
    (n : (map w).obj A.u ⟶ (map D.proj).obj (schemePointObject A.t))
    (hb : A.immersion = m.base ∧ A.immersion = n.base)
    (f : (Q.pullback ((map w).obj A.u)).dual.obj ⟶ A.immersion.conormal.obj)
    (g : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj)
      (hf : ∀ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          f =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq)
      (hg : ∀ (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          g =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq)
      (Z : A.u.base.Modules) (p q : A.immersion.conormal.obj ⟶ Z)
      (hp : f ≫ p = f ≫ q) (hq : g ≫ p = g ≫ q) : p = q := by
    obtain ⟨x,c,hc,tx⟩ := exists_terminal_arrow_of_isClosedImmersion hzero A.t
    obtain ⟨y,b,hb',ty⟩ := exists_terminal_arrow_of_isClosedImmersion hw (A.t.vcomp D.proj)
    let C : ClosedBaseChangeChart D.zero := ⟨A.T,A.t,x,c,hc,tx⟩
    let B : ClosedBaseChangeChart w := ⟨A.T,A.t.vcomp D.proj,y,b,hb',ty⟩
    obtain ⟨a,ha,-⟩ := (terminal_arrow_iff c).mp tx _ m
    obtain ⟨l,hl,-⟩ := (terminal_arrow_iff b).mp ty _ n
    have s : A.immersion ≫ 𝟙 A.T = a.base ≫ C.immersion :=
      (Category.comp_id _).trans (hb.1.trans (congrArg (fun k => k.base) ha.symm))
    have t : A.immersion ≫ 𝟙 A.T = l.base ≫ B.immersion :=
      (Category.comp_id _).trans (hb.2.trans (congrArg (fun k => k.base) hl.symm))
    refine coneSpecialization_zeroJoint A.immersion C.immersion B.immersion a.base l.base s t
      (coneSpecialization_zeroIntersection D w hw z hz A x c y b) Z p q ?_ ?_
    · have hv := hf C hA a (𝟙 _) (ha.trans (Category.comp_id _).symm) s
      have := ξ.epi C hA
      have := schemeModulesPullback_map_epi a.base (ξ.map C hA)
      rw [← cancel_epi ((Scheme.Modules.pullback a.base).map (ξ.map C hA)),
        ← Category.assoc, ← Category.assoc, ← hv, Category.assoc, Category.assoc, hp]
    · have hv := hg B hs l (𝟙 _) (hl.trans (Category.comp_id _).symm) t
      have := ν.epi B hs
      have := schemeModulesPullback_map_epi l.base (ν.map B hs)
      rw [← cancel_epi ((Scheme.Modules.pullback l.base).map (ν.map B hs)),
        ← Category.assoc, ← Category.assoc, ← hv, Category.assoc, Category.assoc, hq]

theorem coneSpecialization_zeroConormal (hw : Stack.IsClosedImmersion w)
    (ν : StackConormalSurjection w N)
    (z : StackInGroupoids.Hom W D.total) (hz : z = w.vcomp D.zero) :
    let E := stackFiniteLocallyFree_pullback w Q
    let F := stackFiniteLocallyFree_pullback (𝟙 W.toSchPseudofunctor) N
    ∃ (lam : StackConormalSurjection z (stackFiniteLocallyFree_biprod E F))
      (ξ : StackConormalSurjection D.zero Q), BundleVerticalConormal D ξ ∧
    ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z = map w ⋙ map D.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w).obj A.u)).symm ≫
        (map D.proj).map m
      let X := E.pullback A.u
      let Y := F.pullback A.u
      (∀ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) := by
  intro E F
  obtain ⟨ξ, hξ⟩ := exists_bundleVerticalConormal D
  obtain ⟨hzero, hproj⟩ := coneSpecialization_zeroGeometry D
  let e : map z = map w ⋙ map D.zero :=
    (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
  let d : map D.zero ⋙ map D.proj = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  let m := fun A : ClosedBaseChangeChart z => eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
  let n := fun A : ClosedBaseChangeChart z =>
    eqToHom (Functor.congr_obj d ((map w).obj A.u)).symm ≫ (map D.proj).map (m A)
  obtain ⟨hb,hn⟩ := coneSpecialization_zeroArrows D w z hz
  have smooth (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :=
    compositionRepresentableSmooth _ _ hA hproj
  have vert (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :=
    coneSpecialization_zeroComponent hzero ξ A.t hA (m A) A.immersion (hb A).1
  have hor (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :=
    coneSpecialization_zeroComponent hw ν (A.t.vcomp D.proj) (smooth A hA) (n A) A.immersion (hb A).2
  choose f hf using vert
  choose g hg using hor
  have epi (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :=
    coneSpecialization_zeroCancel D w hw ν z hz ξ hzero A hA (smooth A hA)
      (m A) (n A) (hb A) (f A hA) (g A hA) (hf A hA) (hg A hA)
  suffices h : ∃ lam : StackConormalSurjection z (stackFiniteLocallyFree_biprod E F),
      ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let X := E.pullback A.u
      let Y := F.pullback A.u
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA = f A hA ∧
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA = g A hA by
    obtain ⟨lam,hl⟩ := h
    refine ⟨lam, ξ, hξ, ?_⟩
    intro A hA
    constructor
    · intro C hC a b h s
      exact (congrArg (_ ≫ ·) (hl A hA).1).trans (hf A hA C hC a b h s)
    · intro B hB a b h s
      exact (congrArg (_ ≫ ·) (hl A hA).2).trans (hg A hA B hB a b h s)
  refine coneSpecialization_zeroSum z E F f g epi ?_ ?_
  · exact coneSpecialization_zeroVerticalNatural D w z ξ hzero m f hf
      (fun A => (hb A).1) (fun A' A a b h => (hn A' A a b h).1)
  · exact coneSpecialization_zeroHorizontalNatural D w hw ν z hproj n g hg
      (fun A => (hb A).2) (fun A' A a b h => (hn A' A a b h).2)
end HodgeAtoms
