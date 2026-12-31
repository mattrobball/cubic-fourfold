module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.conormal_chart_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_cover_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_compare_paths

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

attribute [local irreducible] AlgebraicGeometry.Scheme.Modules.pullbackComp
  AlgebraicGeometry.Scheme.Modules.pullbackCongr HodgeAtoms.Stack.dualPullbackIsoOfIso

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false



/-- Equality can be tested after normalized pullback along a smooth cover. -/
theorem conormal_cover_detect {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (N : StackFiniteLocallyFreeModule F)
    {B A : ClosedBaseChangeChart f} {a : B.u ⟶ A.u}
    {b : schemePointObject B.t ⟶ schemePointObject A.t}
    (sq : IsPullback B.immersion a.base b.base A.immersion)
    (hs : Smooth b.base) (ht : Surjective b.base)
    {x y : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj}
    (h : (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
        (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map x ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
        (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map y ≫ conormalCartesianMap sq) : x = y := by
  have ha := smooth_surjective_fst_of_isPullback sq.flip
  have : Smooth a.base := ha.1
  have : Surjective a.base := ha.2
  have : IsIso (conormalCartesianMap sq) := relativeAmbientDifferenceFlatConormalIso sq
  have : (N.pullback A.u).dual.obj.IsQuasicoherent := inferInstance
  have : A.immersion.conormal.obj.IsQuasicoherent := A.immersion.conormal.property
  apply pullback_map_injective_of_fpqc_singleton a.base
    (sieve_ofArrows_singleton_mem_fpqc_of_smooth _)
  exact (cancel_mono (conormalCartesianMap sq)).mp ((cancel_epi
    (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N a)).inv).mp h)

/-- On every smooth chart there is a map from the dual of `N` to the conormal sheaf which
pulls back to the given surjections on every good chart mapping to it, and
which is an epimorphism. -/
theorem exists_conormalMap_of_cover {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X}
    (N : StackFiniteLocallyFreeModule F) (good : ClosedBaseChangeChart f → Prop)
    (pull : ∀ (B A : ClosedBaseChangeChart f) (_ : good A)
      (b : schemePointObject B.t ⟶ schemePointObject A.t), Smooth (show B.T ⟶ A.T from b.base) →
        good B)
    (cover : ∀ A : ClosedBaseChangeChart f, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ∃ (B : ClosedBaseChangeChart f) (_ : good B)
        (b : schemePointObject B.t ⟶ schemePointObject A.t),
        Smooth (show B.T ⟶ A.T from b.base) ∧ Surjective (show B.T ⟶ A.T from b.base))
    (q : ∀ A : ClosedBaseChangeChart f, good A → ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (epi : ∀ A hA, Epi (q A hA))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : good B) (hA : good A) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB) :
    ∀ (A : ClosedBaseChangeChart f)
      (_hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      ∃ qA : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj,
        (∀ (B : ClosedBaseChangeChart f) (hB : good B)
          (b : schemePointObject B.t ⟶ schemePointObject A.t)
          (a : B.u ⟶ A.u)
          (_hcomm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
          (sq : IsPullback B.immersion a.base b.base A.immersion),
          (Scheme.Modules.pullback a.base).map qA ≫ conormalCartesianMap sq =
            (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
              (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB) ∧
        Epi qA := by
    intro A hA
    obtain ⟨B0, hB0, b0, hb0sm, hb0surj⟩ := cover A hA
    obtain ⟨a0, ha0comm, -⟩ := exists_chartMap_of_pointMap b0
    obtain ⟨qA, hqAfac0, hEpiA⟩ := conormalMap_descend_factor N good pull q epi natural hB0
      ha0comm hb0sm hb0surj
    have sq0 : IsPullback B0.immersion a0.base b0.base A.immersion :=
      isPullback_chartMap ha0comm
    refine ⟨qA, ?_, hEpiA⟩
    intro B hB b a hcomm sq
    refine (exists_commonClosedBaseChangeChart b b0 a a0 hcomm ha0comm sq sq0).elim
      fun D h => h.elim fun u h => h.elim fun t h => h.elim fun v h => h.elim fun w h => ?_
    have eu := h.1
    have et := h.2.1
    have su := h.2.2.1
    have st := h.2.2.2.1
    have : Smooth b0.base := hb0sm
    have : Surjective b0.base := hb0surj
    have hv := smooth_surjective_fst_of_isPullback h.2.2.2.2.2.1
    have hD := pull D B hB v hv.1
    apply (cancel_epi (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N a)).inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply conormal_cover_detect N (B := D) (A := B) (a := u) (b := v) su hv.1 hv.2
    have k := conormal_compare_paths N (B := D) (A := B) (D := B0) (C := A)
      (u := u) (v := v) (t := t) (w := w) (a := a) (b := b) (d := a0) (l := b0)
      eu su et st hcomm sq ha0comm sq0 h.2.2.2.2.2.2.2.1.symm qA (q B0 hB0) hqAfac0
    rw [natural D B0 hD hB0 t w et st, Iso.inv_hom_id_assoc] at k
    rw [k, natural D B hD hB u v eu su, Iso.inv_hom_id_assoc]

theorem exists_stackConormalSurjection_of_local {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hf : Stack.IsClosedImmersion f)
    (N : StackFiniteLocallyFreeModule F) (good : ClosedBaseChangeChart f → Prop)
    (smooth : ∀ A, good A → IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (pull : ∀ (B A : ClosedBaseChangeChart f) (_ : good A)
      (b : schemePointObject B.t ⟶ schemePointObject A.t), Smooth (show B.T ⟶ A.T from b.base) →
        good B)
    (cover : ∀ A : ClosedBaseChangeChart f, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ∃ (B : ClosedBaseChangeChart f) (_ : good B)
        (b : schemePointObject B.t ⟶ schemePointObject A.t),
        Smooth (show B.T ⟶ A.T from b.base) ∧ Surjective (show B.T ⟶ A.T from b.base))
    (q : ∀ A : ClosedBaseChangeChart f, good A → ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (epi : ∀ A hA, Epi (q A hA))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : good B) (hA : good A) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB) :
    ∃ Q : StackConormalSurjection f N, ∀ A (hA : good A), Q.map A (smooth A hA) = q A hA := by
  clear hf
  have key' := exists_conormalMap_of_cover N good pull cover q epi natural
  choose mapQ hmap using key'
  refine ⟨{ map := mapQ, epi := fun A hA => (hmap A hA).2, naturality := ?_ }, ?_⟩
  · intro A' A hA' hA a b hcomm sq
    obtain ⟨B0, hB0, b0, hb0sm, hb0surj⟩ := cover A' hA'
    obtain ⟨a0, ha0comm, -⟩ := exists_chartMap_of_pointMap b0
    have sq0 : IsPullback B0.immersion a0.base b0.base A'.immersion :=
      isPullback_chartMap ha0comm
    have hcomm0A : (Pseudofunctor.CoGrothendieck.map f).map (a0 ≫ a) ≫ A.arrow =
        B0.arrow ≫ (b0 ≫ b) := by
      rw [Functor.map_comp, Category.assoc, hcomm, ← Category.assoc, ha0comm, Category.assoc]
    have sq0A : IsPullback B0.immersion (a0 ≫ a).base (b0 ≫ b).base A.immersion :=
      isPullback_chartMap hcomm0A
    apply (cancel_epi (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
      (stackFiniteLocallyFree_trans N a)).inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply conormal_cover_detect N (B := B0) (A := A') (a := a0) (b := b0) sq0 hb0sm hb0surj
    have k := dual_to_conormal_pullback_comp N (i := A.immersion) (i'' := B0.immersion)
      a0 a sq sq0 (a0 ≫ a) rfl (show (b0 ≫ b).base = b0.base ≫ b.base from rfl)
      sq0A (mapQ A hA)
    rw [k, (hmap A hA).1 B0 hB0 (b0 ≫ b) (a0 ≫ a) hcomm0A sq0A, Iso.inv_hom_id_assoc,
      (hmap A' hA').1 B0 hB0 b0 a0 ha0comm sq0, Iso.inv_hom_id_assoc]
  · intro A hA
    change mapQ A (smooth A hA) = q A hA
    obtain ⟨B, hB, b, hs, ht⟩ := cover A (smooth A hA)
    obtain ⟨a, e, -⟩ := exists_chartMap_of_pointMap b
    have sq : IsPullback B.immersion a.base b.base A.immersion := isPullback_chartMap e
    apply conormal_cover_detect N (B := B) (A := A) (a := a) (b := b) sq hs ht
    rw [(hmap A (smooth A hA)).1 B hB b a e sq, natural B A hB hA a b e sq]

end HodgeAtoms
