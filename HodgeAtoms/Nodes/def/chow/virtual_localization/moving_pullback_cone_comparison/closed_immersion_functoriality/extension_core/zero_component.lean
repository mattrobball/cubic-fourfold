module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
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

theorem coneSpecialization_zeroPaste {F : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule F)
    {x y z : F.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) (b : y ⟶ z)
    {P R T : Scheme.{u}} {i : x.base ⟶ P} {j : y.base ⟶ R} {k : z.base ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion k] {p : P ⟶ R} {q : R ⟶ T}
    (s : i ≫ p = a.base ≫ j) (t : j ≫ q = b.base ≫ k)
    (u : i ≫ (p ≫ q) = (a ≫ b).base ≫ k)
    {f : (N.pullback x).dual.obj ⟶ i.conormal.obj}
    {g : (N.pullback y).dual.obj ⟶ j.conormal.obj}
    {h : (N.pullback z).dual.obj ⟶ k.conormal.obj}
    (ht : δ(N,b).hom ≫ g = (pullback b.base).map h ≫ conormalSquareMap t) :
    δ(N,a).hom ≫ f = (pullback a.base).map g ≫ conormalSquareMap s ↔
      δ(N,a ≫ b).hom ≫ f = (pullback (a ≫ b).base).map h ≫ conormalSquareMap u := by
  have hu : i ≫ (p ≫ q) = (a.base ≫ b.base) ≫ k := u
  change _ ↔ (dualPullbackIsoOfIso (a.base ≫ b.base) _ _
    (stackFiniteLocallyFree_trans N (a ≫ b))).hom ≫ f =
    (pullback (a.base ≫ b.base)).map h ≫ conormalSquareMap hu
  rw [dualPullbackIsoOfIso_trans_comp, Category.assoc, Category.assoc,
    ← cancel_epi ((pullbackComp a.base b.base).hom.app (N.pullback z).dual.obj),
    Iso.hom_inv_id_app_assoc, ← NatTrans.naturality_assoc,
    ← conormalSquareMap_pasting t s hu]
  rw [← cancel_epi ((pullback a.base).map δ(N,b).hom), ← Category.assoc _ ((pullback a.base).map g),
    ← Functor.map_comp, ht, Functor.map_comp, Category.assoc _ ((pullback a.base).map (conormalSquareMap t)), Functor.comp_map]

theorem coneSpecialization_zeroComponent {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} (hi : Stack.IsClosedImmersion i)
    {N : StackFiniteLocallyFreeModule F} (ν : StackConormalSurjection i N)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    {x : F.toSchPseudofunctor.CoGrothendieck} (m : (map i).obj x ⟶ schemePointObject t)
    (j : x.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion j] (hj : j = m.base) :
    ∃ f : (N.pullback x).dual.obj ⟶ j.conormal.obj,
      ∀ (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : x ⟶ A.u) (b : schemePointObject t ⟶ schemePointObject A.t)
        (_ : (map i).map a ≫ A.arrow = m ≫ b)
        (sq : j ≫ b.base = a.base ≫ A.immersion),
      δ(N,a).hom ≫ f = (pullback a.base).map (ν.map A hA) ≫ conormalSquareMap sq := by
  obtain ⟨y,c,hc,hy⟩ := exists_terminal_arrow_of_isClosedImmersion hi t
  let C : ClosedBaseChangeChart i := ⟨T,t,y,c,hc,hy⟩
  obtain ⟨l,hl,-⟩ := (terminal_arrow_iff c).mp hy x m
  have s : j ≫ 𝟙 T = l.base ≫ C.immersion := by
    rw [Category.comp_id, hj]
    exact congrArg (fun k => k.base) hl.symm
  let g := ν.map C ht
  refine ⟨δ(N,l).inv ≫ (pullback l.base).map g ≫ conormalSquareMap s, ?_⟩
  intro A hA a b e sq
  obtain ⟨r,hr,-⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian y (c ≫ b)
  have ha : a = l ≫ r := by
    obtain ⟨d,_,hd⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian x (m ≫ b)
    exact (hd a e).trans (hd (l ≫ r) (by change (map i).map (l ≫ r) ≫ A.arrow = m ≫ b; rw [Functor.map_comp, Category.assoc, hr,
      ← Category.assoc, hl])).symm
  subst a
  have pb : IsPullback C.immersion r.base b.base A.immersion :=
    (isPullback_of_terminal_arrows A.arrow A.cartesian c hy b r hr.symm).flip
  have ht' := (ν.naturality C A ht hA r b hr pb).symm
  rw [conormalCartesianMap_eq_conormalSquareMap] at ht'
  have u : j ≫ (𝟙 T ≫ b.base) = (l ≫ r).base ≫ A.immersion := by rw [Category.id_comp]; exact sq
  have z := (coneSpecialization_zeroPaste N l r s pb.w u ht'
    (f := δ(N,l).inv ≫ (pullback l.base).map g ≫ conormalSquareMap s)).mp
      (Iso.hom_inv_id_assoc _ _)
  simp only [Category.id_comp] at z
  exact z

end HodgeAtoms
