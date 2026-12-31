module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.regular_parameter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_parameter
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.rees_coordinates
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open IntegralSubstack

/-- A test point on the closure factors through a regular family on the top Rees
chart when the closure projects into the centre. -/
theorem StackDeformationSpace.exists_regular_rees_family {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (L : IntegralClosedSubstack D.total) (hn : ¬ L.W ≤ D.zero)
    (hl : ∀ (P : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op P⟩),
      L.W.objects.prop _ x → ∃ y : W.X.toSchPseudofunctor.obj ⟨op P⟩, Nonempty
        ((w.left.app _).toFunctor.obj y ≅ (D.projection.left.app _).toFunctor.obj x))
    {T U : Scheme.{u}} [IsAffine T] (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (b : T ⟶ B) (t : StackInGroupoids.Hom (schemeStack T) Z.X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (hj : IsTwoCartesian j (schemeStackMap i) w.left t)
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (ha : IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T) ↘ T))) D.projection.left t)
    (hp : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b))
    {Q : Scheme.{u}} (v : Q ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hv : L.W.objects.prop ⟨op Q⟩ ((a.app _).toFunctor.obj (schemePt v))) :
    let V : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let J := i.ker.ideal ⟨V.1, V.2⟩
    ∃ (P : Scheme.{u}) (g : P ⟶ Spec (CommRingCat.of (extendedReesAlgebra J))) (r : Q ⟶ P),
      v = (r ≫ g) ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f V ∧
      (∀ x ∈ J, g.appTop ((Scheme.ΓSpecIso _).inv
        (algebraMap Γ(T, V.1) (extendedReesAlgebra J) x)) = 0) ∧
      g.appTop ((Scheme.ΓSpecIso _).inv (extendedReesAlgebra.param J)) ∈
        nonZeroDivisors Γ(P, ⊤) := by
  intro V J
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let π := d.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)
  let c : Spec (CommRingCat.of (extendedReesAlgebra J)) ⟶ d.left :=
      (Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)).cover.f V
  obtain ⟨hc, hb, ht⟩ := rees_top_coordinates i.ker
  obtain ⟨⟨ρ, -, hρ⟩⟩ := hc
  obtain ⟨P, p, l, -, hcart⟩ := exists_scheme_closed_chart
    (L.W.inclusionOver D.total).left L.W.isClosedImmersion a
  obtain ⟨r, hr⟩ := (scheme_chart_factor_iff hcart v).mpr ⟨⟨_, hv⟩, ⟨Iso.refl _⟩⟩
  let g : P ⟶ Spec (CommRingCat.of (extendedReesAlgebra J)) := p ≫ ρ
  have hg : g ≫ c = p := by
    dsimp only [g]
    erw [Category.assoc, hρ, Category.comp_id]
  refine ⟨P, g, r, by erw [Category.assoc, hg, hr], ?_, ?_⟩
  · obtain ⟨z, ⟨ez⟩⟩ := (scheme_chart_factor_iff hcart p).mp ⟨𝟙 P, Category.id_comp _⟩
    have hz : L.W.objects.prop _ ((a.app _).toFunctor.obj (schemePt p)) := by
      have := L.W.isClosedUnderIsomorphisms
      exact (L.W.objects.prop _).prop_of_iso ez z.property
    obtain ⟨y, ⟨ey⟩⟩ := hl P _ hz
    obtain ⟨e⟩ := ha.twoCell
    have hu : ∃ u : P ⟶ U, u ≫ i = p ≫ π := by
      refine (scheme_chart_factor_iff hj _).mpr ⟨y, ⟨ey ≪≫ ?_⟩⟩
      rw [← schemeStackMap_obj_schemePt π (op P) p]
      exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op P⟩)).app (schemePt p)
    obtain ⟨u, hu⟩ := hu
    intro x hx
    rw [show J = RingHom.ker i.appTop.hom from Scheme.Hom.ker_apply i ⟨⊤, isAffineOpen_top T⟩] at hx
    change i.appTop x = 0 at hx
    have eq : g ≫ c ≫ π = u ≫ i := by erw [← Category.assoc, hg, hu]
    have hz : (u ≫ i).appTop x = 0 := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx, map_zero]
    have hb' : (c ≫ π).appTop x = (Scheme.ΓSpecIso (CommRingCat.of (extendedReesAlgebra J))).inv
        (algebraMap Γ(T, V.1) (extendedReesAlgebra J) x) :=
      ConcreteCategory.congr_hom hb x
    have hcomp : (g ≫ c ≫ π).appTop x = g.appTop ((c ≫ π).appTop x) :=
      ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g (c ≫ π)) x
    exact (congrArg g.appTop hb'.symm).trans
      (hcomp.symm.trans ((congrArg (fun f : P ⟶ T => f.appTop x) eq).trans hz))
  · have hval : g.appTop ((Scheme.ΓSpecIso (CommRingCat.of (extendedReesAlgebra J))).inv
        (extendedReesAlgebra.param J)) =
        (p ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit) := by
      have hcomp : (g ≫ c ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit) =
          g.appTop ((c ≫ d.hom).appTop (AffineSpace.coord T PUnit.unit)) :=
        ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g (c ≫ d.hom)) _
      have heq : g ≫ c ≫ d.hom = p ≫ d.hom :=
        (Category.assoc g c d.hom).symm.trans (congrArg (· ≫ d.hom) hg)
      exact (congrArg g.appTop ht.symm).trans (hcomp.symm.trans
        (congrArg (fun f : P ⟶ 𝔸(PUnit.{u + 1}; T) => f.appTop (AffineSpace.coord T PUnit.unit)) heq))
    erw [hval]
    refine L.chart_parameter_regular D.zero hn a (isRepresentableWith_fst_of_isTwoCartesian ha he)
      (isRepresentableWith_fst_of_isTwoCartesian ha hs) p l hcart _ ?_
    intro S f hf
    apply (D.mem_zero_chart_iff b d.hom a hp (f ≫ p)).mpr
    erw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact hf

end HodgeAtoms.Stack
