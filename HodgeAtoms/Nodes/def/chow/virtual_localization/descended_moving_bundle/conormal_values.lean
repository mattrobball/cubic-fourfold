module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat

/-!
# Pulling back maps from the dual of a bundle to a conormal sheaf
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

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A pullback square stays one when its vertical sides are replaced by equal morphisms. -/
theorem isPullback_congr_sides {A B C D : Scheme.{u}} {a : A ⟶ B} {b b' : A ⟶ C} {c c' : B ⟶ D}
    {d : C ⟶ D} (h : IsPullback a b c d) (hb : b = b') (hc : c = c') : IsPullback a b' c' d := by
  subst hb hc
  exact h

/-- The pullback of modules along an isomorphism of schemes is faithful. -/
theorem modules_pullback_map_injective_of_isIso {X Y : Scheme.{u}} (r : X ⟶ Y) [IsIso r]
    {M N : Y.Modules} {f g : M ⟶ N}
    (h : (Scheme.Modules.pullback r).map f = (Scheme.Modules.pullback r).map g) : f = g := by
  let e : Scheme.Modules.pullback r ⋙ Scheme.Modules.pullback (inv r) ≅ 𝟭 Y.Modules :=
    Scheme.Modules.pullbackComp (inv r) r ≪≫ Scheme.Modules.pullbackCongr (IsIso.inv_hom_id r) ≪≫
      Scheme.Modules.pullbackId Y
  refine (cancel_epi (e.hom.app M)).1 ?_
  refine (e.hom.naturality f).symm.trans (Eq.trans ?_ (e.hom.naturality g))
  exact congrArg (fun k => (Scheme.Modules.pullback (inv r)).map k ≫ e.hom.app N) h

/-- If two maps from duals of restrictions of `N` to conormal sheaves have equal pullbacks along `g₁`
and `g₂`, they have equal pullbacks along `f ≫ g₁` and `f ≫ g₂`. -/
theorem conormal_pullback_eq_of_comp {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x₁ x₂ : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x')
    (g₁ : x' ⟶ x₁) (g₂ : x' ⟶ x₂) {T₁ T₂ T' T'' : Scheme.{u}} {i₁ : x₁.base ⟶ T₁}
    {i₂ : x₂.base ⟶ T₂} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i₁] [AlgebraicGeometry.IsClosedImmersion i₂]
    [AlgebraicGeometry.IsClosedImmersion i'] [AlgebraicGeometry.IsClosedImmersion i'']
    {r₁ : T' ⟶ T₁} {r₂ : T' ⟶ T₂} {r' : T'' ⟶ T'}
    (sq₁ : IsPullback i' g₁.base r₁ i₁) (sq₂ : IsPullback i' g₂.base r₂ i₂)
    (sq' : IsPullback i'' f.base r' i')
    {q₁ : (N.pullback x₁).dual.obj ⟶ i₁.conormal.obj}
    {q₂ : (N.pullback x₂).dual.obj ⟶ i₂.conormal.obj}
    (h : (dualPullbackIsoOfIso g₁.base (N.pullback x₁) (N.pullback x')
          (stackFiniteLocallyFree_trans N g₁)).inv ≫
        (Scheme.Modules.pullback g₁.base).map q₁ ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso g₂.base (N.pullback x₂) (N.pullback x')
          (stackFiniteLocallyFree_trans N g₂)).inv ≫
        (Scheme.Modules.pullback g₂.base).map q₂ ≫ conormalCartesianMap sq₂)
    (h₁ : x'' ⟶ x₁) (hh₁ : h₁ = f ≫ g₁) (h₂ : x'' ⟶ x₂) (hh₂ : h₂ = f ≫ g₂)
    {ρ₁ : T'' ⟶ T₁} {ρ₂ : T'' ⟶ T₂} (hρ₁ : ρ₁ = r' ≫ r₁) (hρ₂ : ρ₂ = r' ≫ r₂)
    (sq₁' : IsPullback i'' h₁.base ρ₁ i₁) (sq₂' : IsPullback i'' h₂.base ρ₂ i₂) :
    (dualPullbackIsoOfIso h₁.base (N.pullback x₁) (N.pullback x'')
          (stackFiniteLocallyFree_trans N h₁)).inv ≫
        (Scheme.Modules.pullback h₁.base).map q₁ ≫ conormalCartesianMap sq₁' =
      (dualPullbackIsoOfIso h₂.base (N.pullback x₂) (N.pullback x'')
          (stackFiniteLocallyFree_trans N h₂)).inv ≫
        (Scheme.Modules.pullback h₂.base).map q₂ ≫ conormalCartesianMap sq₂' :=
  (dual_to_conormal_pullback_comp N f g₁ sq₁ sq' h₁ hh₁ hρ₁ sq₁' q₁).symm.trans
    ((congrArg (fun k => (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
        (stackFiniteLocallyFree_trans N f)).inv ≫
      (Scheme.Modules.pullback f.base).map k ≫ conormalCartesianMap sq') h).trans
        (dual_to_conormal_pullback_comp N f g₂ sq₂ sq' h₂ hh₂ hρ₂ sq₂' q₂))

/-- Two maps from the dual of a restriction of `N` to a conormal sheaf are equal if their pullbacks along
an isomorphism are. -/
theorem conormal_pullback_injective {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (g : x' ⟶ x) {T T' : Scheme.{u}}
    {i : x.base ⟶ T} {i' : x'.base ⟶ T'} [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.IsClosedImmersion i'] {r : T' ⟶ T} [IsIso r] [IsIso g.base]
    (sq : IsPullback i' g.base r i) {q q' : (N.pullback x).dual.obj ⟶ i.conormal.obj}
    (h : (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
          (stackFiniteLocallyFree_trans N g)).inv ≫
        (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
          (stackFiniteLocallyFree_trans N g)).inv ≫
        (Scheme.Modules.pullback g.base).map q' ≫ conormalCartesianMap sq) : q = q' := by
  have hc := conormalCartesianMap_isIso_of_flat sq
  have h' := (cancel_epi _).1 h
  exact modules_pullback_map_injective_of_isIso g.base ((cancel_mono (conormalCartesianMap sq)).1 h')

/-- A morphism from a scheme whose point is isomorphic over the scheme to the point of a smooth
morphism is smooth. -/
theorem isRepresentableWith_of_schemePointObject_arrow {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
    {t t' : StackInGroupoids.Hom (schemeStack T) Z} (n : schemePointObject t ⟶ schemePointObject t')
    (hn : n.base = 𝟙 _) (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) : IsRepresentableWith (HoldsViaSome @Smooth) t' := by
  obtain ⟨n', hn', -⟩ := StackBigFlatSite.factor_over Z.toSchPseudofunctor Z.isGroupoid
    (𝟙 (schemePointObject t')) n (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hn).trans (Category.id_comp _))
  obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t' t n' (𝟙 T) hn'
  exact isRepresentableWith_of_iso e
    (compositionRepresentableEtaleSmooth _ _ (schemeStackMap_representableEtale (𝟙 T)) ht)

/-- In a 2-Cartesian square with closed immersions `j` and `i`, an arrow from the image of a chart of `j`
to a chart of `i` gives a Cartesian square of schemes. -/
theorem isPullback_of_square_arrows {F X P Z : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {j : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    (hj : Stack.IsClosedImmersion j) (c : Cell(P, X; p.vcomp i, j.vcomp g))
    (hc : IsTwoCartesianWithCell i g p j c)
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g))
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t) (B : ClosedBaseChangeChart i)
    (r : (Pseudofunctor.CoGrothendieck.map p).obj D.u ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
    (hr : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p i j g c D.u ≫ (Pseudofunctor.CoGrothendieck.map g).map D.arrow ≫ r') :
    IsPullback D.immersion (show D.u.base ⟶ B.u.base from r.base)
      (show D.T ⟶ B.T from r'.base) B.immersion := by
  have hDc : AlgebraicGeometry.IsClosedImmersion
      (show D.u.base ⟶ (schemePointObject D.t).base from D.arrow.base) := D.closed
  obtain ⟨A, -, a, a', b, b', haa', hbb', hb'b, ha'a, h⟩ :=
    exists_closedBaseChangeChart_of_square c (isTwoCartesian_of_withCell hc) hj D.arrow D.cartesian
      (fun t' n hn => smooth _ t' (isRepresentableWith_of_schemePointObject_arrow n hn hD))
  let Pi := Pseudofunctor.CoGrothendieck.map i
  have ha : IsIso (show D.u.base ⟶ A.u.base from a.base) :=
    ⟨a'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb : IsIso (show D.T ⟶ A.T from b.base) :=
    ⟨b'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have h₁ : A.arrow ≫ b' ≫ r' = Pi.map (a' ≫ r) ≫ B.arrow := by
    have h₂ : A.arrow = Pi.map a' ≫ squareCellComponent p i j g c D.u ≫ (Pseudofunctor.CoGrothendieck.map g).map D.arrow ≫ b := by
      rw [← h, ← Category.assoc, ← Pi.map_comp, ha'a, Pi.map_id, Category.id_comp]
    rw [h₂, Pi.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hr,
      reassoc_of% hbb']
  have sq := (isPullback_of_terminal_arrows B.arrow B.cartesian A.arrow A.cartesian (b' ≫ r')
    (a' ≫ r) h₁).flip
  have hw : D.immersion ≫ (show D.T ⟶ A.T from b.base) =
      (show D.u.base ⟶ A.u.base from a.base) ≫ A.immersion := by
    have h₃ : a.base ≫ A.arrow.base = (squareCellComponent p i j g c D.u).base ≫ D.arrow.base ≫ b.base :=
      congrArg (fun k => k.base) h
    rw [squareCellComponent_base] at h₃
    exact (h₃.trans (Category.id_comp _)).symm
  have sq' := (IsPullback.of_vert_isIso ⟨hw⟩).paste_vert sq
  have e₁ : a.base ≫ (a' ≫ r).base = r.base :=
    congrArg (fun k => k.base) ((Category.assoc a a' r).symm.trans
      ((congrArg (· ≫ r) haa').trans (Category.id_comp r)))
  have e₂ : b.base ≫ (b' ≫ r').base = r'.base :=
    congrArg (fun k => k.base) ((Category.assoc b b' r').symm.trans
      ((congrArg (· ≫ r') hbb').trans (Category.id_comp r')))
  exact isPullback_congr_sides sq' e₁ e₂

end HodgeAtoms
