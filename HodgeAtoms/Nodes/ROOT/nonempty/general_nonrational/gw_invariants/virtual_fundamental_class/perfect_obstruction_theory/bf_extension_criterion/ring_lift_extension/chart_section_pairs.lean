module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell

/-!
# Section pairs of étale charts of a stack

Let `x₀` be an object of a Deligne-Mumford stack `X` over a scheme `T`. A morphism `a : r ⟶ x₀`
étale on the base and a morphism `c : r ⟶ v` to an étale chart give a section pair on the étale
scheme `r` over `T` with values in the chart `v`. These pairs are compatible with restriction in `r`
and with morphisms of charts in `v`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

set_option quotPrecheck false in
local notation "ChartF" T:max => schemeEtaleComparisonFunctor T ⋙
  inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)

set_option quotPrecheck false in
/-- The morphism from the scheme stack of the base of an object classified by that object. -/
local notation "Class" X:max v:max =>
  (show StackInGroupoids.Hom (schemeStack (CoGrothendieck.base v)) X from
    (StackInGroupoids.yonedaEquiv (CoGrothendieck.base v) X).inverse.obj (CoGrothendieck.fiber v))

set_option quotPrecheck false in
/-- The classifying morphism of `v` is an étale chart. -/
local notation "IsChart" X:max v:max => IsRepresentableWith (HoldsViaSome @Etale)
  ((StackInGroupoids.yonedaEquiv (CoGrothendieck.base v) X).inverse.obj (CoGrothendieck.fiber v))

set_option quotPrecheck false in
local notation "StackChart" X:max v:max hv:max =>
  (AlgebraicSpaceEtaleObject.mk (X := StackInGroupoids.toSchPseudofunctor X)
    (AlgSpace.ofScheme.obj (CoGrothendieck.base v))
    ((StackInGroupoids.yonedaEquiv (CoGrothendieck.base v) X).inverse.obj (CoGrothendieck.fiber v))
    hv)

set_option quotPrecheck false in
local notation "EtMk" f:max hf:max =>
  (show Scheme.Etale _ from MorphismProperty.Over.mk ⊤ f hf)

set_option quotPrecheck false in
/-- The morphism of étale schemes given by the restriction along `m`. -/
local notation "EtHom" m:max a:max ha:max ha₁:max =>
  (show EtMk (CoGrothendieck.Hom.base (m ≫ a)) ha₁ ⟶ EtMk (CoGrothendieck.Hom.base a) ha from
    MorphismProperty.Over.homMk (CoGrothendieck.Hom.base m) rfl trivial)

section

variable {X : StackInGroupoids.{u}}

/-- The isomorphism in a fibre given by a morphism of the total category. -/
private noncomputable def fiberIso {w v : CoGrothendieck X.toSchPseudofunctor} (k : w ⟶ v) :
    w.fiber ≅ (X.toSchPseudofunctor.map k.base.op.toLoc).toFunctor.obj v.fiber :=
  have : IsIso k.fiber := (X.isGroupoid w.base).all_isIso _
  asIso k.fiber

private theorem fiberIso_comp {w v z : CoGrothendieck X.toSchPseudofunctor} (k : w ⟶ v)
    (l : v ⟶ z) :
    fiberIso (k ≫ l) = fiberIso k ≪≫
      restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso l) k.base (k ≫ l).base rfl := by
  apply Iso.ext
  rw [Iso.trans_hom, restrictedChartIso_hom.{u + 1, u, u + 1}]
  change k.fiber ≫ (X.toSchPseudofunctor.map k.base.op.toLoc).toFunctor.map l.fiber ≫
      (X.toSchPseudofunctor.mapComp l.base.op.toLoc k.base.op.toLoc).inv.toNatTrans.app z.fiber = _
  rw [← Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The restriction of the isomorphism of a composite morphism of the total category. -/
private theorem restricted_fiberIso_comp {w v z : CoGrothendieck X.toSchPseudofunctor} (k : w ⟶ v)
    (l : v ⟶ z) {Y : Scheme.{u}} (f : Y ⟶ w.base) (g : Y ⟶ v.base) (h : f ≫ k.base = g)
    (g' : Y ⟶ z.base) (h' : g ≫ l.base = g') (h'' : f ≫ (k ≫ l).base = g') :
    restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso (k ≫ l)) f g' h'' =
      restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k) f g h ≪≫
        restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso l) g g' h' := by
  rw [fiberIso_comp]
  exact restrictedChartIso_comp.{u + 1, u, u + 1} X.toSchPseudofunctor (k := k.base)
    (l := l.base) rfl (fiberIso k) (fiberIso l) f g g' h h' h''

/-- The 2-cell between classifying morphisms given by a morphism of the total category. -/
private theorem exists_classifying_cell {w v : CoGrothendieck X.toSchPseudofunctor} (k : w ⟶ v) :
    ∃ θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj w.base)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor) _
        ((StackInGroupoids.yonedaEquiv w.base X).inverse.obj w.fiber)
        ((ofPresheafHom (AlgSpace.ofScheme.map k.base).hom).vcomp
          ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)),
      ∀ (Y : Scheme.{u}ᵒᵖ) (f : Y.unop ⟶ w.base),
        (θ.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k) f (f ≫ k.base) rfl).hom ∧
          (θ.inv.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk f)) =
            (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k) f (f ≫ k.base) rfl).inv := by
  obtain ⟨θ, hθ⟩ := exists_yonedaPullbackObj_iso.{u + 1} X.toSchPseudofunctor (fiberIso k)
  exact ⟨θ, fun Y f => hθ ⟨Y⟩ f⟩

/-- Every 2-cell between classifying morphisms over a morphism of schemes is given by a morphism of the
total category. -/
private theorem exists_hom_of_classifying_cell {w v : CoGrothendieck X.toSchPseudofunctor}
    (φ : w.base ⟶ v.base)
    (θ : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj w.base)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor) _
        ((StackInGroupoids.yonedaEquiv w.base X).inverse.obj w.fiber)
        ((ofPresheafHom (AlgSpace.ofScheme.map φ).hom).vcomp
          ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber))) :
    ∃ (k : w ⟶ v) (hk : k.base = φ), ∀ (Y : Scheme.{u}ᵒᵖ) (f : Y.unop ⟶ w.base),
      (θ.inv.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk f)) =
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k) f (f ≫ φ)
          (congrArg (f ≫ ·) hk)).inv := by
  obtain ⟨κ, hκ⟩ := exists_iso_of_yonedaPullbackObj_iso.{u + 1} X.toSchPseudofunctor (k := φ) θ
  refine ⟨⟨φ, κ.hom⟩, rfl, fun Y f => (hκ ⟨Y⟩ f).2.trans ?_⟩
  have h : κ = fiberIso (⟨φ, κ.hom⟩ : w ⟶ v) := Iso.ext rfl
  exact congrArg (fun q => (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor q f (f ≫ φ) rfl).inv) h

end

/-- Two section pairs agree if their morphisms of algebraic spaces and the values of their
2-cells do. -/
private theorem stackSectionPair_eq_of_values {X X' : StackInGroupoids.{u}} {g : X'.Hom X}
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {hX : IsDeligneMumford X}
    {hX' : IsDeligneMumford X'} {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (s t : (sectionPairPresheaf g V hX hX').obj (op W)) (h : s.1 = t.1)
    (hc : ∀ (Y : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj Y),
      (s.2.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≍
        (t.2.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y))) : s = t := by
  obtain ⟨φ, ε⟩ := s
  obtain ⟨ψ, δ⟩ := t
  change φ = ψ at h
  subst h
  have hεδ : ε = δ := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro Y
    apply Cat.Hom₂.ext
    ext y
    rcases y with ⟨⟨y⟩⟩
    exact eq_of_heq (hc Y.as y)
  rw [hεδ]

/-- The value of a section pair of charts depends on the composites only. -/
private theorem pair_value_heq {X : StackInGroupoids.{u}}
    {r v x : CoGrothendieck X.toSchPseudofunctor} (a : r ⟶ x) (c : r ⟶ v) {Y : Scheme.{u}}
    (f : Y ⟶ r.base) {g₁ g₁' : Y ⟶ v.base} (h₁ : g₁ = g₁') {g₂ g₂' : Y ⟶ x.base} (h₂ : g₂ = g₂')
    (hc : f ≫ c.base = g₁) (hc' : f ≫ c.base = g₁') (ha : f ≫ a.base = g₂)
    (ha' : f ≫ a.base = g₂')
    (e : (X.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj x.fiber =
      (X.toSchPseudofunctor.map g₂'.op.toLoc).toFunctor.obj x.fiber) :
    ((restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso c) f g₁ hc).inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) f g₂ ha).hom) ≫ eqToHom e ≍
      (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso c) f g₁' hc').inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) f g₂' ha').hom := by
  subst h₁ h₂
  rw [eqToHom_refl, Category.comp_id]

/-- The value of a section pair of charts pushed along a morphism of charts. -/
private theorem pair_value_push {X : StackInGroupoids.{u}}
    {r v z x : CoGrothendieck X.toSchPseudofunctor} (a : r ⟶ x) (c : r ⟶ v) (n : v ⟶ z)
    {Y : Scheme.{u}} (f : Y ⟶ r.base) {g₁ g₁' : Y ⟶ z.base} (h₁ : g₁ = g₁')
    (hn : (f ≫ c.base) ≫ n.base = g₁) (h' : f ≫ (c ≫ n).base = g₁') (g₂ : Y ⟶ x.base)
    (ha : f ≫ a.base = g₂) :
    (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso n) (f ≫ c.base) g₁ hn).inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso c) f (f ≫ c.base) rfl).inv ≫
          (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) f g₂ ha).hom ≍
      (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso (c ≫ n)) f g₁' h').inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) f g₂ ha).hom := by
  subst h₁
  rw [restricted_fiberIso_comp c n f _ rfl g₁ hn h', Iso.trans_inv, Category.assoc]

/-- The value of a section pair of charts restricted along a morphism. -/
private theorem pair_value_restrict {X : StackInGroupoids.{u}}
    {r₁ r v x : CoGrothendieck X.toSchPseudofunctor} (m : r₁ ⟶ r) (a : r ⟶ x) (c : r ⟶ v)
    {Y : Scheme.{u}} (f : Y ⟶ r₁.base) (g₁ : Y ⟶ v.base) (g₂ : Y ⟶ x.base)
    (h₁ : (f ≫ m.base) ≫ c.base = g₁) (h₁' : f ≫ (m ≫ c).base = g₁)
    (h₂ : (f ≫ m.base) ≫ a.base = g₂) (h₂' : f ≫ (m ≫ a).base = g₂) :
    (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso c) (f ≫ m.base) g₁ h₁).inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) (f ≫ m.base) g₂ h₂).hom =
      (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso (m ≫ c)) f g₁ h₁').inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso (m ≫ a)) f g₂ h₂').hom := by
  rw [restricted_fiberIso_comp m c f _ rfl g₁ h₁ h₁', restricted_fiberIso_comp m a f _ rfl g₂ h₂ h₂',
    Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The value of a section pair whose 2-cell is composed with a 2-cell `θ` of the morphisms. -/
private theorem pair_twoCell_value {X X' : StackInGroupoids.{u}}
    {g' g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {hX : IsDeligneMumford X}
    {hX' : IsDeligneMumford X'} {W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (p : (sectionPairPresheaf g' V hX hX').obj (op W)) (θ : g' ≅ g) (Y : Scheme.{u}ᵒᵖ)
    (y : W.V.obj.obj Y) :
    ((p.2 ≪≫ Bicategory.whiskerLeftIso W.v θ).hom.as.app ⟨Y⟩).toNatTrans.app
        (ULift.up (Discrete.mk y)) =
      (p.2.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
        (θ.hom.as.app ⟨Y⟩).toNatTrans.app ((W.v.app ⟨Y⟩).toFunctor.obj (ULift.up (Discrete.mk y))) := by
  rfl

/-- A functor from a discrete category sends every morphism to the identity along an equality. -/
private theorem discrete_map_eqToHom {A : Type u} {D : Type*} [Category D]
    (F : ULift.{u + 1} (Discrete A) ⥤ D) {a b : ULift.{u + 1} (Discrete A)} (m : a ⟶ b) :
    ∃ h : F.obj a = F.obj b, F.map m = eqToHom h := by
  rcases a with ⟨⟨a⟩⟩
  rcases b with ⟨⟨b⟩⟩
  obtain rfl : a = b := Discrete.eq_of_hom (show (Discrete.mk a) ⟶ (Discrete.mk b) from m)
  refine ⟨rfl, ?_⟩
  have hm : m = 𝟙 _ :=
    @Subsingleton.elim ((Discrete.mk a) ⟶ (Discrete.mk a)) inferInstance _ _
  rw [hm, eqToHom_refl]
  exact F.map_id _

private theorem restrictedChartIso_fiberIso_congr {X : StackInGroupoids.{u}}
    {w v : CoGrothendieck X.toSchPseudofunctor} {k k' : w ⟶ v} (h : k = k') {Y : Scheme.{u}}
    (f : Y ⟶ w.base) (g : Y ⟶ v.base) (hk : f ≫ k.base = g) (hk' : f ≫ k'.base = g) :
    restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k) f g hk =
      restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso k') f g hk' := by
  subst h
  rfl

/-- For a commutative square `a ≫ ξ = α ≫ ζ`, the value of the section pair of `a` and `α ≫ ψ`
followed by that of `ξ` is the value of the section pair of `ζ` and `ψ` along `α`. -/
private theorem pair_value_square {X : StackInGroupoids.{u}}
    {r z v x₀ x : CoGrothendieck X.toSchPseudofunctor} (a : r ⟶ x₀) (ξ : x₀ ⟶ x) (α : r ⟶ z)
    (ψ : z ⟶ v) (ζ : z ⟶ x) (h : a ≫ ξ = α ≫ ζ) {Y : Scheme.{u}} (y : Y ⟶ r.base)
    {g₁ g₁' : Y ⟶ v.base} (h₁ : g₁ = g₁') {g₂ g₂' : Y ⟶ x.base} (h₂ : g₂' = g₂)
    (hc : y ≫ (α ≫ ψ).base = g₁) (hc' : (y ≫ α.base) ≫ ψ.base = g₁')
    (hx : (y ≫ a.base) ≫ ξ.base = g₂) (hx' : (y ≫ α.base) ≫ ζ.base = g₂')
    (e : (X.toSchPseudofunctor.map g₂'.op.toLoc).toFunctor.obj x.fiber =
      (X.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj x.fiber) :
    ((restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso (α ≫ ψ)) y g₁ hc).inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) y (y ≫ a.base) rfl).hom) ≫
          (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso ξ) (y ≫ a.base) g₂ hx).hom ≍
      ((restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso ψ) (y ≫ α.base) g₁' hc').inv ≫
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso ζ) (y ≫ α.base) g₂' hx').hom) ≫
          eqToHom e := by
  subst h₁ h₂
  refine heq_of_eq ?_
  rw [eqToHom_refl, Category.comp_id]
  have h₃ : y ≫ (a ≫ ξ).base = g₂' := (Category.assoc _ _ _).symm.trans hx
  have h₄ : y ≫ (α ≫ ζ).base = g₂' := (Category.assoc _ _ _).symm.trans hx'
  have k₁ := restricted_fiberIso_comp a ξ y _ rfl g₂' hx h₃
  have k₂ := restricted_fiberIso_comp α ζ y _ rfl g₂' hx' h₄
  have k₃ := restricted_fiberIso_comp α ψ y _ rfl g₁ hc' hc
  have k₄ := restrictedChartIso_fiberIso_congr h y g₂' h₃ h₄
  have k₅ := congrArg Iso.hom (k₁.symm.trans (k₄.trans k₂))
  rw [Iso.trans_hom, Iso.trans_hom] at k₅
  rw [Category.assoc, k₅, k₃, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For every object `x₀` over a scheme `T` of a Deligne-Mumford stack `X`, a morphism `a : r ⟶ x₀`
étale on the base and a morphism `c : r ⟶ v` to an étale chart define a section pair on the étale
scheme `r` over `T` with values in the chart `v`, with the properties of
`exists_chartSectionPairs_surjective`. A morphism `ξ : x₀ ⟶ x` gives a 2-cell from the morphism
classified by `x₀` to the restriction of the one classified by `x`. For a commutative square
`a ≫ ξ = α ≫ ζ` this 2-cell takes the pair of `a` and `α ≫ ψ` to the composite of the pair of `ζ` and
`ψ` with the pair over `α`. -/
theorem exists_chartSectionPairs_cells {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) :
    ∃ pr : ∀ (x₀ : CoGrothendieck X.toSchPseudofunctor) ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄
        (a : r ⟶ x₀) (_ : r ⟶ v)
        (ha : Etale a.base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha))),
      (∀ ⦃x₀ r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (pr x₀ a c ha hv).1 = AlgSpace.ofScheme.map c.base) ∧
      (∀ ⦃x₀ r₁ r v : CoGrothendieck X.toSchPseudofunctor⦄ (m : r₁ ⟶ r) (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (ha₁ : Etale (m ≫ a).base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).map
            ((ChartF (x₀.base)).map (EtHom m a ha ha₁)).op (pr x₀ a c ha hv) = pr x₀ (m ≫ a) (m ≫ c) ha₁ hv) ∧
      (∀ ⦃x₀ r v₁ v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v₁) (n : v₁ ⟶ v)
        (ha : Etale a.base)
        (hv₁ : IsChart X v₁)
        (hv : IsChart X v),
        ∃ N : StackChart X v₁ hv₁ ⟶ StackChart X v hv, N.φ = AlgSpace.ofScheme.map n.base ∧
          ((sectionPairFunctor (Class X x₀) hX (SchemeDM (x₀.base))).map N).hom.app
            (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr x₀ a c ha hv₁) = pr x₀ a (c ≫ n) ha hv) ∧
      (∀ ⦃x₀ r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (ha : Etale a.base)
        (hv : IsChart X v)
        (p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha)))), ∃ c : r ⟶ v, pr x₀ a c ha hv = p) ∧
      ∀ ⦃x₀ x : CoGrothendieck X.toSchPseudofunctor⦄ (ξ : x₀ ⟶ x),
        ∃ ρ : (show (schemeStack (x₀.base)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from Class X x₀) ≅
            schemeStackMap ξ.base ≫
              (show (schemeStack (x.base)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from Class X x),
          ∀ ⦃r z v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (α : r ⟶ z) (ψ : z ⟶ v)
            (ζ : z ⟶ x) (ha : Etale a.base) (hζ : Etale ζ.base) (hv : IsChart X v),
            a ≫ ξ = α ≫ ζ →
            ∀ q : (sectionPairPresheaf (schemeStackMap ξ.base) (Chart (x.base) (EtMk (ζ.base) hζ))
                (SchemeDM (x.base)) (SchemeDM (x₀.base))).obj
                  (op (Chart (x₀.base) (EtMk (a.base) ha))),
              q.1 = AlgSpace.ofScheme.map α.base →
              (⟨(pr x₀ a (α ≫ ψ) ha hv).1, (pr x₀ a (α ≫ ψ) ha hv).2 ≪≫
                  Bicategory.whiskerLeftIso _ ρ⟩ :
                (sectionPairPresheaf (schemeStackMap ξ.base ≫ (show (schemeStack
                    (x.base)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from Class X x))
                  (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
                    (op (Chart (x₀.base) (EtMk (a.base) ha)))) =
              etaleCompositeSectionPair (Class X x) (schemeStackMap ξ.base) hX (SchemeDM (x.base))
                (SchemeDM (x₀.base)) (StackChart X v hv) (Chart (x.base) (EtMk (ζ.base) hζ))
                (Chart (x₀.base) (EtMk (a.base) ha)) (pr x ζ ψ hζ hv) q := by
  choose θ hθ using fun {w v : CoGrothendieck X.toSchPseudofunctor} (k : w ⟶ v) =>
    exists_classifying_cell k
  let pr : ∀ (x₀ : CoGrothendieck X.toSchPseudofunctor) ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄
      (a : r ⟶ x₀) (_ : r ⟶ v)
      (ha : Etale a.base)
      (hv : IsChart X v),
      (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
        (op (Chart (x₀.base) (EtMk (a.base) ha))) :=
    fun x₀ r v a c ha hv => ⟨AlgSpace.ofScheme.map c.base, (θ c).symm ≪≫ θ a⟩
  have hpr : ∀ ⦃x₀ r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
      (ha : Etale a.base) (hv : IsChart X v)
      (Y : Scheme.{u}ᵒᵖ) (y : Y.unop ⟶ r.base),
      ((pr x₀ a c ha hv).2.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
        (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso c) y (y ≫ c.base) rfl).inv ≫
          (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso a) y (y ≫ a.base) rfl).hom :=
    fun x₀ r v a c ha hv Y y => congrArg₂ (· ≫ ·) (hθ c Y y).2 (hθ a Y y).1
  refine ⟨pr, fun _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x₀ r₁ r v m a c ha ha₁ hv
    refine stackSectionPair_eq_of_values _ _ (AlgSpace.ofScheme.map_comp _ _).symm ?_
    intro Y y
    have e : (X.toSchPseudofunctor.map ((y ≫ m.base) ≫ a.base).op.toLoc).toFunctor.obj x₀.fiber =
        (X.toSchPseudofunctor.map (y ≫ (m ≫ a).base).op.toLoc).toFunctor.obj x₀.fiber :=
      congrArg (fun g : Y.unop ⟶ x₀.base =>
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x₀.fiber) (Category.assoc _ _ _)
    have h₁ := congrArg₂ (· ≫ ·) (hpr a c ha hv Y (y ≫ m.base))
      (yonedaPullbackApp_toFunctor_map.{u + 1} X.toSchPseudofunctor x₀.base x₀.fiber ⟨Y⟩
        ((((ChartF (x₀.base)).map (EtHom m a ha ha₁)).α Y y).inv))
    refine (heq_of_eq h₁).trans ((pair_value_heq a c (y ≫ m.base)
      (Category.assoc y m.base c.base) (Category.assoc y m.base a.base) rfl
      (Category.assoc y m.base c.base) rfl (Category.assoc y m.base a.base) e).trans
      (heq_of_eq ?_))
    exact (pair_value_restrict m a c y _ _ _ rfl _ rfl).trans
      (hpr (m ≫ a) (m ≫ c) ha₁ hv Y y).symm
  · intro x₀ r v₁ v a c n ha hv₁ hv
    let N : StackChart X v₁ hv₁ ⟶ StackChart X v hv :=
      (⟨AlgSpace.ofScheme.map n.base, θ n⟩ : EtaleSiteHom (StackChart X v₁ hv₁) (StackChart X v hv))
    refine ⟨N, rfl, stackSectionPair_eq_of_values _ _ ?_ ?_⟩
    · exact (sectionPairFunctor_map_fst (Class X x₀) hX (SchemeDM (x₀.base)) N _ _).trans
        (AlgSpace.ofScheme.map_comp _ _).symm
    · intro Y y
      have hN : (N.α Y (y ≫ c.base)).inv =
          (restrictedChartIso.{u + 1, u, u + 1} X.toSchPseudofunctor (fiberIso n) (y ≫ c.base)
            ((y ≫ c.base) ≫ n.base) rfl).inv :=
        (congrArg (fun q => q.toNatTrans.app (ULift.up (Discrete.mk (y ≫ c.base))))
          (Pseudofunctor.StrongTrans.isoApp_inv (θ n) ⟨Y⟩)).trans (hθ n Y (y ≫ c.base)).2
      refine (heq_of_eq ((sectionPairFunctor_map_snd_hom_app (Class X x₀) hX (SchemeDM (x₀.base)) N _
        (pr x₀ a c ha hv₁) ⟨Y⟩ (ULift.up (Discrete.mk y))).trans
          (congrArg₂ (· ≫ ·) hN (hpr a c ha hv₁ Y y)))).trans ?_
      exact (pair_value_push a c n y (Category.assoc y c.base n.base) rfl rfl _ rfl).trans
        (heq_of_eq (hpr a (c ≫ n) ha hv Y y).symm)
  · intro x₀ r v a ha hv p
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨φ, rfl⟩ := AlgSpace.ofScheme.map_surjective p₁
    obtain ⟨c, hc, hc'⟩ := exists_hom_of_classifying_cell φ (θ a ≪≫ p₂.symm)
    subst hc
    refine ⟨c, stackSectionPair_eq_of_values _ _ rfl fun Y y => heq_of_eq ?_⟩
    refine (hpr a c ha hv Y y).trans ?_
    have h₁ := (hc' Y y).symm
    have h₂ : ((θ a ≪≫ p₂.symm).inv.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
        (p₂.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
          ((θ a).inv.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := rfl
    refine (congrArg₂ (· ≫ ·) (h₁.trans h₂) (hθ a Y y).1.symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact congrArg (fun q => (q.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y))) (θ a).inv_hom_id
  · intro x₀ x ξ
    refine ⟨θ ξ, ?_⟩
    intro r z v a α ψ ζ ha hζ hv h q hq
    obtain ⟨q₁, q₂⟩ := q
    change q₁ = AlgSpace.ofScheme.map α.base at hq
    subst hq
    refine stackSectionPair_eq_of_values _ _ (AlgSpace.ofScheme.map_comp _ _) ?_
    intro Y y
    have hL := pair_twoCell_value (W := Chart (x₀.base) (EtMk (a.base) ha))
      (pr x₀ a (α ≫ ψ) ha hv) (θ ξ) Y y
    have hR := etaleCompositeSectionPair_snd_app (Class X x) (schemeStackMap ξ.base) hX
      (SchemeDM (x.base)) (SchemeDM (x₀.base)) (StackChart X v hv)
      (Chart (x.base) (EtMk (ζ.base) hζ)) (Chart (x₀.base) (EtMk (a.base) ha)) (pr x ζ ψ hζ hv)
      ⟨AlgSpace.ofScheme.map α.base, q₂⟩ ⟨Y⟩ (ULift.up (Discrete.mk y))
    obtain ⟨e, he⟩ := discrete_map_eqToHom ((Class X x).app ⟨Y⟩).toFunctor
      ((q₂.hom.as.app ⟨Y⟩).toNatTrans.app (ULift.up (Discrete.mk y)))
    refine (heq_of_eq (hL.trans (congrArg₂ (· ≫ ·) (hpr a (α ≫ ψ) ha hv Y y)
      (hθ ξ Y (y ≫ a.base)).1))).trans ?_
    refine HEq.trans ?_ (heq_of_eq (hR.trans (congrArg₂ (· ≫ ·)
      (hpr ζ ψ hζ hv Y (y ≫ α.base)) he)).symm)
    have hb : (y ≫ α.base) ≫ ζ.base = (y ≫ a.base) ≫ ξ.base :=
      (Category.assoc _ _ _).trans ((congrArg (fun m : r ⟶ x => y ≫ m.base) h.symm).trans
        (Category.assoc _ _ _).symm)
    exact pair_value_square a ξ α ψ ζ h y (Category.assoc _ _ _).symm hb rfl rfl rfl rfl e

/-- For an object `x₀` over a scheme `T` of a Deligne-Mumford stack `X`, a morphism `a : r ⟶ x₀`
étale on the base and a morphism `c : r ⟶ v` to an étale chart define a section pair on the étale
scheme `r` over `T` with values in the chart `v`, over the morphism of bases of `c`. The pair of the
restrictions of `a` and `c` along `m` is the restriction of the pair, and a morphism of charts `n`
sends the pair of `a` and `c` to the pair of `a` and `c ≫ n`. Every section pair on `r` with values
in `v` is the pair of `a` and some `c`. -/
theorem exists_chartSectionPairs_surjective {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : CoGrothendieck X.toSchPseudofunctor) :
    ∃ pr : ∀ ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (_ : r ⟶ v)
        (ha : Etale a.base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha))),
      (∀ ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (pr a c ha hv).1 = AlgSpace.ofScheme.map c.base) ∧
      (∀ ⦃r₁ r v : CoGrothendieck X.toSchPseudofunctor⦄ (m : r₁ ⟶ r) (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (ha₁ : Etale (m ≫ a).base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).map
            ((ChartF (x₀.base)).map (EtHom m a ha ha₁)).op (pr a c ha hv) = pr (m ≫ a) (m ≫ c) ha₁ hv) ∧
      (∀ ⦃r v₁ v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v₁) (n : v₁ ⟶ v)
        (ha : Etale a.base)
        (hv₁ : IsChart X v₁)
        (hv : IsChart X v),
        ∃ N : StackChart X v₁ hv₁ ⟶ StackChart X v hv, N.φ = AlgSpace.ofScheme.map n.base ∧
          ((sectionPairFunctor (Class X x₀) hX (SchemeDM (x₀.base))).map N).hom.app
            (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv₁) = pr a (c ≫ n) ha hv) ∧
      ∀ ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (ha : Etale a.base)
        (hv : IsChart X v)
        (p : (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha)))), ∃ c : r ⟶ v, pr a c ha hv = p := by
  obtain ⟨pr, h₁, h₂, h₃, h₄, -⟩ := exists_chartSectionPairs_cells hX
  exact ⟨pr x₀, h₁ (x₀ := x₀), h₂ (x₀ := x₀), h₃ (x₀ := x₀), h₄ (x₀ := x₀)⟩

/-- For an object `x₀` over a scheme `T` of a Deligne-Mumford stack `X`, a morphism `a : r ⟶ x₀`
étale on the base and a morphism `c : r ⟶ v` to an étale chart define a section pair on the étale
scheme `r` over `T` with values in the chart `v`, over the morphism of bases of `c`. The pair of the
restrictions of `a` and `c` along `m` is the restriction of the pair, and a morphism of charts `n`
sends the pair of `a` and `c` to the pair of `a` and `c ≫ n`. -/
@[blueprint "chart_section_pairs_exist"]
theorem exists_chartSectionPairs {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (x₀ : CoGrothendieck X.toSchPseudofunctor) :
    ∃ pr : ∀ ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (_ : r ⟶ v)
        (ha : Etale a.base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).obj
          (op (Chart (x₀.base) (EtMk (a.base) ha))),
      (∀ ⦃r v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (hv : IsChart X v),
        (pr a c ha hv).1 = AlgSpace.ofScheme.map c.base) ∧
      (∀ ⦃r₁ r v : CoGrothendieck X.toSchPseudofunctor⦄ (m : r₁ ⟶ r) (a : r ⟶ x₀) (c : r ⟶ v)
        (ha : Etale a.base) (ha₁ : Etale (m ≫ a).base)
        (hv : IsChart X v),
        (sectionPairPresheaf (Class X x₀) (StackChart X v hv) hX (SchemeDM (x₀.base))).map
            ((ChartF (x₀.base)).map (EtHom m a ha ha₁)).op (pr a c ha hv) = pr (m ≫ a) (m ≫ c) ha₁ hv) ∧
      ∀ ⦃r v₁ v : CoGrothendieck X.toSchPseudofunctor⦄ (a : r ⟶ x₀) (c : r ⟶ v₁) (n : v₁ ⟶ v)
        (ha : Etale a.base)
        (hv₁ : IsChart X v₁)
        (hv : IsChart X v),
        ∃ N : StackChart X v₁ hv₁ ⟶ StackChart X v hv, N.φ = AlgSpace.ofScheme.map n.base ∧
          ((sectionPairFunctor (Class X x₀) hX (SchemeDM (x₀.base))).map N).hom.app
            (op (Chart (x₀.base) (EtMk (a.base) ha))) (pr a c ha hv₁) = pr a (c ≫ n) ha hv := by
  obtain ⟨pr, h₁, h₂, h₃, -⟩ := exists_chartSectionPairs_surjective hX x₀
  exact ⟨pr, h₁, h₂, h₃⟩

end HodgeAtoms.Stack
