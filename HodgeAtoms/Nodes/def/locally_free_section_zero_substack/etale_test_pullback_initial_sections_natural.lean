module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_cell
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_iso_g.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_completion_tau_zero_coord_d
import StacksFrontier.AlgebraicGeometry.Spaces.AdicFiniteAlgebraization.ModuleTransposeSets

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism between 1-morphisms out of `A`, transported along an equality `A = B` and
heterogeneous equalities of its source and target 1-morphisms. -/
private def isoTransportAlong {A B C : SchPseudofunctor.{u}} (h : A = B)
    {x₁ y₁ : A ⟶ C} {x₂ y₂ : B ⟶ C} (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (e : x₁ ≅ y₁) :
    x₂ ≅ y₂ := by
  subst h
  exact eqToIso (eq_of_heq hx).symm ≪≫ e ≪≫ eqToIso (eq_of_heq hy)

/-- The inverse of a transported isomorphism is heterogeneously equal to the original
inverse. -/
private theorem isoTransportAlong_inv_heq {A B C : SchPseudofunctor.{u}} (h : A = B)
    {x₁ y₁ : A ⟶ C} {x₂ y₂ : B ⟶ C} (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (e : x₁ ≅ y₁) :
    HEq (isoTransportAlong h hx hy e).inv e.inv := by
  subst h
  cases hx
  cases hy
  simp [isoTransportAlong]

set_option backward.isDefEq.respectTransparency false in
/-- The section pair over the Zariski restriction chart of the whole open of `T` associated
with the chart isomorphism at an initial element `j` of `U`: its underlying map is the
underlying map of the chart isomorphism precomposed with the equality of the postcomposed
object with the Zariski restriction chart, and its cell is the inverse cell of the chart
isomorphism transported along the underlying-space equality and the chart-map equality of
postcomposition. -/
@[blueprint "HodgeAtoms.Stack.chartPairOfHom"]
def chartPairOfHom {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth U j)) U hY
      (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)).obj
      (op (let T := (etaleElemToCoGroth U j).base
            let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
            (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
              chart.v chart.isEtale).obj ⊤)) := by
  let T : Scheme.{u} := (etaleElemToCoGroth U j).base
  let pt := projectiveBundlePoint (etaleElemToCoGroth U j)
  let KT := (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
    (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
    (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤
  let F := etalePostcompFunctor pt (initialPoint_etale U j i)
  let θ := (initialChartIso U j i).hom
  have hunder : (F.obj KT).V = KT.V :=
    etalePostcompFunctor_obj_underlying pt (initialPoint_etale U j i) KT
  have heq : HEq (F.obj KT).v (KT.v.vcomp pt) :=
    etalePostcompFunctor_obj_chartMap pt (initialPoint_etale U j i) KT
  let φ₁ : KT.V ⟶ U.V := eqToHom hunder.symm ≫ θ.φ
  have castTrans : ∀ {α β γ : Type u} (h₁ : α = β) (h₂ : β = γ) (s : α),
      cast h₂ (cast h₁ s) = cast (h₁.trans h₂) s := by
    intro α β γ h₁ h₂ s; cases h₁; cases h₂; rfl
  have castEqSelf : ∀ {α : Type u} (h : α = α) (s : α), cast h s = s := by
    intro α h s; cases h; rfl
  have keyEq1 : ∀ {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂) (X : Scheme.{u}ᵒᵖ)
      (t : V₁.obj.obj X),
      (eqToHom h).hom.app X t =
        cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X)
          (congrArg (fun V : AlgSpace.{u} => V.obj) h)) t := by
    intro V₁ V₂ h X t; cases h; rfl
  have keyHEqNat : ∀ {A₁ A₂ B : SchemePresheaf.{u}} (h : A₁ = A₂) (f : A₁ ⟶ B)
      (g : A₂ ⟶ B),
      (∀ (X : Scheme.{u}ᵒᵖ) (s : A₁.obj X),
        f.app X s = g.app X (cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X) h) s)) →
      HEq f g := by
    intro A₁ A₂ B h f g hfg
    cases h
    exact heq_of_eq (by ext X s; simpa using hfg X s)
  have keyHEqMap : ∀ {A₁ A₂ B₁ B₂ : SchemePresheaf.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂), HEq f g →
      HEq (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} f)
        (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} g) := by
    intro A₁ A₂ B₁ B₂ hA hB f g hfg
    cases hA; cases hB; cases hfg; exact HEq.rfl
  have keyHEqWhisker : ∀ {A₁ A₂ B C : SchPseudofunctor.{u}} (hA : A₁ = A₂)
      {f₁ : A₁ ⟶ B} {f₂ : A₂ ⟶ B} {g : B ⟶ C}, HEq f₁ f₂ → HEq (f₁ ≫ g) (f₂ ≫ g) := by
    intro A₁ A₂ B C hA f₁ f₂ g hfg
    cases hA; cases hfg; exact HEq.rfl
  have hAobj : ((F.obj KT).V).obj = KT.V.obj :=
    congrArg (fun V : AlgSpace.{u} => V.obj) hunder
  have hφheq : HEq θ.φ.hom φ₁.hom := keyHEqNat hAobj θ.φ.hom φ₁.hom (fun X s => by
    have e1 : (eqToHom hunder.symm).hom.app X
          (cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X) hAobj) s) =
        cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X)
          (congrArg (fun V : AlgSpace.{u} => V.obj) hunder.symm))
          (cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X) hAobj) s) :=
      keyEq1 hunder.symm X _
    have hcomp : φ₁.hom.app X (cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X) hAobj) s) =
        θ.φ.hom.app X ((eqToHom hunder.symm).hom.app X
          (cast (congrArg (fun F : SchemePresheaf.{u} => F.obj X) hAobj) s)) := rfl
    rw [hcomp, e1, castTrans, castEqSelf])
  have hmapheq : HEq (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} θ.φ.hom)
      (HodgeAtoms.Stack.ofPresheafHom φ₁.hom) :=
    keyHEqMap hAobj rfl θ.φ.hom φ₁.hom hφheq
  have hx := keyHEqWhisker (B := (ofAlgSpace U.V).toSchPseudofunctor)
    (C := Y.toSchPseudofunctor)
    (g := (U.v : (ofAlgSpace U.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor))
    (congrArg (fun V : AlgSpace.{u} => (ofAlgSpace V).toSchPseudofunctor) hunder) hmapheq
  refine ⟨φ₁, ?_⟩
  exact isoTransportAlong (congrArg (fun V : AlgSpace.{u} => (ofAlgSpace V).toSchPseudofunctor)
    hunder) hx heq θ.iso.symm

/-- Inverse naturality isomorphisms of a chart map at equal maps of schemes are
heterogeneously equal. -/
private theorem naturality_inv_heq_of_eq {V : AlgSpace.{u}} {C : SchPseudofunctor.{u}}
    (v : (ofAlgSpace V).toSchPseudofunctor ⟶ C) {Z T : Scheme.{u}} {q q' : Z ⟶ T}
    (h : q = q') (P : (ofAlgSpace V).toSchPseudofunctor.obj ⟨op T⟩) :
    HEq ((v.naturality q.op.toLoc).inv.toNatTrans.app P)
      ((v.naturality q'.op.toLoc).inv.toNatTrans.app P) := by
  subst h
  rfl

/-- Components of heterogeneously equal 2-cells between heterogeneously equal chart maps
agree at transported points. -/
private theorem cell_app_heq {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂) {C : SchPseudofunctor.{u}}
    {a₁ b₁ : (ofAlgSpace V₁).toSchPseudofunctor ⟶ C}
    {a₂ b₂ : (ofAlgSpace V₂).toSchPseudofunctor ⟶ C} (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
    {θ₁ : a₁ ⟶ b₁} {θ₂ : a₂ ⟶ b₂} (hθ : HEq θ₁ θ₂) (X : Scheme.{u}ᵒᵖ) (t : V₁.obj.obj X) :
    HEq ((θ₁.as.app ⟨X⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
      ((θ₂.as.app ⟨X⟩).toNatTrans.app (ULift.up (Discrete.mk ((eqToHom h).hom.app X t)))) := by
  subst h
  cases ha
  cases hb
  cases hθ
  rfl

/-- Whiskering heterogeneously equal maps of algebraic spaces with a chart map. -/
private theorem ofPresheafMap_comp_heq {V₁ V₂ V : AlgSpace.{u}} (h : V₁ = V₂)
    {C : SchPseudofunctor.{u}} (v : (ofAlgSpace V).toSchPseudofunctor ⟶ C) {φ₁ : V₁ ⟶ V}
    {φ₂ : V₂ ⟶ V} (hφ : HEq φ₁ φ₂) :
    HEq (CategoryTheory.Pseudofunctor.ofPresheafMap φ₁.hom ≫ v)
      (CategoryTheory.Pseudofunctor.ofPresheafMap φ₂.hom ≫ v) := by
  subst h
  cases hφ
  rfl

/-- Composing on the right with the morphism of an equality of objects keeps a morphism up to
heterogeneous equality. -/
private theorem comp_eqToHom_heq' {C : Type*} [Category C] {A B B' : C} (m : A ⟶ B)
    (h : B = B') : HEq (m ≫ eqToHom h) m := by
  subst h
  simp

/-- Transport along an equality of algebraic spaces and back is the identity on points. -/
private theorem eqToHom_app_eqToHom_symm_app {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂)
    (Z : Scheme.{u}ᵒᵖ) (w : V₂.obj.obj Z) :
    (eqToHom h).hom.app Z ((eqToHom h.symm).hom.app Z w) = w := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cell of the chart pair at a point is, up to heterogeneous equality, the pointwise
isomorphism of the chart isomorphism at the transported point. -/
private theorem chartPairOfHom_snd_inv_app_heq {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (w : ((zariskiRestrictionSiteFunctor
        (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
        (etaleElemToCoGroth U j).base
        (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
          (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
        (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
          (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj
        ⊤).V.obj.obj Z) :
    HEq (((chartPairOfHom hY U j i).2.inv.as.app ⟨Z⟩).toNatTrans.app (ULift.up (Discrete.mk w)))
      (EtaleSiteHom.α (initialChartIso U j i).hom Z
        ((eqToHom (etalePostcompFunctor_obj_underlying
          (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
          ((zariskiRestrictionSiteFunctor
            (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
            (etaleElemToCoGroth U j).base
            (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
              (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
            (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
              (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj
            ⊤)).symm).hom.app Z w)).hom := by
  have h1 : HEq (chartPairOfHom hY U j i).2.inv (initialChartIso U j i).hom.iso.hom :=
    isoTransportAlong_inv_heq _ _ _ _
  refine (cell_app_heq (etalePostcompFunctor_obj_underlying _ _ _).symm ?_ ?_ h1 Z w).trans ?_
  · exact (etalePostcompFunctor_obj_chartMap _ _ _).symm
  · exact ofPresheafMap_comp_heq (etalePostcompFunctor_obj_underlying _ _ _).symm U.v
      (eqToHom_comp_heq _ _)
  · exact heq_of_eq (EtaleSiteHom.alpha_hom_app _ _ _).symm

/-- Cancelling an `eqToHom` against its inverse in front of a third `eqToHom`. -/
private theorem eqToHom_chain {C : Type*} [Category C] {A B D E : C} (h₁ : A = B) (h₂ : B = A)
    (h₃ : A = D) (k : D ⟶ E) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ k = eqToHom h₃ ≫ k := by
  cases h₁
  simp

/-- Postcomposing the fibre of a Grothendieck arrow with the composition cell does not depend
on the presentation of the restriction 1-morphism, up to the final transport. -/
private theorem map_fiber_mapComp_inv_congr {D : Type*} [Category D]
    (F : Pseudofunctor (LocallyDiscrete D) Cat) {a b c : LocallyDiscrete D}
    (f : a ⟶ b) {g g' : b ⟶ c} (h : g = g') {x : F.obj a} {A : F.obj b}
    (φ : A ⟶ (F.map f).toFunctor.obj x) {X : F.obj c}
    (e : (F.map (f ≫ g)).toFunctor.obj x = X) (e' : (F.map (f ≫ g')).toFunctor.obj x = X) :
    HEq (((F.map g).toFunctor.map φ ≫ (F.mapComp f g).inv.toNatTrans.app x) ≫ eqToHom e)
      (((F.map g').toFunctor.map φ ≫ (F.mapComp f g').inv.toNatTrans.app x) ≫ eqToHom e') := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The point of the top Zariski restriction of the identity chart of a scheme `S` at a
section `y` is `y` followed by the inclusion of the top open. -/
private theorem zariskiRestriction_top_pt (S : Scheme.{u})
    (u' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).StrongTrans
      (schemeStack S).toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u')
    (hid : u' = Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
    (Z : Scheme.{u}ᵒᵖ)
    (y : ((zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S u' hu).obj
      ⊤).V.obj.obj Z) :
    pt (yoneda.obj S) (T := Z.unop)
        ((((zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S u' hu).obj
          ⊤).v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk y))) =
      (show Z.unop ⟶ (⊤ : S.Opens).toScheme from y) ≫ (⊤ : S.Opens).ι := by
  subst hid
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying map of the initial chart pair of `U` at `j` sends a point `y` of the whole
open of `T` to the restriction of `j` along `y`. -/
theorem initialChartPair_φ_app {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (y : ((zariskiRestrictionSiteFunctor (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
      (etaleElemToCoGroth U j).base
      (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
        (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
      (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
        (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj ⊤).V.obj.obj Z) :
    (eqToHom (etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i) _).symm ≫ (initialChartIso U j i).hom.φ).hom.app Z y =
      U.V.obj.map ((show Z.unop ⟶ (⊤ : (etaleElemToCoGroth U j).base.Opens).toScheme from y) ≫
        (⊤ : (etaleElemToCoGroth U j).base.Opens).ι).op j.2 := by
  have hidU : (Functor.Elements.representableByOfIsInitial i).toIso.hom.app
      (op (etaleElemToCoGroth U j).base) (𝟙 _) = j.2 := by
    have h1 : (Functor.Elements.representableByOfIsInitial i).toIso.hom.app
        (op (etaleElemToCoGroth U j).base) (𝟙 _) =
        (Functor.Elements.representableByOfIsInitial i).homEquiv (𝟙 _) := rfl
    rw [h1]
    show U.V.obj.map (𝟙 _).op j.2 = j.2
    simp
  have hrep : ∀ (a : Z.unop ⟶ (etaleElemToCoGroth U j).base),
      ((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
        (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app Z a =
        U.V.obj.map a.op j.2 := by
    intro a
    have h := NatTrans.naturality_apply
      (Functor.Elements.representableByOfIsInitial i).toIso.hom a.op
        (𝟙 (etaleElemToCoGroth U j).base)
    rw [hidU] at h
    exact h
  show (initialChartIso U j i).hom.φ.hom.app Z
    ((eqToHom (etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i) _).symm).hom.app Z y) = _
  have hθ : ∀ w, (initialChartIso U j i).hom.φ.hom.app Z w =
      U.V.obj.map ((show Z.unop ⟶ (⊤ : (etaleElemToCoGroth U j).base.Opens).toScheme from
        (eqToHom (etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
          (initialPoint_etale U j i) _)).hom.app Z w) ≫
        (⊤ : (etaleElemToCoGroth U j).base.Opens).ι).op j.2 := by
    intro w
    rw [initialChartIso_hom_phi (Y := Y) U j i, Scheme.topIso_hom]
    exact hrep _
  rw [hθ, eqToHom_app_eqToHom_symm_app]

set_option backward.isDefEq.respectTransparency false in
/-- The chart morphism associated by postcomposition to the initial chart pair of `U` at `j`
is the chart isomorphism at `j`. -/
theorem chartPairOfHom_sectionPairToHom {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j) :
    etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
        (chartPairOfHom hY U j i) = (initialChartIso U j i).hom := by
  have key : ∀ {A B : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f g : A ⟶ B),
      f.φ = g.φ → HEq f.iso.hom g.iso.hom → f = g := by
    intro A B f g hφ hiso
    obtain ⟨φf, isof⟩ := f
    obtain ⟨φg, isog⟩ := g
    dsimp only at hφ hiso
    subst hφ
    have : isof = isog := Iso.ext (eq_of_heq hiso)
    subst this
    rfl
  refine key _ _ ?_ ?_
  · refine eq_of_heq ((etalePostcompSectionPairToHom_φ_heq _ _ _ _ _).trans ?_)
    exact eqToHom_comp_heq _ _
  · exact (etalePostcompSectionPairToHom_iso_hom_heq _ _ _ _ _).trans
      (isoTransportAlong_inv_heq _ _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the initial chart pair: for a map of charts `f : W ⟶ U` with initial
elements `k` of `W` (over `S`) and `j` of `U` (over `T`), and any section pair `t` for the
scheme-stack map of the base of the test arrow `a : x' ⟶ x` from `K(S)` to `K(T)`, the
section pair obtained by pasting `t` with the chart pair of `j` and transporting along the
point isomorphism of `a` corresponds, under `etalePostcompSectionPairToHom` for the point
of `k`, to the composite `θW.hom ≫ f`. -/
@[blueprint "HodgeAtoms.Stack.initialAdjPair_sectionPairToHom"]
theorem initialAdjPair_sectionPairToHom
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {U W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
    {k : W.V.obj.Elements} (l : IsInitial k) {j : U.V.obj.Elements} (i : IsInitial j)
    (t : let S := (etaleElemToCoGroth W k).base
         let T := (etaleElemToCoGroth U j).base
         let KT := (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
           (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
           (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤
         let KS := (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
           (((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object).v
           (((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object).isEtale).obj ⊤
         let aa := etaleSiteHomToCoGroth f k ≫
           etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
         (sectionPairPresheaf (schemeStackMap aa.base) KT
           (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)).obj (op KS)) :
    let S := (etaleElemToCoGroth W k).base
    let T := (etaleElemToCoGroth U j).base
    let KT := (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
      (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤
    let KS := (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
      (((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object).v
      (((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object).isEtale).obj ⊤
    let aa := etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
    let chartPairU : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth U j)) U
        hY (schemeStack_isDeligneMumford T)).obj (op KT) :=
      chartPairOfHom hY U j i
    let γ : (show (schemeStack S).toSchPseudofunctor ⟶ Y.toSchPseudofunctor
          from projectiveBundlePoint (etaleElemToCoGroth W k)) ≅
        (schemeStackMap aa.base).vcomp (projectiveBundlePoint (etaleElemToCoGroth U j)) :=
      projectiveBundlePointIso aa
    let compPair : (sectionPairPresheaf
          ((schemeStackMap aa.base).vcomp (projectiveBundlePoint (etaleElemToCoGroth U j))) U
          hY (schemeStack_isDeligneMumford S)).obj (op KS) :=
      etaleCompositeSectionPair (projectiveBundlePoint (etaleElemToCoGroth U j))
        (schemeStackMap aa.base) hY (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford S) U KT KS chartPairU t
    let adjPair : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth W k)) U
        hY (schemeStack_isDeligneMumford S)).obj (op KS) :=
      ⟨compPair.1, compPair.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) KS.v γ.symm⟩
    etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
        (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) adjPair =
      (initialChartIso W k l).hom ≫ f := by
  intro S T KT KS aa chartPairU γ compPair adjPair
  -- The representing isomorphism of `U` by `j` evaluates at the identity to `j.2`.
  have hidU : (Functor.Elements.representableByOfIsInitial i).toIso.hom.app (op T) (𝟙 T) = j.2 := by
    have h1 : (Functor.Elements.representableByOfIsInitial i).toIso.hom.app (op T) (𝟙 T) =
        (Functor.Elements.representableByOfIsInitial i).homEquiv (𝟙 T) := rfl
    rw [h1]
    show U.V.obj.map (𝟙 T).op j.2 = j.2
    simp
  have hidW : (Functor.Elements.representableByOfIsInitial l).toIso.hom.app (op S) (𝟙 S) = k.2 := by
    have h1 : (Functor.Elements.representableByOfIsInitial l).toIso.hom.app (op S) (𝟙 S) =
        (Functor.Elements.representableByOfIsInitial l).homEquiv (𝟙 S) := rfl
    rw [h1]
    show W.V.obj.map (𝟙 S).op k.2 = k.2
    simp
  have hrepU : ∀ (Z : Scheme.{u}ᵒᵖ) (a : Z.unop ⟶ T),
      ((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
        (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app Z a =
        U.V.obj.map a.op j.2 := by
    intro Z a
    have h2 : (Functor.Elements.representableByOfIsInitial i).toIso.hom.app Z a =
        U.V.obj.map a.op j.2 := by
      have h := NatTrans.naturality_apply
        (Functor.Elements.representableByOfIsInitial i).toIso.hom a.op (𝟙 T)
      rw [hidU] at h
      exact h
    exact h2
  have hrepW : ∀ (Z : Scheme.{u}ᵒᵖ) (a : Z.unop ⟶ S),
      ((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V)
        (Functor.Elements.representableByOfIsInitial l).toIso).hom).hom.app Z a =
        W.V.obj.map a.op k.2 := by
    intro Z a
    have h2 : (Functor.Elements.representableByOfIsInitial l).toIso.hom.app Z a =
        W.V.obj.map a.op k.2 := by
      have h := NatTrans.naturality_apply
        (Functor.Elements.representableByOfIsInitial l).toIso.hom a.op (𝟙 S)
      rw [hidW] at h
      exact h
    exact h2
  -- The scheme map represented by `t.1`, and its defining identity from the cell `t.2`.
  set ψ : (⊤ : S.Opens).toScheme ⟶ (⊤ : T.Opens).toScheme :=
    t.1.hom.app (op ((S.restrictFunctor ⋙ Over.forget S).obj ⊤))
      (𝟙 ((S.restrictFunctor ⋙ Over.forget S).obj ⊤)) with hψdef
  have ht1 : t.1 = AlgSpace.ofScheme.map ψ := by
    ext Z y
    have h := NatTrans.naturality_apply t.1.hom y.op (𝟙 ((⊤ : S.Opens).toScheme))
    have hmap : KS.V.obj.map y.op (𝟙 ((⊤ : S.Opens).toScheme)) = y := by
      show (AlgSpace.ofScheme.obj (⊤ : S.Opens).toScheme).obj.map y.op
        (𝟙 ((⊤ : S.Opens).toScheme)) = y
      exact Category.comp_id y
    rw [hmap] at h
    exact h
  have hEq1 : ψ ≫ (⊤ : T.Opens).ι = (⊤ : S.Opens).ι ≫ aa.base := by
    have hiso := (t.2.hom.as.app ⟨op ((⊤ : S.Opens).toScheme)⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 ((⊤ : S.Opens).toScheme))))
    have hobj := Discrete.eq_of_hom hiso
    have hobj2 : ψ ≫ (⊤ : T.Opens).ι =
        (𝟙 ((⊤ : S.Opens).toScheme) ≫ (⊤ : S.Opens).ι) ≫ aa.base := hobj
    rwa [Category.id_comp] at hobj2
  have ht1y : ∀ (Z : Scheme.{u}ᵒᵖ) (y : KS.V.obj.obj Z),
      t.1.hom.app Z y ≫ (⊤ : T.Opens).ι = y ≫ (⊤ : S.Opens).ι ≫ aa.base := by
    intro Z y
    have h1 : t.1.hom.app Z y = y ≫ ψ := by
      have h := NatTrans.naturality_apply t.1.hom y.op (𝟙 ((⊤ : S.Opens).toScheme))
      have hmap : KS.V.obj.map y.op (𝟙 ((⊤ : S.Opens).toScheme)) = y := by
        show (AlgSpace.ofScheme.obj (⊤ : S.Opens).toScheme).obj.map y.op
          (𝟙 ((⊤ : S.Opens).toScheme)) = y
        exact Category.comp_id y
      rw [hmap] at h
      exact h
    rw [h1, Category.assoc, hEq1, ← Category.assoc]
  -- The middle representing-isomorphism identity, by evaluation at the identity.
  have hg2 : U.V.obj.map aa.base.op j.2 = ((NatTrans.mapElements f.φ.hom).obj k).2 := by
    have h := (i.to ((NatTrans.mapElements f.φ.hom).obj k)).2
    have hbase : aa.base.op = (i.to ((NatTrans.mapElements f.φ.hom).obj k)).1 := by
      simp only [aa, etaleElemHomToCoGroth, etaleSiteHomToCoGroth,
        Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.id_comp]
      rfl
    rw [hbase]
    exact h
  have hfk : f.φ.hom.app (op S) k.2 = ((NatTrans.mapElements f.φ.hom).obj k).2 := rfl
  have hmid : AlgSpace.ofScheme.map aa.base ≫
        (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom =
      (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V) (Functor.Elements.representableByOfIsInitial l).toIso).hom ≫ f.φ := by
    ext Z y
    have e1 : ((AlgSpace.ofScheme.map aa.base ≫
          (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app Z y) =
        U.V.obj.map (y ≫ aa.base).op j.2 := by
      have hcomp : ((AlgSpace.ofScheme.map aa.base ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app Z y) =
          ((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app
            Z (y ≫ aa.base) := rfl
      rw [hcomp, hrepU]
    have e2 : (((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V) (Functor.Elements.representableByOfIsInitial l).toIso).hom ≫
          f.φ).hom.app Z y) = f.φ.hom.app Z (W.V.obj.map y.op k.2) :=
      congrArg (f.φ.hom.app Z) (hrepW Z y)
    show ((AlgSpace.ofScheme.map aa.base ≫
          (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
            (Functor.Elements.representableByOfIsInitial i).toIso).hom).hom.app Z) y =
        (((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V)
            (Functor.Elements.representableByOfIsInitial l).toIso).hom ≫ f.φ).hom.app Z) y
    rw [e1, e2, NatTrans.naturality_apply f.φ.hom y.op k.2, hfk]
    simp [op_comp, hg2, CategoryTheory.Functor.map_comp]
  -- The underlying algebraic-space map.
  have hunderU : ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
        (initialPoint_etale U j i)).obj KT).V = KT.V :=
    etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i) KT
  have hunderS : ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth W k))
        (initialPoint_etale W k l)).obj KS).V = KS.V :=
    etalePostcompFunctor_obj_underlying (projectiveBundlePoint (etaleElemToCoGroth W k))
      (initialPoint_etale W k l) KS
  have hφAlg : adjPair.1 =
      eqToHom hunderS.symm ≫ ((initialChartIso W k l).hom.φ ≫ f.φ) := by
    have hcancel3 : ∀ {V₁ V₂ W : AlgSpace.{u}} (h : V₁ = V₂) (k : V₂ ⟶ W),
        eqToHom h.symm ≫ (eqToHom h ≫ k) = k := by
      intro V₁ V₂ W h k
      cases h
      simp
    calc adjPair.1 = t.1 ≫ (eqToHom hunderU.symm ≫ (initialChartIso U j i).hom.φ) := by
          have h1 : adjPair.1 = compPair.1 := rfl
          have h2 : compPair.1 = t.1 ≫ chartPairU.1 :=
            etaleCompositeSectionPair_fst (projectiveBundlePoint (etaleElemToCoGroth U j))
              (schemeStackMap aa.base) hY (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford S) U KT KS chartPairU t
          have h3 : chartPairU.1 = eqToHom hunderU.symm ≫ (initialChartIso U j i).hom.φ := rfl
          rw [h1, h2, h3]
      _ = AlgSpace.ofScheme.map ψ ≫ (AlgSpace.ofScheme.map (Scheme.topIso T).hom ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom) := by
          have hφU : (initialChartIso U j i).hom.φ = eqToHom hunderU ≫
              eqToHom (show KT.V = AlgSpace.ofScheme.obj (⊤ : T.Opens).toScheme from rfl) ≫
              AlgSpace.ofScheme.map (Scheme.topIso T).hom ≫
              (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
                (Functor.Elements.representableByOfIsInitial i).toIso).hom :=
            initialChartIso_hom_phi (Y := Y) U j i
          rw [ht1, hφU, eqToHom_chain]
          erw [eqToHom_refl, Category.id_comp]
      _ = AlgSpace.ofScheme.map ((⊤ : S.Opens).ι ≫ aa.base) ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom := by
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Scheme.topIso_hom, hEq1]
      _ = AlgSpace.ofScheme.map (⊤ : S.Opens).ι ≫ (AlgSpace.ofScheme.map aa.base ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V) (Functor.Elements.representableByOfIsInitial i).toIso).hom) := by
          rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = AlgSpace.ofScheme.map (⊤ : S.Opens).ι ≫
            ((ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V) (Functor.Elements.representableByOfIsInitial l).toIso).hom ≫
              f.φ) := by
          rw [hmid]
      _ = (AlgSpace.ofScheme.map (Scheme.topIso S).hom ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V) (Functor.Elements.representableByOfIsInitial l).toIso).hom) ≫
            f.φ := by
          rw [Scheme.topIso_hom, Category.assoc]
      _ = eqToHom hunderS.symm ≫ ((initialChartIso W k l).hom.φ ≫ f.φ) := by
          have hφW : (initialChartIso W k l).hom.φ = eqToHom hunderS ≫
              eqToHom (show KS.V = AlgSpace.ofScheme.obj (⊤ : S.Opens).toScheme from rfl) ≫
              AlgSpace.ofScheme.map (Scheme.topIso S).hom ≫
              (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj k.1.unop) (Y := W.V)
                (Functor.Elements.representableByOfIsInitial l).toIso).hom :=
            initialChartIso_hom_phi (Y := Y) W k l
          rw [hφW]
          simp only [Category.assoc]
          rw [eqToHom_chain]
          erw [eqToHom_refl, Category.id_comp]
  -- Components of the left-hand cell.
  have ptHEqGen : ∀ {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂) (X : Scheme.{u}ᵒᵖ)
      (t : V₁.obj.obj X),
      HEq (ULift.up (Discrete.mk t) : (ofAlgSpace V₁).toSchPseudofunctor.obj ⟨X⟩)
        (ULift.up (Discrete.mk ((eqToHom h).hom.app X t)) :
          (ofAlgSpace V₂).toSchPseudofunctor.obj ⟨X⟩) := by
    intro V₁ V₂ h X t
    cases h
    exact HEq.rfl
  have hαL : ∀ (Z : Scheme.{u}ᵒᵖ)
      (y : ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth W k))
        (initialPoint_etale W k l)).obj KS).V.obj.obj Z),
      HEq ((etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)
          adjPair).α Z y).hom
        ((adjPair.2.inv.as.app ⟨Z⟩).toNatTrans.app
          (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y)))) := by
    intro Z y
    have hαhom : ((etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)
          adjPair).α Z y).hom =
        ((etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)
          adjPair).iso.hom.as.app ⟨Z⟩).toNatTrans.app (ULift.up (Discrete.mk y)) := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)
          adjPair).iso ⟨Z⟩)).hom.app (ULift.up (Discrete.mk y)) = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hgen : ∀ {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂) {C : SchPseudofunctor.{u}}
        {a₁ b₁ : (ofAlgSpace V₁).toSchPseudofunctor ⟶ C}
        {a₂ b₂ : (ofAlgSpace V₂).toSchPseudofunctor ⟶ C} (ha : HEq a₁ a₂) (hb : HEq b₁ b₂)
        {θ₁ : a₁ ⟶ b₁} {θ₂ : a₂ ⟶ b₂} (hθ : HEq θ₁ θ₂)
        (X : Scheme.{u}ᵒᵖ) (t : V₁.obj.obj X),
        HEq ((θ₁.as.app ⟨X⟩).toNatTrans.app (ULift.up (Discrete.mk t)))
          ((θ₂.as.app ⟨X⟩).toNatTrans.app
            (ULift.up (Discrete.mk ((eqToHom h).hom.app X t)))) := by
      intro V₁ V₂ h C a₁ b₁ a₂ b₂ ha hb θ₁ θ₂ hθ X t
      cases h
      cases ha
      cases hb
      cases hθ
      exact HEq.rfl
    have hpm : ∀ {V₁ V₂ V : AlgSpace.{u}} (h : V₁ = V₂) {C : SchPseudofunctor.{u}}
        (v : (ofAlgSpace V).toSchPseudofunctor ⟶ C) {φ₁ : V₁ ⟶ V} {φ₂ : V₂ ⟶ V}
        (hφ : HEq φ₁ φ₂),
        HEq (CategoryTheory.Pseudofunctor.ofPresheafMap φ₁.hom ≫ v)
          (CategoryTheory.Pseudofunctor.ofPresheafMap φ₂.hom ≫ v) := by
      intro V₁ V₂ V h C v φ₁ φ₂ hφ
      cases h
      cases hφ
      exact HEq.rfl
    have hiso : HEq (etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l)
          adjPair).iso.hom adjPair.2.inv :=
      etalePostcompSectionPairToHom_iso_hom_heq hY (schemeStack_isDeligneMumford S)
        _ _ adjPair
    rw [hαhom]
    refine hgen hunderS ?_ ?_ hiso Z y
    · exact etalePostcompFunctor_obj_chartMap _ _ KS
    · exact hpm hunderS _ (etalePostcompSectionPairToHom_φ_heq hY (schemeStack_isDeligneMumford S)
        _ _ adjPair)
  have hcompInv : ∀ (Z : Scheme.{u}ᵒᵖ)
      (pt : (ofAlgSpace KS.V).toSchPseudofunctor.obj ⟨Z⟩),
      (compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app pt =
        ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
          (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
            (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as))) := by
    intro Z pt
    have hhom := etaleCompositeSectionPair_snd_app (projectiveBundlePoint (etaleElemToCoGroth U j))
      (schemeStackMap aa.base) hY (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
      U KT KS chartPairU t ⟨Z⟩ pt
    have hcomp1 := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app pt) compPair.2.hom_inv_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at hcomp1
    have hcomp2 := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app pt) compPair.2.inv_hom_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at hcomp2
    have ht2id := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app pt) t.2.hom_inv_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at ht2id
    have ht2id' := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app pt) t.2.inv_hom_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at ht2id'
    have hchid := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app
      (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as)))) chartPairU.2.hom_inv_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at hchid
    have hchid' := congrArg (fun e => (e.as.app ⟨Z⟩).toNatTrans.app
      (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as)))) chartPairU.2.inv_hom_id
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app, CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
      Cat.Hom₂.id_app] at hchid'
    have hcand : ((chartPairU.2.hom.as.app ⟨Z⟩).toNatTrans.app
          (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as))) ≫
        ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
          ((t.2.hom.as.app ⟨Z⟩).toNatTrans.app pt)) ≫
        (((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
          ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
        (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
          (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as)))) = 𝟙 _ := by
      rw [Category.assoc,
        ← Category.assoc
          (((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.hom.as.app ⟨Z⟩).toNatTrans.app pt))
          (((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt))
          ((chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
            (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as)))),
        ← CategoryTheory.Functor.map_comp, ht2id, CategoryTheory.Functor.map_id,
        Category.id_comp, hchid]
    rw [← hhom] at hcand
    have hcand' : (compPair.2.hom.as.app ⟨Z⟩).toNatTrans.app pt ≫
        ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
          (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
            (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as))) = 𝟙 _ := hcand
    calc (compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app pt
        = (compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app pt ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app pt ≫
            ((compPair.2.hom.as.app ⟨Z⟩).toNatTrans.app pt ≫
              (((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
                  ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
                (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as))))) := by
          simp only [Category.assoc, hcand', Category.comp_id]
      _ = ((compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app pt ≫
            (compPair.2.hom.as.app ⟨Z⟩).toNatTrans.app pt) ≫
            (((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
                ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
              (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
                (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as)))) :=
          (Category.assoc _ _ _).symm
      _ = ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt) ≫
            (chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
              (ULift.up (Discrete.mk (t.1.hom.app Z pt.down.as))) := by
          rw [hcomp2, Category.id_comp]
  have ht2eq : ∀ (Z : Scheme.{u}ᵒᵖ)
      (pt : (ofAlgSpace KS.V).toSchPseudofunctor.obj ⟨Z⟩),
      (t.2.inv.as.app ⟨Z⟩).toNatTrans.app pt =
        eqToHom (congrArg (fun a : Z.unop ⟶ T => ULift.up.{u + 1} (Discrete.mk a))
          (ht1y Z pt.down.as).symm) := by
    intro Z pt
    have hsub : ∀ {x y : ULift (Discrete (Z.unop ⟶ T))} (m n : x ⟶ y), m = n :=
      fun m n => Subsingleton.elim m n
    exact hsub _ _
  have hγcomp : ∀ (Z : Scheme.{u}ᵒᵖ) (y : KS.V.obj.obj Z),
      ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) KS.v γ.symm).inv.as.app ⟨Z⟩).toNatTrans.app
          (ULift.up (Discrete.mk y)) =
        (Y.toSchPseudofunctor.map
            (pt (yoneda.obj S) (T := Z.unop)
              ((KS.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).op.toLoc).toFunctor.map
            aa.fiber ≫
          (Y.toSchPseudofunctor.mapComp aa.base.op.toLoc
            (pt (yoneda.obj S) (T := Z.unop)
              ((KS.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).op.toLoc).inv.toNatTrans.app
            (etaleElemToCoGroth U j).fiber := by
    intro Z y
    exact eq_of_heq (projectiveBundlePointIso_component aa Z
      ((KS.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk y))))
  refine EtaleSiteHom.ext_α ?_ ?_
  · have hcancelHEq : ∀ {V₁ V₂ W' : AlgSpace.{u}} (h : V₁ = V₂) (k : V₂ ⟶ W'),
        HEq (eqToHom h ≫ k) k := by
      intro V₁ V₂ W' h k
      cases h
      simp only [eqToHom_refl, Category.id_comp]
      exact HEq.rfl
    have hcancelEq : ∀ {V₁ V₂ W' : AlgSpace.{u}} (h : V₁ = V₂) (k : V₁ ⟶ W'),
        eqToHom h ≫ (eqToHom h.symm ≫ k) = k := by
      intro V₁ V₂ W' h k
      cases h
      simp
    have hφ0 : (etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) adjPair).φ =
        eqToHom hunderS ≫ adjPair.1 :=
      eq_of_heq ((etalePostcompSectionPairToHom_φ_heq hY
        (schemeStack_isDeligneMumford S) _ _ adjPair).trans
        (hcancelHEq hunderS adjPair.1).symm)
    have hfold : (etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) adjPair).φ =
        ((initialChartIso W k l).hom ≫ f).φ := by
      rw [EtaleSiteHom.comp_φ, hφ0, hφAlg]
      exact hcancelEq hunderS _
    exact hfold
  · intro Z y
    have hcastId : (eqToHom hunderS.symm).hom.app Z
        ((eqToHom hunderS).hom.app Z y) = y := by
      have hgen : ∀ {V₁ V₂ : AlgSpace.{u}} (h : V₁ = V₂) (X : Scheme.{u}ᵒᵖ)
          (t : V₁.obj.obj X),
          (eqToHom h.symm).hom.app X ((eqToHom h).hom.app X t) = t := by
        intro V₁ V₂ h X t
        cases h
        rfl
      exact hgen hunderS Z y
    have hφy : adjPair.1.hom.app Z ((eqToHom hunderS).hom.app Z y) =
        ((initialChartIso W k l).hom.φ ≫ f.φ).hom.app Z y := by
      have h := congrArg (fun φ : KS.V ⟶ U.V =>
        φ.hom.app Z ((eqToHom hunderS).hom.app Z y)) hφAlg
      change adjPair.1.hom.app Z ((eqToHom hunderS).hom.app Z y) =
        ((initialChartIso W k l).hom.φ ≫ f.φ).hom.app Z
          ((eqToHom hunderS.symm).hom.app Z ((eqToHom hunderS).hom.app Z y)) at h
      rw [hcastId] at h
      exact h
    have aux : ∀ {a b : U.V.obj.obj Z} (e : a = b)
        (m : (((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth W k))
            (initialPoint_etale W k l)).obj KS).v.app ⟨Z⟩).toFunctor.obj
            (ULift.up (Discrete.mk y)) ⟶
          (U.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk b))),
        HEq (m ≫ eqToHom (congrArg
            (fun a : U.V.obj.obj Z => (U.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
            e.symm)) m := by
      intro a b e m
      subst e
      simp
    have keyHEq : HEq ((etalePostcompSectionPairToHom hY (schemeStack_isDeligneMumford S)
          (projectiveBundlePoint (etaleElemToCoGroth W k)) (initialPoint_etale W k l) adjPair).α
          Z y).hom
        ((((initialChartIso W k l).hom ≫ f).α Z y).hom ≫
          eqToHom (congrArg
            (fun a : U.V.obj.obj Z => (U.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk a)))
            hφy.symm)) := by
      have hadj2 : (adjPair.2.inv.as.app ⟨Z⟩).toNatTrans.app
            (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y))) =
          ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) KS.v γ.symm).inv.as.app
              ⟨Z⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y))) ≫
            (compPair.2.inv.as.app ⟨Z⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y))) := by
        show (((⟨compPair.1, compPair.2 ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) KS.v γ.symm⟩ :
            (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth W k)) U hY
              (schemeStack_isDeligneMumford S)).obj (op KS)).2.inv.as.app ⟨Z⟩).toNatTrans.app
          (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y)))) = _
        simp only [Iso.trans_inv, Iso.trans_hom,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
      -- The base of the test arrow and the point maps.
      have hbase' : aa.base = (i.to ((NatTrans.mapElements f.φ.hom).obj k)).1.unop := by
        simp only [aa, etaleElemHomToCoGroth, etaleSiteHomToCoGroth,
          Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.id_comp]
        rfl
      have hq' : ((show Z.unop ⟶ (⊤ : S.Opens).toScheme from (eqToHom hunderS).hom.app Z y) ≫
            (⊤ : S.Opens).ι) ≫ aa.base =
          (show Z.unop ⟶ (⊤ : T.Opens).toScheme from
            t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) ≫ (⊤ : T.Opens).ι :=
        ((ht1y Z ((eqToHom hunderS).hom.app Z y)).trans (Category.assoc _ _ _).symm).symm
      have hq : ((show Z.unop ⟶ (⊤ : S.Opens).toScheme from (eqToHom hunderS).hom.app Z y) ≫
            (⊤ : S.Opens).ι) ≫ (i.to ((NatTrans.mapElements f.φ.hom).obj k)).1.unop =
          (show Z.unop ⟶ (⊤ : T.Opens).toScheme from
            t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) ≫ (⊤ : T.Opens).ι := by
        rw [← hbase']
        exact hq'
      have hcore := etaleCoGroth_cell_core f k j (i.to ((NatTrans.mapElements f.φ.hom).obj k))
        (Z := Z.unop)
        ((show Z.unop ⟶ (⊤ : S.Opens).toScheme from (eqToHom hunderS).hom.app Z y) ≫
          (⊤ : S.Opens).ι)
        ((show Z.unop ⟶ (⊤ : T.Opens).toScheme from
          t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) ≫ (⊤ : T.Opens).ι)
        hq
        (congrArg (fun r : Z.unop ⟶ T => (Y.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          (etaleElemToCoGroth U j).fiber) hq')
      -- The discrete arrow of `t` is an equality.
      have hMe : ((projectiveBundlePoint (etaleElemToCoGroth U j)).app ⟨Z⟩).toFunctor.map
            ((t.2.inv.as.app ⟨Z⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y)))) =
          eqToHom (congrArg (fun r : Z.unop ⟶ T => (Y.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            (etaleElemToCoGroth U j).fiber) hq') := by
        rw [ht2eq, eqToHom_map]
      -- The chart pair of `U` at the point is the inverse naturality of `U`.
      have hX : HEq ((chartPairU.2.inv.as.app ⟨Z⟩).toNatTrans.app
            (ULift.up (Discrete.mk (t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)))))
          ((U.v.naturality ((show Z.unop ⟶ (⊤ : T.Opens).toScheme from
              t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) ≫ (⊤ : T.Opens).ι).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk j.2))) := by
        refine (chartPairOfHom_snd_inv_app_heq hY U j i Z _).trans
          ((initialChartIso_hom_α_hom_heq U j i Z _).trans (naturality_inv_heq_of_eq U.v ?_ _))
        refine congrArg (fun r : Z.unop ⟶ (⊤ : T.Opens).toScheme => r ≫ (⊤ : T.Opens).ι) ?_
        rw [φ_cast_eq hunderU (etalePostcompFunctor_obj_underlying _ _ _)
          (etalePostcompFunctor_map_φ _ _ _) Z, zariskiIsoG_inv_φ]
        exact eqToHom_app_eqToHom_symm_app hunderU Z _
      have hpU : chartPairU.1.hom.app Z (t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) =
          U.V.obj.map ((show Z.unop ⟶ (⊤ : T.Opens).toScheme from
            t.1.hom.app Z ((eqToHom hunderS).hom.app Z y)) ≫ (⊤ : T.Opens).ι).op j.2 := by
        have e3 : chartPairU.1 = AlgSpace.ofScheme.map (Scheme.topIso T).hom ≫
            (ObjectProperty.isoMk _ (X := AlgSpace.ofScheme.obj j.1.unop) (Y := U.V)
              (Functor.Elements.representableByOfIsInitial i).toIso).hom := by
          have h3 : chartPairU.1 = eqToHom hunderU.symm ≫ (initialChartIso U j i).hom.φ := rfl
          rw [h3, initialChartIso_hom_phi (Y := Y) U j i, eqToHom_chain]
          erw [eqToHom_refl, Category.id_comp]
        rw [e3, Scheme.topIso_hom]
        exact hrepU Z _
      have hT := congrArg (fun a => (U.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk a))) hpU
      -- The point of `θW` at `y`.
      have ha : (initialChartIso W k l).hom.φ.hom.app Z y =
          W.V.obj.map ((show Z.unop ⟶ (⊤ : S.Opens).toScheme from (eqToHom hunderS).hom.app Z y) ≫
            (⊤ : S.Opens).ι).op k.2 := by
        rw [initialChartIso_hom_phi (Y := Y) W k l, Scheme.topIso_hom]
        exact hrepW Z _
      have hpW : HEq (EtaleSiteHom.α (initialChartIso W k l).hom Z y).hom
          ((W.v.naturality ((show Z.unop ⟶ (⊤ : S.Opens).toScheme from
              (eqToHom hunderS).hom.app Z y) ≫ (⊤ : S.Opens).ι).op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk k.2))) := by
        refine (initialChartIso_hom_α_hom_heq W k l Z y).trans (naturality_inv_heq_of_eq W.v ?_ _)
        refine congrArg (fun r : Z.unop ⟶ (⊤ : S.Opens).toScheme => r ≫ (⊤ : S.Opens).ι) ?_
        rw [φ_cast_eq hunderS (etalePostcompFunctor_obj_underlying _ _ _)
          (etalePostcompFunctor_map_φ _ _ _) Z, zariskiIsoG_inv_φ]
        rfl
      refine HEq.trans ?_ (hcore.trans ?_)
      · refine (hαL Z y).trans ?_
        rw [hadj2, hγcomp Z ((eqToHom hunderS).hom.app Z y),
          hcompInv Z (ULift.up (Discrete.mk ((eqToHom hunderS).hom.app Z y)))]
        simp only [← Category.assoc]
        refine Stacks.CategoryTheory.comp_heq_comp rfl rfl hT (heq_of_eq ?_) hX
        rw [hMe]
        have hKSpt := zariskiRestriction_top_pt S _ _ (schemeEtaleComparisonFunctor_id_obj_v S) Z
          ((eqToHom hunderS).hom.app Z y)
        exact eq_of_heq (map_fiber_mapComp_inv_congr Y.toSchPseudofunctor _
              (congrArg (fun r : Z.unop ⟶ S => r.op.toLoc) hKSpt) _ _ _)
      · refine HEq.symm ((comp_eqToHom_heq' _ _).trans ?_)
        rw [EtaleSiteHom.comp_α_hom]
        apply Stacks.CategoryTheory.comp_heq_comp
        · exact chart_obj_eq_of_heq hunderS (etalePostcompFunctor_obj_chartMap _ _ KS) Z y
        · exact congrArg (fun a => (W.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk a))) ha
        · exact congrArg (fun a => (U.v.app ⟨Z⟩).toFunctor.obj
            (ULift.up (Discrete.mk (f.φ.hom.app Z a)))) ha
        · exact hpW
        · exact congr_arg_heq (fun a => (EtaleSiteHom.α f Z a).hom) ha
    have hfinal := keyHEq.trans (aux hφy _)
    exact hfinal

end HodgeAtoms.Stack
