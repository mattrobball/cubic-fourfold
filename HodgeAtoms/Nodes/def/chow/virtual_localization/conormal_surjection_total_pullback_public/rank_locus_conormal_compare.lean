module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.general
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pulling back a dual-to-conormal map along two stacked commuting squares equals pulling it
back along the composite commuting square. -/
theorem dual_to_conormal_pullback_square_comp {Z : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor}
    (f : x'' ⟶ x') (g : x' ⟶ x)
    {T T' T'' : Scheme.{u}} {i : x.base ⟶ T} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i'']
    {r : T' ⟶ T} {r' : T'' ⟶ T'}
    (c : i' ≫ r = g.base ≫ i) (c' : i'' ≫ r' = f.base ≫ i')
    (h : x'' ⟶ x) (hh : h = f ≫ g) {ρ : T'' ⟶ T} (hρ : ρ = r' ≫ r)
    (c'' : i'' ≫ ρ = h.base ≫ i)
    (q : (N.pullback x).dual.obj ⟶ i.conormal.obj) :
    (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
        (stackFiniteLocallyFree_trans N f)).inv ≫
      (Scheme.Modules.pullback f.base).map
        ((dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
            (stackFiniteLocallyFree_trans N g)).inv ≫
          (Scheme.Modules.pullback g.base).map q ≫ conormalSquareMap c) ≫
        conormalSquareMap c' =
      (dualPullbackIsoOfIso h.base (N.pullback x) (N.pullback x'')
          (stackFiniteLocallyFree_trans N h)).inv ≫
        (Scheme.Modules.pullback h.base).map q ≫ conormalSquareMap c'' := by
  subst hh hρ
  have hdual_inv :
      (dualPullbackIsoOfIso (f.base ≫ g.base) (N.pullback x) (N.pullback x'')
          (stackFiniteLocallyFree_trans N (f ≫ g))).inv =
        (dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
            (stackFiniteLocallyFree_trans N f)).inv ≫
          (Scheme.Modules.pullback f.base).map
            (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
              (stackFiniteLocallyFree_trans N g)).inv ≫
            (Scheme.Modules.pullbackComp f.base g.base).hom.app (N.pullback x).dual.obj := by
    have h1 := dualPullbackIsoOfIso_trans_comp N f g
    let e₁ := (Scheme.Modules.pullback f.base).mapIso
      (dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
        (stackFiniteLocallyFree_trans N g))
    let compIso := (Scheme.Modules.pullbackComp f.base g.base).app (N.pullback x).dual.obj
    have h' : dualPullbackIsoOfIso (f.base ≫ g.base) (N.pullback x) (N.pullback x'')
        (stackFiniteLocallyFree_trans N (f ≫ g)) =
          compIso.symm ≪≫ e₁ ≪≫
            dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
              (stackFiniteLocallyFree_trans N f) := Iso.ext h1
    exact (congrArg Iso.inv h').trans (Category.assoc _ _ _)
  have hsq_eq : (Scheme.Modules.pullback f.base).map (conormalSquareMap c) ≫
        conormalSquareMap c' =
      (Scheme.Modules.pullbackComp f.base g.base).hom.app i.conormal.obj ≫
        conormalSquareMap c'' :=
    HodgeAtoms.conormalSquareMap_pasting c c' c''
  have hn := (Scheme.Modules.pullbackComp f.base g.base).hom.naturality q
  refine Eq.symm ((congrArg (· ≫ _) hdual_inv).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) ((Scheme.Modules.pullback f.base).map_comp _ _)).trans
    (Category.assoc _ _ _)).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsq_eq.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ conormalSquareMap c')
    ((Scheme.Modules.pullback f.base).map_comp _ _).symm)

/-- Identifying the underlying presheaf of sets of a pulled-back finite locally free module with
precomposition along `CoGrothendieck.map`. -/
def pullbackPresheafIso {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (M : StackFiniteLocallyFreeModule B) :
    (stackFiniteLocallyFree_pullback p M).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat ≅
      (Pseudofunctor.CoGrothendieck.map p).op ⋙
        (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  eqToIso (congrArg (fun K => K.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (stackFiniteLocallyFree_pullback_carrier_val p M)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Forward evaluation of `pullbackPresheafIso` on a section is the identity. -/
theorem pullbackPresheafIso_hom_app {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (M : StackFiniteLocallyFreeModule B) (x : A.toSchPseudofunctor.CoGrothendieck)
    (s : (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((Pseudofunctor.CoGrothendieck.map p).obj x))) :
    (pullbackPresheafIso p M).hom.app (op x) s = s := by
  have heqApp : ∀ {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} (h : F = G)
      (X : C) (hX : F.obj X = G.obj X), (eqToIso h).hom.app X = eqToHom hX :=
    fun h X hX => by subst h; simp
  dsimp only [pullbackPresheafIso, Iso.trans_hom, NatTrans.comp_app,
    NatIso.ofComponents_hom_app, Iso.refl_hom]
  rw [heqApp _ (op x) rfl, eqToHom_refl]
  rfl

/-- Inverse evaluation of `pullbackPresheafIso` on a section is the identity. -/
theorem pullbackPresheafIso_inv_app {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (M : StackFiniteLocallyFreeModule B) (x : A.toSchPseudofunctor.CoGrothendieck)
    (s : (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((Pseudofunctor.CoGrothendieck.map p).obj x))) :
    (pullbackPresheafIso p M).inv.app (op x) s = s := by
  have heqAppSymm : ∀ {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u} (h : F = G)
      (X : C) (hX : G.obj X = F.obj X), (eqToIso h).inv.app X = eqToHom hX :=
    fun h X hX => by subst h; simp
  dsimp only [pullbackPresheafIso, Iso.trans_inv, NatTrans.comp_app,
    NatIso.ofComponents_inv_app, Iso.refl_inv]
  rw [heqAppSymm _ (op x) rfl, eqToHom_refl]
  rfl

/-- The natural isomorphism `map ψ ⋙ map p₁ ⋙ map j₁ ≅ map p₀ ⋙ map j₀` induced by a 2-isomorphism
`α : ψ ≫ (p₁ ≫ j₁) ≅ p₀ ≫ j₀`. -/
def iterPullbackMapIso
    {W₁ W₀ L₁ L₀ F₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀)) :
    Pseudofunctor.CoGrothendieck.map ψ ⋙
        (Pseudofunctor.CoGrothendieck.map p₁ ⋙ Pseudofunctor.CoGrothendieck.map j₁) ≅
      Pseudofunctor.CoGrothendieck.map p₀ ⋙ Pseudofunctor.CoGrothendieck.map j₀ :=
  Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map ψ)
      (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq p₁ j₁).symm) ≪≫
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq ψ (p₁.vcomp j₁)).symm ≪≫
    coGrothendieckMapIso α ≪≫
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq p₀ j₀)

/-- A 2-isomorphism `α : ψ ≫ (p₁ ≫ j₁) ≅ p₀ ≫ j₀` induces an isomorphism between the underlying
presheaves of sets of the iterated pullbacks of `N` along `(p₀, j₀)` and `(p₁, j₁)`. -/
def stackFiniteLocallyFree_iterPullback_presheafIso
    {W₁ W₀ L₁ L₀ F₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (N : StackFiniteLocallyFreeModule F₀) :
    (stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat ≅
      (Pseudofunctor.CoGrothendieck.map ψ).op ⋙
        ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat) :=
  let FN := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let iter₀ := pullbackPresheafIso p₀ (stackFiniteLocallyFree_pullback j₀ N) ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map p₀).op (pullbackPresheafIso j₀ N) ≪≫
    (Functor.associator (Pseudofunctor.CoGrothendieck.map p₀).op
      (Pseudofunctor.CoGrothendieck.map j₀).op FN).symm
  let iter₁ := pullbackPresheafIso p₁ (stackFiniteLocallyFree_pullback j₁ N) ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map p₁).op (pullbackPresheafIso j₁ N) ≪≫
    (Functor.associator (Pseudofunctor.CoGrothendieck.map p₁).op
      (Pseudofunctor.CoGrothendieck.map j₁).op FN).symm
  iter₀ ≪≫
    Functor.isoWhiskerRight (NatIso.op (iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α)) FN ≪≫
    Functor.associator (Pseudofunctor.CoGrothendieck.map ψ).op
      (Pseudofunctor.CoGrothendieck.map p₁ ⋙ Pseudofunctor.CoGrothendieck.map j₁).op FN ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map ψ).op iter₁.symm

/-- Evaluation of `stackFiniteLocallyFree_iterPullback_presheafIso` on a section. -/
theorem stackFiniteLocallyFree_iterPullback_presheafIso_hom_app
    {W₁ W₀ L₁ L₀ F₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (N : StackFiniteLocallyFreeModule F₀)
    (x : W₀.toSchPseudofunctor.CoGrothendieck)
    (s : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op ((Pseudofunctor.CoGrothendieck.map j₀).obj ((Pseudofunctor.CoGrothendieck.map p₀).obj x)))) :
    (stackFiniteLocallyFree_iterPullback_presheafIso p₁ j₁ p₀ j₀ ψ α N).hom.app (op x) s =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app x).op s := by
  dsimp only [stackFiniteLocallyFree_iterPullback_presheafIso, Iso.trans_hom, Iso.trans_inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom, Iso.symm_inv,
    NatIso.op_hom]
  change (pullbackPresheafIso p₁ (stackFiniteLocallyFree_pullback j₁ N)).inv.app (op ((map ψ).obj x))
      ((pullbackPresheafIso j₁ N).inv.app (op ((map p₁).obj ((map ψ).obj x)))
        ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app x).op
          ((pullbackPresheafIso j₀ N).hom.app (op ((map p₀).obj x))
            ((pullbackPresheafIso p₀ (stackFiniteLocallyFree_pullback j₀ N)).hom.app (op x) s)))) = _
  rw [pullbackPresheafIso_hom_app, pullbackPresheafIso_hom_app,
    pullbackPresheafIso_inv_app, pullbackPresheafIso_inv_app]

/-- The component of `iterPullbackMapIso` lies over the identity morphism of schemes. -/
theorem iterPullbackMapIso_hom_app_base
    {W₁ W₀ L₁ L₀ F₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (x : W₀.toSchPseudofunctor.CoGrothendieck) :
    ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app x).base = 𝟙 x.base := by
  have hFunEq : ∀ {C : Type (u + 1)} [Category.{u} C]
      {F G : C ⥤ F₀.toSchPseudofunctor.CoGrothendieck}
      (h : F = G) (z : C) (hb : (F.obj z).base = (G.obj z).base),
      ((eqToIso h).hom.app z).base = eqToHom hb := by
    intro C _ F G h z hb; subst h; rfl
  have h1 : ((eqToIso (map_comp_eq p₁ j₁).symm).hom.app ((map ψ).obj x)).base = 𝟙 x.base :=
    (hFunEq (map_comp_eq p₁ j₁).symm ((map ψ).obj x) rfl).trans (eqToHom_refl _ _)
  have h2 : ((eqToIso (map_comp_eq ψ (p₁.vcomp j₁)).symm).hom.app x).base = 𝟙 x.base :=
    (hFunEq (map_comp_eq ψ (p₁.vcomp j₁)).symm x rfl).trans (eqToHom_refl _ _)
  have h3 : ((eqToIso (map_comp_eq p₀ j₀)).hom.app x).base = 𝟙 x.base :=
    (hFunEq (map_comp_eq p₀ j₀) x rfl).trans (eqToHom_refl _ _)
  have h4 : ((coGrothendieckMapIso α).hom.app x).base = 𝟙 x.base := by
    rw [coGrothendieckMapIso_hom_app]; rfl
  have hcomp_id : ∀ {S : Scheme.{u}} (a b c d : S ⟶ S),
      a = 𝟙 S → b = 𝟙 S → c = 𝟙 S → d = 𝟙 S → a ≫ b ≫ c ≫ d = 𝟙 S := by
    rintro S _ _ _ _ rfl rfl rfl rfl; simp
  exact hcomp_id _ _ _ _ h1 h2 h4 h3

/-- The inverse component of `iterPullbackMapIso` lies over the identity morphism of schemes. -/
theorem iterPullbackMapIso_inv_app_base
    {W₁ W₀ L₁ L₀ F₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (x : W₀.toSchPseudofunctor.CoGrothendieck) :
    ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).inv.app x).base = 𝟙 x.base := by
  have hinv_base : ∀ {U V : Scheme.{u}} {f : U ⟶ V} {g : V ⟶ U}
      (h : U = V), f = eqToHom h → f ≫ g = 𝟙 U → g = eqToHom h.symm := by
    intro U V f g h hhom hcomp
    subst h
    rw [eqToHom_refl] at hhom ⊢
    rw [hhom, Category.id_comp] at hcomp
    exact hcomp
  exact hinv_base (U := ((map ψ ⋙ (map p₁ ⋙ map j₁)).obj x).base)
    (V := ((map p₀ ⋙ map j₀).obj x).base) rfl
    (iterPullbackMapIso_hom_app_base p₁ j₁ p₀ j₀ ψ α x)
    (congrArg (fun k => k.base) ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom_inv_id_app x))

/-- Evaluating `(map fF).map` on a component of `iterPullbackMapIso` computes the fibre action of
`fF` on the 2-cell `α`. -/
theorem iterPullbackMapIso_hom_app_map
    {W₁ W₀ L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    (p₁ : StackInGroupoids.Hom W₁ L₁) (j₁ : StackInGroupoids.Hom L₁ F₀)
    (p₀ : StackInGroupoids.Hom W₀ L₀) (j₀ : StackInGroupoids.Hom L₀ F₀)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
      (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀))
    (fF : StackInGroupoids.Hom F₀ X₀) (x : W₀.toSchPseudofunctor.CoGrothendieck) :
    (map fF).map ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app x) =
      (Pseudofunctor.CoGrothendieck.ι X₀.toSchPseudofunctor x.base).map
        ((fF.app ⟨op x.base⟩).toFunctor.map ((α.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) := by
  have hFunEq : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D}
      (h : F = G) (z : C),
      (eqToIso h).hom.app z = eqToHom (congrArg (fun K => K.obj z) h) := fun h z => by
    subst h; simp
  have h1 := hFunEq (map_comp_eq p₁ j₁).symm ((map ψ).obj x)
  have h2 := hFunEq (map_comp_eq ψ (p₁.vcomp j₁)).symm x
  have h3 := hFunEq (map_comp_eq p₀ j₀) x
  have hcomp_app :
      (iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app x =
        (eqToIso (map_comp_eq p₁ j₁).symm).hom.app ((map ψ).obj x) ≫
          (eqToIso (map_comp_eq ψ (p₁.vcomp j₁)).symm).hom.app x ≫
          (coGrothendieckMapIso α).hom.app x ≫
          (eqToIso (map_comp_eq p₀ j₀)).hom.app x := rfl
  have h4 : (map fF).map ((coGrothendieckMapIso α).hom.app x) =
      (Pseudofunctor.CoGrothendieck.ι X₀.toSchPseudofunctor x.base).map
        ((fF.app ⟨op x.base⟩).toFunctor.map ((α.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) := by
    rw [coGrothendieckMapIso_hom_app, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  have hdrop : ∀ {a b : F₀.toSchPseudofunctor.CoGrothendieck}
      (e1 e2 : a = a) (e3 : b = b) (g : a ⟶ b),
      (map fF).map (eqToHom e1 ≫ eqToHom e2 ≫ g ≫ eqToHom e3) = (map fF).map g := by
    intro a b e1 e2 e3 g; simp
  rw [hcomp_app, h1, h2, h3]
  exact (hdrop _ _ _ _).trans h4

/-- Pulling back a restricted conormal surjection `q₁` on a chart `B₁` over `A₁` equals pulling
back the ambient conormal surjection `q` from a chart `A_F` along the composite arrow `κ₁`. -/
theorem conormal_restriction_chart_eq
    {W₁ Z L₁ F₀ X₀ : StackInGroupoids.{u}}
    {w₁ : StackInGroupoids.Hom W₁ Z}
    {p₁ : StackInGroupoids.Hom W₁ L₁}
    {j₁ : StackInGroupoids.Hom L₁ F₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    (q : StackConormalSurjection fF N)
    (q₁ : StackConormalSurjection f₁ (stackFiniteLocallyFree_pullback j₁ N))
    (cellL₁ : (j₁ ≫ fF : L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f₁)
    (B₁ : ClosedBaseChangeChart w₁)
    (A₁ : ClosedBaseChangeChart f₁) (hA₁ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t)
    (a₁ : (map p₁).obj B₁.u ⟶ A₁.u)
    {b₁_base : B₁.T ⟶ A₁.T}
    (sq₁ : IsPullback B₁.immersion (show B₁.u.base ⟶ A₁.u.base from a₁.base) b₁_base A₁.immersion)
    (A_F : ClosedBaseChangeChart fF) (hA_F : IsRepresentableWith (HoldsViaSome @Smooth) A_F.t)
    (α₁ : (map j₁).obj A₁.u ⟶ A_F.u)
    (β₁ : schemePointObject A₁.t ⟶ schemePointObject A_F.t)
    (hα₁ : (map fF).map α₁ ≫ A_F.arrow =
      ((Pseudofunctor.CoGrothendieck.mapCompIso j₁ fF).inv.app A₁.u ≫
        (totalModificationComponent cellL₁ A₁.u).hom) ≫ A₁.arrow ≫ β₁)
    (hq₁_at :
      (Scheme.Modules.pullback (show A₁.u.base ⟶ A_F.u.base from α₁.base)).map (q.map A_F hA_F) ≫
          @conormalSquareMap A_F.u.base A₁.u.base A_F.T A₁.T A_F.immersion A₁.immersion
            α₁.base β₁.base A_F.closed A₁.closed (by
              have hbase :
                  (show A₁.u.base ⟶ A_F.u.base from α₁.base) ≫
                      (show A_F.u.base ⟶ A_F.T from A_F.arrow.base) =
                    (𝟙 A₁.u.base ≫ 𝟙 A₁.u.base) ≫
                      (show A₁.u.base ⟶ A₁.T from A₁.arrow.base) ≫
                        (show A₁.T ⟶ A_F.T from β₁.base) := by
                have h := congrArg
                  (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ) hα₁
                simp only [Functor.map_comp] at h
                exact h
              rw [Category.id_comp, Category.id_comp] at hbase
              exact hbase.symm) =
        (dualPullbackIsoOfIso (show A₁.u.base ⟶ A_F.u.base from α₁.base) (N.pullback A_F.u)
          ((stackFiniteLocallyFree_pullback j₁ N).pullback A₁.u)
          (stackFiniteLocallyFree_trans N α₁)).hom ≫ q₁.map A₁ hA₁)
    (hsq_κ₁ : B₁.immersion ≫ (b₁_base ≫ β₁.base) =
      ((map j₁).map a₁ ≫ α₁).base ≫ A_F.immersion) :
    (dualPullbackIsoOfIso a₁.base ((stackFiniteLocallyFree_pullback j₁ N).pullback A₁.u)
        ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).pullback B₁.u)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j₁ N) a₁)).inv ≫
      (Scheme.Modules.pullback a₁.base).map (q₁.map A₁ hA₁) ≫
      @conormalCartesianMap A₁.u.base B₁.u.base A₁.T B₁.T A₁.immersion B₁.immersion
        a₁.base b₁_base A₁.closed B₁.closed sq₁ =
      (dualPullbackIsoOfIso ((map j₁).map a₁ ≫ α₁).base (N.pullback A_F.u)
          (N.pullback ((map j₁).obj ((map p₁).obj B₁.u)))
          (stackFiniteLocallyFree_trans N ((map j₁).map a₁ ≫ α₁))).inv ≫
        (Scheme.Modules.pullback ((map j₁).map a₁ ≫ α₁).base).map (q.map A_F hA_F) ≫
        conormalSquareMap hsq_κ₁ := by
  have hsq_α₁ : A₁.immersion ≫ β₁.base = α₁.base ≫ A_F.immersion := by
    have hbase :
        (show A₁.u.base ⟶ A_F.u.base from α₁.base) ≫
            (show A_F.u.base ⟶ A_F.T from A_F.arrow.base) =
          (𝟙 A₁.u.base ≫ 𝟙 A₁.u.base) ≫
            (show A₁.u.base ⟶ A₁.T from A₁.arrow.base) ≫
              (show A₁.T ⟶ A_F.T from β₁.base) := by
      have h := congrArg
        (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ) hα₁
      simp only [Functor.map_comp] at h
      exact h
    rw [Category.id_comp, Category.id_comp] at hbase
    exact hbase.symm
  have hq₁_eq : q₁.map A₁ hA₁ =
      (dualPullbackIsoOfIso α₁.base (N.pullback A_F.u)
          ((stackFiniteLocallyFree_pullback j₁ N).pullback A₁.u)
          (stackFiniteLocallyFree_trans N α₁)).inv ≫
        (Scheme.Modules.pullback α₁.base).map (q.map A_F hA_F) ≫
        conormalSquareMap hsq_α₁ :=
    ((Iso.inv_comp_eq _).2 hq₁_at).symm
  rw [hq₁_eq, conormalCartesianMap_eq_conormalSquareMap sq₁,
    stackFiniteLocallyFree_trans_pullback j₁ N a₁]
  exact dual_to_conormal_pullback_square_comp N ((map j₁).map a₁) α₁ hsq_α₁ sq₁.w
    ((map j₁).map a₁ ≫ α₁) rfl rfl hsq_κ₁ (q.map A_F hA_F)

/-- Comparing the pulled-back dual-to-conormal linear maps on two closed base-change charts
`B` (of `w₁`) and `B₀` (of `w₀`) connected by `gW : ψ(B₀.u) ⟶ B.u` and `gZ : B₀.T ⟶ B.T`,
when both conormal surjections `q₁` and `q₀` restrict a common conormal surjection `q` on `fF`. -/
theorem conormal_restriction_pullback_eq
    {W₁ W₀ Z L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    {w₁ : StackInGroupoids.Hom W₁ Z} {w₀ : StackInGroupoids.Hom W₀ Z}
    {p₁ : StackInGroupoids.Hom W₁ L₁} {p₀ : StackInGroupoids.Hom W₀ L₀}
    {j₁ : StackInGroupoids.Hom L₁ F₀} {j₀ : StackInGroupoids.Hom L₀ F₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀} {f₀ : StackInGroupoids.Hom L₀ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀}
    {pZ : StackInGroupoids.Hom Z X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    (q : StackConormalSurjection fF N)
    (q₁ : StackConormalSurjection f₁ (stackFiniteLocallyFree_pullback j₁ N))
    (q₀ : StackConormalSurjection f₀ (stackFiniteLocallyFree_pullback j₀ N))
    (cell₁ : (show W₁.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor from p₁) ≫
        (show L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₁) ≅
      (show W₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w₁) ≫
        (show Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (cell₀ : (show W₀.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor from p₀) ≫
        (show L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
      (show W₀.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w₀) ≫
        (show Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (cellL₁ : (j₁ ≫ fF : L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f₁)
    (hq₁ : ∀ (A' : ClosedBaseChangeChart f₁) (A : ClosedBaseChangeChart fF)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : (map j₁).obj A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (hcomm : (map fF).map a ≫ A.arrow =
        ((Pseudofunctor.CoGrothendieck.mapCompIso j₁ fF).inv.app A'.u ≫
          (totalModificationComponent cellL₁ A'.u).hom) ≫ A'.arrow ≫ b),
      (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
          @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
            a.base b.base A.closed A'.closed (by
              have hbase :
                  (show A'.u.base ⟶ A.u.base from a.base) ≫
                      (show A.u.base ⟶ A.T from A.arrow.base) =
                    (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                      (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                        (show A'.T ⟶ A.T from b.base) := by
                have h :=
                  congrArg (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ)
                    hcomm
                simp only [Functor.map_comp] at h
                exact h
              rw [Category.id_comp, Category.id_comp] at hbase
              exact hbase.symm) =
        (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j₁ N).pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ q₁.map A' hA')
    (cellL₀ : (j₀ ≫ fF : L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f₀)
    (hq₀ : ∀ (A' : ClosedBaseChangeChart f₀) (A : ClosedBaseChangeChart fF)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : (map j₀).obj A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (hcomm : (map fF).map a ≫ A.arrow =
        ((Pseudofunctor.CoGrothendieck.mapCompIso j₀ fF).inv.app A'.u ≫
          (totalModificationComponent cellL₀ A'.u).hom) ≫ A'.arrow ≫ b),
      (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
          @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
            a.base b.base A.closed A'.closed (by
              have hbase :
                  (show A'.u.base ⟶ A.u.base from a.base) ≫
                      (show A.u.base ⟶ A.T from A.arrow.base) =
                    (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                      (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                        (show A'.T ⟶ A.T from b.base) := by
                have h :=
                  congrArg (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ)
                    hcomm
                simp only [Functor.map_comp] at h
                exact h
              rw [Category.id_comp, Category.id_comp] at hbase
              exact hbase.symm) =
        (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j₀ N).pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ q₀.map A' hA')
    (B₁ : ClosedBaseChangeChart w₁) (B₀ : ClosedBaseChangeChart w₀)
    (A₁ : ClosedBaseChangeChart f₁) (hA₁ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t)
    (a₁ : (map p₁).obj B₁.u ⟶ A₁.u)
    (b₁ : (map pZ).obj (schemePointObject B₁.t) ⟶ schemePointObject A₁.t)
    (hab₁ : (map f₁).map a₁ ≫ A₁.arrow =
      squareCellComponent p₁ f₁ w₁ pZ cell₁ B₁.u ≫ (map pZ).map B₁.arrow ≫ b₁)
    (sq₁ : IsPullback B₁.immersion (show B₁.u.base ⟶ A₁.u.base from a₁.base)
      (show B₁.T ⟶ A₁.T from b₁.base) A₁.immersion)
    (A₀ : ClosedBaseChangeChart f₀) (hA₀ : IsRepresentableWith (HoldsViaSome @Smooth) A₀.t)
    (a₀ : (map p₀).obj B₀.u ⟶ A₀.u)
    (b₀ : (map pZ).obj (schemePointObject B₀.t) ⟶ schemePointObject A₀.t)
    (hab₀ : (map f₀).map a₀ ≫ A₀.arrow =
      squareCellComponent p₀ f₀ w₀ pZ cell₀ B₀.u ≫ (map pZ).map B₀.arrow ≫ b₀)
    (sq₀ : IsPullback B₀.immersion (show B₀.u.base ⟶ A₀.u.base from a₀.base)
      (show B₀.T ⟶ A₀.T from b₀.base) A₀.immersion)
    (A_F : ClosedBaseChangeChart fF) (hA_F : IsRepresentableWith (HoldsViaSome @Smooth) A_F.t)
    (β₁ : schemePointObject A₁.t ⟶ schemePointObject A_F.t)
    (β₀ : schemePointObject A₀.t ⟶ schemePointObject A_F.t)
    (gZ_base : B₀.T ⟶ B₁.T)
    (hβ_base : gZ_base ≫ (b₁.base ≫ β₁.base) = b₀.base ≫ β₀.base)
    (g_N : (map j₀).obj ((map p₀).obj B₀.u) ⟶ (map j₁).obj ((map p₁).obj B₁.u))
    (sqB : IsPullback B₀.immersion g_N.base gZ_base B₁.immersion)
    (hg_N_comm :
      (map fF).map g_N ≫
          conormalCellComponent cellL₁ ((map p₁).obj B₁.u) ≫
          squareCellComponent p₁ f₁ w₁ pZ cell₁ B₁.u ≫
          (map pZ).map B₁.arrow ≫ b₁ ≫ β₁ =
        conormalCellComponent cellL₀ ((map p₀).obj B₀.u) ≫
          squareCellComponent p₀ f₀ w₀ pZ cell₀ B₀.u ≫
          (map pZ).map B₀.arrow ≫ b₀ ≫ β₀) :
    (dualPullbackIsoOfIso g_N.base
        (N.pullback ((map j₁).obj ((map p₁).obj B₁.u)))
        (N.pullback ((map j₀).obj ((map p₀).obj B₀.u)))
        (stackFiniteLocallyFree_trans N g_N)).inv ≫
      (Scheme.Modules.pullback g_N.base).map
        ((dualPullbackIsoOfIso a₁.base ((stackFiniteLocallyFree_pullback j₁ N).pullback A₁.u)
            ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).pullback B₁.u)
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j₁ N) a₁)).inv ≫
          (Scheme.Modules.pullback a₁.base).map (q₁.map A₁ hA₁) ≫
          @conormalCartesianMap A₁.u.base B₁.u.base A₁.T B₁.T A₁.immersion B₁.immersion
            a₁.base b₁.base A₁.closed B₁.closed sq₁) ≫
      conormalCartesianMap sqB =
      (dualPullbackIsoOfIso a₀.base ((stackFiniteLocallyFree_pullback j₀ N).pullback A₀.u)
          ((stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)).pullback B₀.u)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j₀ N) a₀)).inv ≫
        (Scheme.Modules.pullback a₀.base).map (q₀.map A₀ hA₀) ≫
        @conormalCartesianMap A₀.u.base B₀.u.base A₀.T B₀.T A₀.immersion B₀.immersion
          a₀.base b₀.base A₀.closed B₀.closed sq₀ := by
  -- Obtain α₁ : j₁(A₁.u) ⟶ A_F.u and α₀ : j₀(A₀.u) ⟶ A_F.u from A_F.cartesian
  obtain ⟨α₁, hα₁, -⟩ := (terminal_arrow_iff A_F.arrow).1 A_F.cartesian ((map j₁).obj A₁.u)
    (conormalCellComponent cellL₁ A₁.u ≫ A₁.arrow ≫ β₁)
  obtain ⟨α₀, hα₀, -⟩ := (terminal_arrow_iff A_F.arrow).1 A_F.cartesian ((map j₀).obj A₀.u)
    (conormalCellComponent cellL₀ A₀.u ≫ A₀.arrow ≫ β₀)
  let κ₁ : (map j₁).obj ((map p₁).obj B₁.u) ⟶ A_F.u := (map j₁).map a₁ ≫ α₁
  let κ₀ : (map j₀).obj ((map p₀).obj B₀.u) ⟶ A_F.u := (map j₀).map a₀ ≫ α₀
  -- Prove g_N ≫ κ₁ = κ₀ via eq_of_map_comp_chartArrow_eq A_F
  have hκ_eq : g_N ≫ κ₁ = κ₀ := by
    apply eq_of_map_comp_chartArrow_eq A_F
    have hL : (map fF).map κ₁ ≫ A_F.arrow =
        conormalCellComponent cellL₁ ((map p₁).obj B₁.u) ≫
          squareCellComponent p₁ f₁ w₁ pZ cell₁ B₁.u ≫
          (map pZ).map B₁.arrow ≫ b₁ ≫ β₁ := by
      dsimp only [κ₁]
      rw [Functor.map_comp, Category.assoc, hα₁,
        ← Category.assoc ((map fF).map ((map j₁).map a₁)),
        conormalCellComponent_naturality cellL₁ a₁, Category.assoc,
        ← Category.assoc ((map f₁).map a₁), hab₁]
      simp only [Category.assoc]
    have hR : (map fF).map κ₀ ≫ A_F.arrow =
        conormalCellComponent cellL₀ ((map p₀).obj B₀.u) ≫
          squareCellComponent p₀ f₀ w₀ pZ cell₀ B₀.u ≫
          (map pZ).map B₀.arrow ≫ b₀ ≫ β₀ := by
      dsimp only [κ₀]
      rw [Functor.map_comp, Category.assoc, hα₀,
        ← Category.assoc ((map fF).map ((map j₀).map a₀)),
        conormalCellComponent_naturality cellL₀ a₀, Category.assoc,
        ← Category.assoc ((map f₀).map a₀), hab₀]
      simp only [Category.assoc]
    rw [Functor.map_comp, Category.assoc, hL, hR]
    exact hg_N_comm
  -- Express q₁.map A₁ hA₁ and q₀.map A₀ hA₀ in terms of q.map A_F hA_F
  have hα₁' : (map fF).map α₁ ≫ A_F.arrow =
      ((Pseudofunctor.CoGrothendieck.mapCompIso j₁ fF).inv.app A₁.u ≫
        (totalModificationComponent cellL₁ A₁.u).hom) ≫ A₁.arrow ≫ β₁ := by
    rw [← conormalCellComponent_eq cellL₁ A₁.u]; exact hα₁
  have hα₀' : (map fF).map α₀ ≫ A_F.arrow =
      ((Pseudofunctor.CoGrothendieck.mapCompIso j₀ fF).inv.app A₀.u ≫
        (totalModificationComponent cellL₀ A₀.u).hom) ≫ A₀.arrow ≫ β₀ := by
    rw [← conormalCellComponent_eq cellL₀ A₀.u]; exact hα₀
  have hq₁_at := hq₁ A₁ A_F hA₁ hA_F α₁ β₁ hα₁'
  have hq₀_at := hq₀ A₀ A_F hA₀ hA_F α₀ β₀ hα₀'
  have hsq_κ₁ : B₁.immersion ≫ (b₁.base ≫ β₁.base) = κ₁.base ≫ A_F.immersion := by
    have h1 := sq₁.w
    have h2 : A₁.immersion ≫ β₁.base = α₁.base ≫ A_F.immersion := by
      have h := congrArg
        (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ) hα₁'
      simp only [Functor.map_comp] at h
      have h' : α₁.base ≫ A_F.immersion = (𝟙 _ ≫ 𝟙 _) ≫ A₁.immersion ≫ β₁.base := h
      rw [Category.id_comp, Category.id_comp] at h'
      exact h'.symm
    change B₁.immersion ≫ (b₁.base ≫ β₁.base) = (a₁.base ≫ α₁.base) ≫ A_F.immersion
    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
  have hsq_κ₀ : B₀.immersion ≫ (b₀.base ≫ β₀.base) = κ₀.base ≫ A_F.immersion := by
    have h1 := sq₀.w
    have h2 : A₀.immersion ≫ β₀.base = α₀.base ≫ A_F.immersion := by
      have h := congrArg
        (fun φ => (Pseudofunctor.CoGrothendieck.forget X₀.toSchPseudofunctor).map φ) hα₀'
      simp only [Functor.map_comp] at h
      have h' : α₀.base ≫ A_F.immersion = (𝟙 _ ≫ 𝟙 _) ≫ A₀.immersion ≫ β₀.base := h
      rw [Category.id_comp, Category.id_comp] at h'
      exact h'.symm
    change B₀.immersion ≫ (b₀.base ≫ β₀.base) = (a₀.base ≫ α₀.base) ≫ A_F.immersion
    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
  have hqB₁ := conormal_restriction_chart_eq q q₁ cellL₁ B₁ A₁ hA₁ a₁ sq₁ A_F hA_F α₁ β₁ hα₁'
    hq₁_at hsq_κ₁
  have hqB₀ := conormal_restriction_chart_eq q q₀ cellL₀ B₀ A₀ hA₀ a₀ sq₀ A_F hA_F α₀ β₀ hα₀'
    hq₀_at hsq_κ₀
  rw [hqB₁, hqB₀, conormalCartesianMap_eq_conormalSquareMap sqB]
  exact dual_to_conormal_pullback_square_comp N g_N κ₁ hsq_κ₁ sqB.w κ₀ hκ_eq.symm
    hβ_base.symm hsq_κ₀ (q.map A_F hA_F)

end HodgeAtoms.Stack
