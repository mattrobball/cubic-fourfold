module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {F X F' X' : StackInGroupoids.{u}}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
  {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
  {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
  {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)
local notation "Chart'" => RelativeDifferentialChart (f := i') (hX := hF') (hY := hX')

set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Pseudofunctor
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "Tot" t:max => CoGrothendieck.map (t)
local notation "Phi(" A ", " B ", " r ")" =>
  (ofPresheafHom (r).1.hom : StackInGroupoids.Hom (ofAlgSpace (A).object.V) (ofAlgSpace (B).object.V))
local notation "Arr(" S ", " T ", " A ", " B ", " r ", " t ", " x ", " e ")" =>
  (@squareCellComponent (ofAlgSpace (A).object.V) S (ofAlgSpace (B).object.V) T (A).object.v t (Phi(A, B, r)) (B).object.v (r).2.symm x ≫
    (Tot (B).object.v).map e)

local notation "Veh(" A ", " B ", " v ")" =>
  (ofPresheafHom (EtaleSiteHom.φ v).hom : StackInGroupoids.Hom (ofAlgSpace (A).object.V) (ofAlgSpace (B).object.V))
local notation "Res(" S ", " B ", " v ", " x ", " u ")" =>
  ((CoGrothendieck.ι (S).toSchPseudofunctor (x).base).map
      ((EtaleSiteHom.α v (op (x).base) (x).fiber.down.as).hom) ≫ (Tot (B).object.v).map u)

/-- On a fibre the equality of the two section pairs identifies the composite arrows. -/
theorem chartRestriction_fiber
    (c d : Chart)
    (m : d.target.object ⟶ c.target.object)
    (q : d.source.object ⟶ c.source.object)
    (hq : ((sectionPairFunctor i hX hF).map m).hom.app (op d.source.object) d.square =
      ((sectionPairFunctor i hX hF).obj c.target.object).obj.map q.op c.square)
    (x : (ofAlgSpace d.source.object.V).toSchPseudofunctor.CoGrothendieck) :
    let A : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) := Phi(c.source, c.target, c.square)
    let B : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) := Phi(d.source, d.target, d.square)
    let M : StackInGroupoids.Hom (ofAlgSpace d.target.object.V) (ofAlgSpace c.target.object.V) := Veh(d.target, c.target, m)
    let Q : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace c.source.object.V) := Veh(d.source, c.source, q)
    let T := LocallyDiscrete.mk (op x.base)
    let l := (Tot Q).obj x
    let r := (Tot B).obj x
    let U := c.target.object.v
    let H := (i.app T).toFunctor
    let D := (U.app T).toFunctor
    let ai := (c.square.2.inv.as.app T).toNatTrans.app l.fiber
    let qi := (q.α T.as x.fiber.down.as).hom
    let mi := (m.α T.as r.fiber.down.as).hom
    let bi := (d.square.2.inv.as.app T).toNatTrans.app x.fiber
    ∃ t : (A.app T).toFunctor.obj l.fiber ⟶ (M.app T).toFunctor.obj r.fiber,
      H.map qi ≫ ai ≫ D.map t = bi ≫ mi := by
  intro A B M Q T l r U H D ai qi mi bi
  have key : ∀ s t : (sectionPairPresheaf i c.target.object hX hF).obj (op d.source.object),
      s = t → ∃ e : ((ofPresheafHom s.1.hom).app T).toFunctor.obj x.fiber ⟶
          ((ofPresheafHom t.1.hom).app T).toFunctor.obj x.fiber,
        (s.2.hom.as.app T).toNatTrans.app x.fiber =
          D.map e ≫ (t.2.hom.as.app T).toNatTrans.app x.fiber := by
    rintro s _ rfl
    exact ⟨𝟙 _, ((congrArg (· ≫ _) (D.map_id _)).trans (Category.id_comp _)).symm⟩
  obtain ⟨t, hh⟩ := key _ _ hq.symm
  have hl := eq_of_heq (sectionPairPresheaf_map_snd_hom_app i hX hF c.target.object q c.square T x.fiber)
  have hr := sectionPairFunctor_map_snd_hom_app i hX hF m d.source.object d.square T x.fiber
  let t' : (A.app T).toFunctor.obj l.fiber ⟶ (M.app T).toFunctor.obj r.fiber := t
  refine ⟨t', ?_⟩
  let ah := (c.square.2.hom.as.app T).toNatTrans.app l.fiber
  let qh := (q.α T.as x.fiber.down.as).inv
  let mh := (m.α T.as r.fiber.down.as).inv
  let bh := (d.square.2.hom.as.app T).toNatTrans.app x.fiber
  have ha : ai ≫ ah = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app l.fiber) c.square.2.inv_hom_id
  have hq' : qi ≫ qh = 𝟙 _ := Iso.hom_inv_id _
  have hm : mh ≫ mi = 𝟙 _ := Iso.inv_hom_id _
  have hd : bh ≫ bi = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app x.fiber) d.square.2.hom_inv_id
  have hh₁ : ah ≫ H.map qh = D.map t' ≫ mh ≫ bh :=
    hl.symm.trans (hh.trans (congrArg (D.map t' ≫ ·) hr))
  have hh' := congrArg (fun k => H.map qi ≫ ai ≫ k ≫ bi ≫ mi) hh₁
  simp only [Category.assoc, reassoc_of% ha, ← Functor.map_comp_assoc, hq',
    reassoc_of% hd, hm] at hh'
  erw [H.map_id, Category.id_comp, Category.comp_id] at hh'
  exact hh'.symm

/-- A square of étale charts preserving the section pair commutes on stack points. -/
theorem chartRestriction_point_square
    (c d : Chart)
    (m : d.target.object ⟶ c.target.object)
    (q : d.source.object ⟶ c.source.object)
    (hq : ((sectionPairFunctor i hX hF).map m).hom.app (op d.source.object) d.square =
      ((sectionPairFunctor i hX hF).obj c.target.object).obj.map q.op c.square)
    (x : (ofAlgSpace d.source.object.V).toSchPseudofunctor.CoGrothendieck)
    {y : (ofAlgSpace c.source.object.V).toSchPseudofunctor.CoGrothendieck}
    {w : (ofAlgSpace d.target.object.V).toSchPseudofunctor.CoGrothendieck}
    {z : (ofAlgSpace c.target.object.V).toSchPseudofunctor.CoGrothendieck}
    (u : (Tot (Veh(d.source, c.source, q))).obj x ⟶ y)
    (v : (Tot (Veh(d.target, c.target, m))).obj w ⟶ z)
    (a : (Tot (Phi(c.source, c.target, c.square))).obj y ⟶ z)
    (b : (Tot (Phi(d.source, d.target, d.square))).obj x ⟶ w)
    (hb : u.base ≫ a.base = b.base ≫ v.base) :
    (Tot i).map (Res(F, c.source, q, x, u)) ≫
        Arr(F, X, c.source, c.target, c.square, i, y, a) =
      Arr(F, X, d.source, d.target, d.square, i, x, b) ≫
        Res(X, c.target, m, w, v) := by
  let A : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) := Phi(c.source, c.target, c.square)
  let B : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) := Phi(d.source, d.target, d.square)
  let M : StackInGroupoids.Hom (ofAlgSpace d.target.object.V) (ofAlgSpace c.target.object.V) := Veh(d.target, c.target, m)
  let Q : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace c.source.object.V) := Veh(d.source, c.source, q)
  let T := LocallyDiscrete.mk (op x.base)
  let J := CoGrothendieck.ι (ofAlgSpace c.target.object.V).toSchPseudofunctor x.base
  let I := CoGrothendieck.ι X.toSchPseudofunctor x.base
  let l := (Tot Q).obj x
  let r := (Tot B).obj x
  let U := c.target.object.v
  let H := (i.app T).toFunctor
  let D := (U.app T).toFunctor
  let t' := (chartRestriction_fiber c d m q hq x).choose
  have hfib := (chartRestriction_fiber c d m q hq x).choose_spec
  have he : (Tot A).map u ≫ a = J.map t' ≫ (Tot M).map b ≫ v := by
    refine coGrothendieck_hom_eq_of_subsingleton _ _ ?_ (fun _ => ⟨fun s s' => hom_ofAlgSpace_eq s s'⟩)
    exact hb.trans (Category.id_comp _).symm
  have hs := coGrothendieck_map_modification_naturality
    (c.source.object.v.vcomp i) (A.vcomp U) c.square.2.inv u
  have ht := coGrothendieck_map_modification_naturality
    d.target.object.v (M.vcomp U) m.iso.hom b
  rw [map_vcomp_map, map_vcomp_map A U] at hs
  rw [map_vcomp_map M U] at ht
  let ai := (c.square.2.inv.as.app T).toNatTrans.app l.fiber
  let qi := (q.α T.as x.fiber.down.as).hom
  let mi := (m.α T.as r.fiber.down.as).hom
  let bi := (d.square.2.inv.as.app T).toNatTrans.app x.fiber
  change H.map qi ≫ ai ≫ D.map t' = bi ≫ mi at hfib
  have sc {A B C D : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
      (s : StackInGroupoids.Hom B D) (r : StackInGroupoids.Hom A C)
      (t : StackInGroupoids.Hom C D) (κ : Cell(A, D; p.vcomp s, r.vcomp t))
      (o : A.toSchPseudofunctor.CoGrothendieck) :
      squareCellComponent p s r t κ o = (CoGrothendieck.ι D.toSchPseudofunctor o.base).map
        ((κ.hom.as.app ⟨op o.base⟩).toNatTrans.app o.fiber) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom κ o))
  simp only [sc, Iso.symm_hom]
  have hmi (S : Scheme.{u}ᵒᵖ) (z : d.target.object.V.obj.obj S) :
      (m.α S z).hom = (m.iso.hom.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk z)) := by
    simp only [EtaleSiteHom.α, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rw [Functor.map_comp (Tot i), coGrothendieck_map_ι_map, Category.assoc, reassoc_of% hs,
    hmi, Category.assoc]
  conv_rhs =>
    arg 2
    erw [reassoc_of% ht]
  have hU := congrArg (fun k => (Tot U).map k) he
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, coGrothendieck_map_ι_map] at hU
  have hI := congrArg (fun z => I.map z) hfib
  simp only [Functor.map_comp] at hI
  dsimp only [mi] at hI
  rw [hmi] at hI
  conv_lhs =>
    arg 2
    arg 2
    erw [hU]
  erw [reassoc_of% hI]
  rfl

end HodgeAtoms
