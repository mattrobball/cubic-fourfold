module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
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

/-- A compatible pair of chart morphisms induces a commuting square of arrows on points. -/
theorem chartCompatible_point_square
    (cell : Cell(F', X; g.vcomp i, i'.vcomp f))
    (c : Chart) (d : Chart')
    (m : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op d.target.object))
    (q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op d.source.object))
    (hq : IsDmChartMorphismCompatible cell c d m q)
    (x : (ofAlgSpace d.source.object.V).toSchPseudofunctor.CoGrothendieck)
    {y : (ofAlgSpace c.source.object.V).toSchPseudofunctor.CoGrothendieck}
    {w : (ofAlgSpace d.target.object.V).toSchPseudofunctor.CoGrothendieck}
    {z : (ofAlgSpace c.target.object.V).toSchPseudofunctor.CoGrothendieck}
    (u : (Tot (Phi(d.source, c.source, q))).obj x ⟶ y)
    (v : (Tot (Phi(d.target, c.target, m))).obj w ⟶ z)
    (a : (Tot (Phi(c.source, c.target, c.square))).obj y ⟶ z)
    (b : (Tot (Phi(d.source, d.target, d.square))).obj x ⟶ w)
    (hb : u.base ≫ a.base = b.base ≫ v.base) :
    (Tot i).map (Arr(F', F, d.source, c.source, q, g, x, u)) ≫
        Arr(F, X, c.source, c.target, c.square, i, y, a) =
      squareCellComponent g i i' f cell ((Tot d.source.object.v).obj x) ≫
        (Tot f).map (Arr(F', X', d.source, d.target, d.square, i', x, b)) ≫
          Arr(X', X, d.target, c.target, m, f, w, v) := by
  let A : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) := Phi(c.source, c.target, c.square)
  let B : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) := Phi(d.source, d.target, d.square)
  let M : StackInGroupoids.Hom (ofAlgSpace d.target.object.V) (ofAlgSpace c.target.object.V) := Phi(d.target, c.target, m)
  let Q : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace c.source.object.V) := Phi(d.source, c.source, q)
  let T := LocallyDiscrete.mk (op x.base)
  let J := CoGrothendieck.ι (ofAlgSpace c.target.object.V).toSchPseudofunctor x.base
  let I := CoGrothendieck.ι X.toSchPseudofunctor x.base
  let l := (Tot Q).obj x
  let r := (Tot B).obj x
  let U := c.target.object.v
  let H := (i.app T).toFunctor
  let K := (f.app T).toFunctor
  let hφ := Exists.choose hq
  let t := eqToHom (C := (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj T)
    (congrArg (fun k : d.source.object.V ⟶ c.target.object.V =>
      (ULift.up (Discrete.mk (k.hom.app T.as x.fiber.down.as)) :
        (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj T)) hφ)
  have he : (Tot A).map u ≫ a = J.map t ≫ (Tot M).map b ≫ v := by
    refine coGrothendieck_hom_eq_of_subsingleton _ _ ?_ (fun _ => ⟨fun s s' => hom_ofAlgSpace_eq s s'⟩)
    exact hb.trans (Category.id_comp _).symm
  have hs := coGrothendieck_map_modification_naturality
    (c.source.object.v.vcomp i) (A.vcomp U) c.square.2.inv u
  have ht := coGrothendieck_map_modification_naturality
    (d.target.object.v.vcomp f) (M.vcomp U) m.2.inv b
  rw [map_vcomp_map, map_vcomp_map A U] at hs
  rw [map_vcomp_map, map_vcomp_map M U] at ht
  let γ := (cell.hom.as.app T).toNatTrans.app ((d.source.object.v.app T).toFunctor.obj x.fiber)
  let D := (U.app T).toFunctor
  let ai := (c.square.2.inv.as.app T).toNatTrans.app l.fiber
  let qi := (q.2.inv.as.app T).toNatTrans.app x.fiber
  let mi := (m.2.inv.as.app T).toNatTrans.app r.fiber
  let bi := (d.square.2.inv.as.app T).toNatTrans.app x.fiber
  have hfib : H.map qi ≫ ai ≫ D.map t = γ ≫ K.map bi ≫ mi := by
    have hh := Exists.choose_spec hq T.as x.fiber.down.as
    let ah := (c.square.2.hom.as.app T).toNatTrans.app l.fiber
    let qh := (q.2.hom.as.app T).toNatTrans.app x.fiber
    let mh := (m.2.hom.as.app T).toNatTrans.app r.fiber
    let bh := (d.square.2.hom.as.app T).toNatTrans.app x.fiber
    have ha : ai ≫ ah = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app l.fiber) c.square.2.inv_hom_id
    have hq' : qi ≫ qh = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app x.fiber) q.2.inv_hom_id
    have hm : mh ≫ mi = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app r.fiber) m.2.hom_inv_id
    have hd : bh ≫ bi = 𝟙 _ := congrArg (fun k => (k.as.app T).toNatTrans.app x.fiber) d.square.2.hom_inv_id
    change ah ≫ H.map qh ≫ γ = D.map t ≫ mh ≫ K.map bh at hh
    have hh' := congrArg (fun k => H.map qi ≫ ai ≫ k ≫ K.map bi ≫ mi) hh
    simp only [Category.assoc, reassoc_of% ha, ← Functor.map_comp_assoc, hq', hd] at hh'
    erw [H.map_id, K.map_id, Category.id_comp, Category.id_comp, hm, Category.comp_id] at hh'
    exact hh'.symm
  have sc {A B C D : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
      (s : StackInGroupoids.Hom B D) (r : StackInGroupoids.Hom A C)
      (t : StackInGroupoids.Hom C D) (κ : Cell(A, D; p.vcomp s, r.vcomp t))
      (o : A.toSchPseudofunctor.CoGrothendieck) :
      squareCellComponent p s r t κ o = (CoGrothendieck.ι D.toSchPseudofunctor o.base).map
        ((κ.hom.as.app ⟨op o.base⟩).toNatTrans.app o.fiber) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom κ o))
  simp only [sc, Iso.symm_hom]
  rw [Functor.map_comp (Tot i), Functor.map_comp (Tot f),
    coGrothendieck_map_ι_map, coGrothendieck_map_ι_map, Category.assoc, Category.assoc,
    reassoc_of% hs, reassoc_of% ht]
  have hU := congrArg (fun k => (Tot U).map k) he
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, coGrothendieck_map_ι_map] at hU
  have hI := congrArg (fun z => I.map z) hfib
  simp only [Functor.map_comp] at hI
  erw [hU, reassoc_of% hI]
  rfl

end HodgeAtoms
