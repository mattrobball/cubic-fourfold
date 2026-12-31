module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import Oka.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded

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

set_option backward.isDefEq.respectTransparency false in
/-- A morphism `U'_{F'} ⟶ U_F` over `g` is compatible with a morphism `U' ⟶ U` over `f` when the
square of étale objects commutes, and the 2-cells of the two morphisms, the two charts and the
square of stacks agree on it. -/
def IsDmChartMorphismCompatible
    (cell : Cell(F', X; Pseudofunctor.StrongTrans.vcomp g i,
      Pseudofunctor.StrongTrans.vcomp i' f))
    (c : Chart) (c' : Chart')
    (m : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op c'.target.object))
    (q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object)) :
    Prop :=
  ∃ hφ : q.1 ≫ c.square.1 = c'.square.1 ≫ m.1,
    ∀ (T : Scheme.{u}ᵒᵖ) (x : c'.source.object.V.obj.obj T),
      (c.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app T x))) ≫
          (i.app ⟨T⟩).toFunctor.map
            ((q.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
          (cell.hom.as.app ⟨T⟩).toNatTrans.app
            ((c'.source.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
        (c.target.object.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun k : c'.source.object.V ⟶ c.target.object.V =>
              (ULift.up (Discrete.mk (k.hom.app T x)) :
                (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨T⟩)) hφ)) ≫
          (m.2.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) ≫
          (f.app ⟨T⟩).toFunctor.map
            ((c'.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))

private theorem isTwoCartesianWithCell_lift_isEquivalence
    {A B C D : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom B D} {f : StackInGroupoids.Hom C D}
    {g : StackInGroupoids.Hom A B} {i' : StackInGroupoids.Hom A C}
    {cell : Cell(A, D; g.vcomp i, i'.vcomp f)}
    (h : IsTwoCartesianWithCell i f g i' cell) (T : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f g i' cell).app ⟨T⟩).toFunctor.IsEquivalence := by
  have hextract : ∀ (P : SchPseudofunctor.{u})
      (k : P ⟶ B.toSchPseudofunctor) (l : P ⟶ C.toSchPseudofunctor)
      (cl : @Iso (P ⟶ D.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (k ≫ i) (l ≫ f))
      (sq : TwoCartesianSquare i f)
      (ha : sq.apex = P) (hf : HEq sq.fst k) (hs : HEq sq.snd l) (hc : HEq sq.comm cl),
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f k l cl).app ⟨T⟩).toFunctor.IsEquivalence := by
    intro P k l cl sq ha hf hs hc
    subst P
    cases eq_of_heq hf
    cases eq_of_heq hs
    cases eq_of_heq hc
    have hEq := sq.isEquivalence T
    have hi : Pseudofunctor.StrongTrans.isoApp sq.comm ⟨T⟩ =
        Iso.mk (sq.comm.hom.as.app ⟨T⟩) (sq.comm.inv.as.app ⟨T⟩)
          (congrArg (fun m => m.as.app ⟨T⟩) sq.comm.hom_inv_id)
          (congrArg (fun m => m.as.app ⟨T⟩) sq.comm.inv_hom_id) := by
      apply Iso.ext
      exact Pseudofunctor.StrongTrans.isoApp_hom _ _
    rw [hi] at hEq
    exact hEq
  obtain ⟨sq, ha, hf, hs, hc⟩ := h.exists_square
  exact hextract _ g i' cell sq ha hf hs hc

private theorem ulift_discrete_eq_chart {α : Type u} (x : ULift.{u + 1} (Discrete α)) :
    x = ULift.up (Discrete.mk x.down.as) := by
  cases x with | up x => cases x with | mk x => rfl

private def ofPresheafHom_vcomp_iso {U V W : AlgSpace.{u}}
    (a : U ⟶ V) (b : V ⟶ W) :
    Cell(ofAlgSpace U, ofAlgSpace W;
      ofPresheafHom a.hom ≫ ofPresheafHom b.hom,
      ofPresheafHom (a ≫ b).hom) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
      cases x with | up x => cases y with | up y =>
      cases x with | mk x => cases y with | mk y =>
      have h : x = y := Discrete.eq_of_hom f; subst h
      rfl)))
    (fun {T₁ T₂} u => by
      apply Cat.Hom₂.ext; ext x
      cases x with | up x => cases x with | mk x =>
      exact Subsingleton.elim _ _)

private theorem dmChartSquare_isPullback_of_bijective
    {A B C D : Scheme.{u}} {f₁ : A ⟶ B} {f₂ : A ⟶ C} {g₁ : B ⟶ D} {g₂ : C ⟶ D}
    (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (hbij : ∀ T : Scheme.{u}, ∀ (b : T ⟶ B) (c : T ⟶ C),
      b ≫ g₁ = c ≫ g₂ → ∃! a : T ⟶ A, a ≫ f₁ = b ∧ a ≫ f₂ = c) :
    IsPullback f₁ f₂ g₁ g₂ :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => (hbij s.pt s.fst s.snd s.condition).choose)
    (fun s => (hbij s.pt s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (hbij s.pt s.fst s.snd s.condition).choose_spec.1.2)
    (fun s m hm1 hm2 => (hbij s.pt s.fst s.snd s.condition).choose_spec.2 m ⟨hm1, hm2⟩))

set_option backward.isDefEq.respectTransparency false in
/-- In a 2-Cartesian square with `i` a closed immersion, a morphism `U' ⟶ U` of étale scheme
charts over `f` induces a unique compatible morphism `U'_{F'} ⟶ U_F` of their base changes, and
the resulting square of schemes is Cartesian. -/
@[blueprint "dm_chart_square_cartesian"]
theorem dmChartSquare_isPullback (hi : Stack.IsClosedImmersion i)
    (cell : Cell(F', X; Pseudofunctor.StrongTrans.vcomp g i,
      Pseudofunctor.StrongTrans.vcomp i' f))
    (hcell : IsTwoCartesianWithCell i f g i' cell)
    (c : Chart) (hc : IsDmCartesianChart c) (c' : Chart') (hc' : IsDmCartesianChart c')
    (m : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op c'.target.object)) :
    (∃! q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object),
      IsDmChartMorphismCompatible cell c c' m q) ∧
    ∀ q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object),
      IsDmChartMorphismCompatible cell c c' m q →
      IsPullback c'.schemeMap (relativeChartMap g hF' hF c'.source c.source q)
        (relativeChartMap f hX' hX c'.target c.target m) c.schemeMap := by
  let Lc := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i c.target.object.v c.source.object.v
    (ofPresheafHom c.square.1.hom) c.square.2.symm
  let Ec := fun T : Scheme.{u}ᵒᵖ => (Lc.app ⟨T⟩).toFunctor
  have hEc : ∀ T : Scheme.{u}ᵒᵖ, (Ec T).IsEquivalence :=
    isTwoCartesianWithCell_lift_isEquivalence hc.isTwoCartesianWithCell
  let Lc' := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i' c'.target.object.v c'.source.object.v
    (ofPresheafHom c'.square.1.hom) c'.square.2.symm
  let Ec' := fun T : Scheme.{u}ᵒᵖ => (Lc'.app ⟨T⟩).toFunctor
  have hEc' : ∀ T : Scheme.{u}ᵒᵖ, (Ec' T).IsEquivalence :=
    isTwoCartesianWithCell_lift_isEquivalence hc'.isTwoCartesianWithCell
  let Lcell := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f g i' cell
  let Ecell := fun T : Scheme.{u}ᵒᵖ => (Lcell.app ⟨T⟩).toFunctor
  have hEcell : ∀ T : Scheme.{u}ᵒᵖ, (Ecell T).IsEquivalence :=
    isTwoCartesianWithCell_lift_isEquivalence hcell
  -- The 2-cell for (v'_{F'} ≫ g) ≫ i ≅ (ofPresheafHom (c'.sq.1 ≫ m.1)) ≫ v_X
  let v' : (ofAlgSpace c'.source.object.V).toSchPseudofunctor ⟶ F'.toSchPseudofunctor :=
    c'.source.object.v
  let cell' : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ (i' ≫ f) := cell
  let cellTgt1a : (v' ≫ g) ≫ i ≅ v' ≫ (g ≫ i) := α_ v' g i
  let cellTgt1b : v' ≫ (g ≫ i) ≅ v' ≫ (i' ≫ f) := v' ◁ᵢ cell'
  let cellTgt1c : v' ≫ (i' ≫ f) ≅ (v' ≫ i') ≫ f := (α_ v' i' f).symm
  let cellTgt1 : Cell(ofAlgSpace c'.source.object.V, X;
      (c'.source.object.v ≫ g) ≫ i,
      (c'.source.object.v ≫ i') ≫ f) :=
    (cellTgt1a ≪≫ cellTgt1b) ≪≫ cellTgt1c
  let w' : (ofAlgSpace c'.source.object.V).toSchPseudofunctor ⟶
      (ofAlgSpace c'.target.object.V).toSchPseudofunctor := ofPresheafHom c'.square.1.hom
  let u' : (ofAlgSpace c'.target.object.V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor :=
    c'.target.object.v
  let wM : (ofAlgSpace c'.target.object.V).toSchPseudofunctor ⟶
      (ofAlgSpace c.target.object.V).toSchPseudofunctor := ofPresheafHom m.1.hom
  let u : (ofAlgSpace c.target.object.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    c.target.object.v
  let csq2 : v' ≫ i' ≅ w' ≫ u' := c'.square.2.symm
  let m2 : u' ≫ f ≅ wM ≫ u := m.2.symm
  let cellTgt2a : (v' ≫ i') ≫ f ≅ (w' ≫ u') ≫ f := csq2 ▷ᵢ f
  let cellTgt2b : (w' ≫ u') ≫ f ≅ w' ≫ (u' ≫ f) := α_ w' u' f
  let cellTgt2c : w' ≫ (u' ≫ f) ≅ w' ≫ (wM ≫ u) := w' ◁ᵢ m2
  let cellTgt2d : w' ≫ (wM ≫ u) ≅ (w' ≫ wM) ≫ u := (α_ w' wM u).symm
  let cellTgt2 : (v' ≫ i') ≫ f ≅ (w' ≫ wM) ≫ u :=
    ((cellTgt2a ≪≫ cellTgt2b) ≪≫ cellTgt2c) ≪≫ cellTgt2d
  let vcompIso : w' ≫ wM ≅ ofPresheafHom (c'.square.1 ≫ m.1).hom :=
    ofPresheafHom_vcomp_iso c'.square.1 m.1
  let cellTgt3 : (w' ≫ wM) ≫ u ≅ ofPresheafHom (c'.square.1 ≫ m.1).hom ≫ u :=
    vcompIso ▷ᵢ u
  let cellTgt : Cell(ofAlgSpace c'.source.object.V, X;
      (c'.source.object.v ≫ g) ≫ i,
      ofPresheafHom (c'.square.1 ≫ m.1).hom ≫ c.target.object.v) :=
    (cellTgt1 ≪≫ cellTgt2) ≪≫ cellTgt3
  let Mtgt := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i c.target.object.v
    (c'.source.object.v.vcomp g) (ofPresheafHom (c'.square.1 ≫ m.1).hom) cellTgt
  have hcellTgt_hom : ∀ (T : Scheme.{u}ᵒᵖ) (x : c'.source.object.V.obj.obj T),
      (cellTgt.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (cell.hom.as.app ⟨T⟩).toNatTrans.app ((c'.source.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫
        (f.app ⟨T⟩).toFunctor.map ((c'.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (m.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) := by
    intro T x
    simp only [cellTgt, cellTgt1, cellTgt1a, cellTgt1b, cellTgt1c, cellTgt2, cellTgt2a, cellTgt2b,
      cellTgt2c, cellTgt2d, cellTgt3, cell', csq2, m2, vcompIso, v', w', u', wM, u,
      ofPresheafHom_vcomp_iso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    change (((𝟙 _ ≫ (cell.hom.as.app ⟨T⟩).toNatTrans.app ((c'.source.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫ 𝟙 _) ≫
        ((((f.app ⟨T⟩).toFunctor.map ((c'.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫ 𝟙 _) ≫
          (m.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x)))) ≫ 𝟙 _)) ≫
        (c.target.object.v.app ⟨T⟩).toFunctor.map (𝟙 _) = _
    erw [CategoryTheory.Functor.map_id]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.comp_id]
  -- Uniqueness of preimage in Ec T
  have hEc_uniq : ∀ (T : Scheme.{u}ᵒᵖ) {y₁ y₂ : c.source.object.V.obj.obj T}
      {P : Limits.CategoricalPullback (i.app ⟨T⟩).toFunctor (c.target.object.v.app ⟨T⟩).toFunctor}
      (e₁ : (Ec T).obj (ULift.up (Discrete.mk y₁)) ≅ P)
      (e₂ : (Ec T).obj (ULift.up (Discrete.mk y₂)) ≅ P),
      y₁ = y₂ ∧ HEq e₁ e₂ := by
    intro T y₁ y₂ P e₁ e₂
    have := hEc T
    let e12 := (Ec T).preimageIso (e₁ ≪≫ e₂.symm)
    have hy : y₁ = y₂ := Discrete.eq_of_hom e12.hom
    subst hy
    refine ⟨rfl, heq_of_eq ?_⟩
    have hid : e12.hom = 𝟙 _ := rfl
    have hmap : e₁.hom ≫ e₂.inv = 𝟙 _ := by
      have h := congrArg (Ec T).map hid
      simp only [e12, Functor.preimageIso_hom, Functor.map_preimage,
        Iso.trans_hom, Iso.symm_hom] at h
      rw [CategoryTheory.Functor.map_id] at h
      exact h
    apply Iso.ext
    calc e₁.hom = (e₁.hom ≫ e₂.inv) ≫ e₂.hom := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = 𝟙 _ ≫ e₂.hom := by rw [hmap]
      _ = e₂.hom := Category.id_comp _
  -- Build an iso (Ec T).obj (q.1 x) ≅ (Mtgt.app ⟨T⟩).obj x from a compatible q
  let hq_to_iso : ∀ (q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object))
      (hq : IsDmChartMorphismCompatible cell c c' m q)
      (T : Scheme.{u}ᵒᵖ) (x : c'.source.object.V.obj.obj T),
      (Ec T).obj (ULift.up (Discrete.mk (q.1.hom.app T x))) ≅
        (Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) :=
    fun q hq T x =>
    let hφ : q.1 ≫ c.square.1 = c'.square.1 ≫ m.1 := hq.1
    let hEqX : c.square.1.hom.app T (q.1.hom.app T x) = (c'.square.1 ≫ m.1).hom.app T x :=
      congrArg (fun k : c'.source.object.V ⟶ c.target.object.V => k.hom.app T x) hφ
    let eFst : (c.source.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (q.1.hom.app T x))) ≅
        (g.app ⟨T⟩).toFunctor.obj ((c'.source.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) :=
      { hom := (q.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
        inv := (q.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
        hom_inv_id := by
          have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
            q.2.hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
            q.2.inv_hom_id
          exact h }
    let eSnd := @eqToIso ((ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨T⟩) _
      (ULift.up (Discrete.mk (c.square.1.hom.app T (q.1.hom.app T x))))
      (ULift.up (Discrete.mk ((c'.square.1 ≫ m.1).hom.app T x)))
      (congrArg (fun z => ULift.up (Discrete.mk z)) hEqX)
    Limits.CategoricalPullback.mkIso eFst eSnd (by
    obtain ⟨_, h2⟩ := hq
    have hw := h2 T x
    have hcsq_inv : (c.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app T x))) ≫
        (c.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app T x))) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (q.1.hom.app T x)))) c.square.2.inv_hom_id
      exact h
    have hc'sq_inv : (c'.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (c'.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        c'.square.2.hom_inv_id
      exact h
    have hm_inv : (m.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) ≫
        (m.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (c'.square.1.hom.app T x)))) m.2.hom_inv_id
      exact h
    change (i.app ⟨T⟩).toFunctor.map ((q.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (cellTgt.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (c.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app T x))) ≫
        (c.target.object.v.app ⟨T⟩).toFunctor.map eSnd.hom
    rw [hcellTgt_hom]
    have hstep := congrArg (fun k =>
      (c.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app T x))) ≫ k ≫
        (f.app ⟨T⟩).toFunctor.map ((c'.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (m.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x)))) hw
    simp only [Category.assoc] at hstep
    rw [reassoc_of% hcsq_inv] at hstep
    rw [← (f.app ⟨T⟩).toFunctor.map_comp_assoc, hc'sq_inv] at hstep
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at hstep
    rw [hm_inv] at hstep
    erw [Category.comp_id] at hstep
    exact hstep)
  -- Construct q via Ec.objPreimage
  let qObj : ∀ (T : Scheme.{u}ᵒᵖ) (x : c'.source.object.V.obj.obj T), c.source.object.V.obj.obj T :=
    fun T x =>
      letI := hEc T
      ((Ec T).objPreimage ((Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))).down.as
  let qIso : ∀ (T : Scheme.{u}ᵒᵖ) (x : c'.source.object.V.obj.obj T),
      (Ec T).obj (ULift.up (Discrete.mk (qObj T x))) ≅
        (Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) :=
    fun T x =>
      letI := hEc T
      (Ec T).mapIso (eqToIso (ulift_discrete_eq_chart
        ((Ec T).objPreimage ((Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))))).symm) ≪≫
        (Ec T).objObjPreimageIso ((Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
  -- Transport qIso along u : T ⟶ T' using Lc.naturality and Mtgt.naturality!
  let qIsoMap : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : c'.source.object.V.obj.obj T),
      (Ec T').obj (ULift.up (Discrete.mk (c.source.object.V.obj.map u (qObj T x)))) ≅
        (Mtgt.app ⟨T'⟩).toFunctor.obj (ULift.up (Discrete.mk (c'.source.object.V.obj.map u x))) :=
    fun {T T'} u x =>
      let eL : (Ec T').obj (ULift.up (Discrete.mk (c.source.object.V.obj.map u (qObj T x)))) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i c.target.object.v u).obj
            ((Ec T).obj (ULift.up (Discrete.mk (qObj T x)))) :=
        { hom := (Lc.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T x)))
          inv := (Lc.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk (qObj T x)))
          hom_inv_id := by
            have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (qObj T x))))
              (Lc.naturality ⟨u⟩).hom_inv_id
            exact h
          inv_hom_id := by
            have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (qObj T x))))
              (Lc.naturality ⟨u⟩).inv_hom_id
            exact h }
      let eM : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i c.target.object.v u).obj
            ((Mtgt.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≅
          (Mtgt.app ⟨T'⟩).toFunctor.obj (ULift.up (Discrete.mk (c'.source.object.V.obj.map u x))) :=
        { hom := (Mtgt.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk x))
          inv := (Mtgt.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk x))
          hom_inv_id := by
            have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk x)))
              (Mtgt.naturality ⟨u⟩).inv_hom_id
            exact h
          inv_hom_id := by
            have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk x)))
              (Mtgt.naturality ⟨u⟩).hom_inv_id
            exact h }
      eL ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i c.target.object.v u).mapIso (qIso T x) ≪≫ eM
  have hqObj_nat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : c'.source.object.V.obj.obj T),
      c.source.object.V.obj.map u (qObj T x) = qObj T' (c'.source.object.V.obj.map u x) :=
    fun u x => (hEc_uniq _ (qIsoMap u x) (qIso _ _)).1
  let q1 : c'.source.object.V ⟶ c.source.object.V :=
    ObjectProperty.homMk
      { app := fun T => TypeCat.ofHom (qObj T)
        naturality := fun {T T'} u => by ext x; exact (hqObj_nat u x).symm }
  let q2 : Cell(ofAlgSpace c'.source.object.V, F;
      (ofPresheafHom q1.hom).vcomp c.source.object.v,
      c'.source.object.v.vcomp g) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => match x with
          | ULift.up (Discrete.mk x) =>
            { hom := (qIso T.as x).hom.fst
              inv := (qIso T.as x).inv.fst
              hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst (qIso T.as x).hom_inv_id
              inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst (qIso T.as x).inv_hom_id })
        (fun {x y} f => by
          cases x with | up x => cases y with | up y =>
          cases x with | mk x => cases y with | mk y =>
          have h : x = y := Discrete.eq_of_hom f; subst h
          have hf : f = 𝟙 _ := rfl; rw [hf]
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])))
      (fun {T T'} u => by
        apply Cat.Hom₂.ext; ext x
        cases x with | up x => cases x with | mk x =>
        have hEq := (hEc_uniq T'.as (qIsoMap u.as x) (qIso T'.as (c'.source.object.V.obj.map u.as x))).2
        have hEq_hom : (qIsoMap u.as x).hom.fst =
            (c.source.object.v.app T').toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (hqObj_nat u.as x))) ≫
            (qIso T'.as (c'.source.object.V.obj.map u.as x)).hom.fst := by
          have hgen : ∀ {y₁ y₂ : c.source.object.V.obj.obj T'.as}
              {P : Limits.CategoricalPullback (i.app T').toFunctor (c.target.object.v.app T').toFunctor}
              (e₁ : (Ec T'.as).obj (ULift.up (Discrete.mk y₁)) ≅ P)
              (e₂ : (Ec T'.as).obj (ULift.up (Discrete.mk y₂)) ≅ P)
              (hy : y₁ = y₂), HEq e₁ e₂ →
              e₁.hom.fst = (c.source.object.v.app T').toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hy)) ≫ e₂.hom.fst := by
            intro y₁ y₂ P e₁ e₂ hy hheq
            subst hy; cases eq_of_heq hheq; simp
          exact hgen (qIsoMap u.as x) (qIso T'.as (c'.source.object.V.obj.map u.as x)) (hqObj_nat u.as x) hEq
        -- Unpack qIsoMap u.as x .hom.fst = Lc.nat.fst ≫ F.map(qIso.fst) ≫ Mtgt.nat.inv.fst
        have hL_fst : ((Lc.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T.as x)))).fst =
            (c.source.object.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T.as x))) := rfl
        have hM_fst : ((Mtgt.naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x))).fst =
            ((c'.source.object.v.vcomp g).naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x)) := rfl
        have hM_inv : ((c'.source.object.v.vcomp g).naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            ((c'.source.object.v.vcomp g).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
          have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk x)))
            ((c'.source.object.v.vcomp g).naturality u).inv_hom_id
          exact h
        have hnat_L : (((ofPresheafHom q1.hom).vcomp c.source.object.v).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk x)) =
            (c.source.object.v.app T').toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (hqObj_nat u.as x).symm)) ≫
            (c.source.object.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T.as x))) := by
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          erw [Category.id_comp, Category.id_comp, Category.comp_id]
          rfl
        change (qIso T'.as (c'.source.object.V.obj.map u.as x)).hom.fst ≫
            ((c'.source.object.v.vcomp g).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
          (((ofPresheafHom q1.hom).vcomp c.source.object.v).naturality u).hom.toNatTrans.app
              (ULift.up (Discrete.mk x)) ≫
            (F.toSchPseudofunctor.map u).toFunctor.map (qIso T.as x).hom.fst
        rw [hnat_L]
        have hcomp : (c.source.object.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T.as x))) ≫
            (F.toSchPseudofunctor.map u).toFunctor.map (qIso T.as x).hom.fst ≫
            ((c'.source.object.v.vcomp g).naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x)) =
            (c.source.object.v.app T').toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (hqObj_nat u.as x))) ≫
            (qIso T'.as (c'.source.object.V.obj.map u.as x)).hom.fst := by
          change (c.source.object.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk (qObj T.as x))) ≫
            (F.toSchPseudofunctor.map u).toFunctor.map (qIso T.as x).hom.fst ≫
            ((c'.source.object.v.vcomp g).naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x)) = _ at hEq_hom
          exact hEq_hom
        have hstep := congrArg (fun k =>
          (c.source.object.v.app T').toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) (hqObj_nat u.as x).symm)) ≫
          k ≫ ((c'.source.object.v.vcomp g).naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x))) hcomp
        simp only [Category.assoc] at hstep
        rw [hM_inv] at hstep
        erw [Category.comp_id] at hstep
        rw [← (c.source.object.v.app T').toFunctor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
          (c.source.object.v.app T').toFunctor.map_id, Category.id_comp] at hstep
        simpa only [Category.assoc] using hstep.symm)
  let q₀ : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object) :=
    ⟨q1, q2⟩
  have hq₀_φ : q₀.1 ≫ c.square.1 = c'.square.1 ≫ m.1 := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext T; ext x
    exact Discrete.eq_of_hom (qIso T x).hom.snd
  have hq₀_compat : IsDmChartMorphismCompatible cell c c' m q₀ := by
    refine ⟨hq₀_φ, fun T x => ?_⟩
    have hw := (qIso T x).hom.w
    change (i.app ⟨T⟩).toFunctor.map (qIso T x).hom.fst ≫
        (cellTgt.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (c.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (qObj T x))) ≫
        (c.target.object.v.app ⟨T⟩).toFunctor.map (qIso T x).hom.snd at hw
    rw [hcellTgt_hom] at hw
    have hcsq_hom : (c.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (qObj T x))) ≫
        (c.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (qObj T x))) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (qObj T x))))
        c.square.2.hom_inv_id
      exact h
    have hc'sq_inv : (c'.square.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (c'.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        c'.square.2.inv_hom_id
      exact h
    have hm_inv : (m.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) ≫
        (m.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) = 𝟙 _ := by
      have h := congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (c'.square.1.hom.app T x)))) m.2.inv_hom_id
      exact h
    have hsnd : (qIso T x).hom.snd =
        @eqToHom ((ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨T⟩) _ _ _
          (congrArg (fun k : c'.source.object.V ⟶ c.target.object.V =>
            (ULift.up (Discrete.mk (k.hom.app T x)) :
              (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨T⟩)) hq₀_φ) :=
      Subsingleton.elim _ _
    have hstep := congrArg (fun k =>
      (c.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (qObj T x))) ≫ k ≫
        (m.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app T x))) ≫
        (f.app ⟨T⟩).toFunctor.map ((c'.square.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) hw
    simp only [Category.assoc] at hstep
    rw [reassoc_of% hm_inv, ← (f.app ⟨T⟩).toFunctor.map_comp, hc'sq_inv] at hstep
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hstep
    rw [reassoc_of% hcsq_hom, hsnd] at hstep
    exact hstep
  -- Part 1: uniqueness of q
  have huniq : ∀ q : ((sectionPairFunctor g hF hF').obj c.source.object).obj.obj (op c'.source.object),
      IsDmChartMorphismCompatible cell c c' m q → q = q₀ := by
    intro q hq
    have h1 : q.1 = q₀.1 := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext; funext T; ext x
      exact (hEc_uniq T (hq_to_iso q hq T x) (qIso T x)).1
    refine Sigma.ext h1 ?_
    rcases q with ⟨q1', q2'⟩
    dsimp only at h1
    subst h1
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext; ext x
    cases x with | up x => cases x with | mk x =>
    have h2 := eq_of_heq (hEc_uniq T.as (hq_to_iso ⟨q₀.1, q2'⟩ hq T.as x) (qIso T.as x)).2
    exact congrArg (fun e => e.hom.fst) h2
  refine ⟨⟨q₀, hq₀_compat, huniq⟩, ?_⟩
  -- Part 2: IsPullback of the scheme square for any compatible q
  intro q hq
  rcases hq with ⟨hφ, h2⟩
  have hsq_comm : c'.schemeMap ≫ relativeChartMap f hX' hX c'.target c.target m =
      relativeChartMap g hF' hF c'.source c.source q ≫ c.schemeMap := by
    apply yoneda.map_injective
    simp only [Functor.map_comp, RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap]
    simp only [Category.assoc]
    have h1 : (c'.target.chart.hom.hom : c'.target.object.V.obj ⟶ yoneda.obj c'.target.U) ≫
        c'.target.chart.inv.hom = 𝟙 _ := congrArg (fun f => f.hom) c'.target.chart.hom_inv_id
    have h2' : (c.source.chart.hom.hom : c.source.object.V.obj ⟶ yoneda.obj c.source.U) ≫
        c.source.chart.inv.hom = 𝟙 _ := congrArg (fun f => f.hom) c.source.chart.hom_inv_id
    rw [reassoc_of% h1, reassoc_of% h2']
    have hφ' : q.1.hom ≫ c.square.1.hom = c'.square.1.hom ≫ m.1.hom :=
      congrArg (fun f => f.hom) hφ
    rw [← Category.assoc c'.square.1.hom, ← hφ', Category.assoc]
  refine dmChartSquare_isPullback_of_bijective hsq_comm (fun T b' d' hbd => ?_)
  -- Transport b' : T ⟶ c'.target.U and d' : T ⟶ c.source.U via chart isos to V'_{X'}(T) and V_F(T)
  let z' : c'.target.object.V.obj.obj (op T) := c'.target.chart.inv.hom.app (op T) b'
  let y : c.source.object.V.obj.obj (op T) := c.source.chart.inv.hom.app (op T) d'
  have hyz : c.square.1.hom.app (op T) y = m.1.hom.app (op T) z' := by
    have hbd' := congrArg (fun k : T ⟶ c.target.U =>
      c.target.chart.inv.hom.app (op T) k) hbd
    have hL : c.target.chart.inv.hom.app (op T) (b' ≫ relativeChartMap f hX' hX c'.target c.target m) =
        m.1.hom.app (op T) z' := by
      have := ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap f hX' hX c'.target c.target m)) b'
      change c.target.chart.inv.hom.app (op T)
        ((yoneda.map (relativeChartMap f hX' hX c'.target c.target m)).app (op T) b') = _
      rw [this]
      exact ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.hom.app (op T)) c.target.chart.hom_inv_id) _
    have hR : c.target.chart.inv.hom.app (op T) (d' ≫ c.schemeMap) =
        c.square.1.hom.app (op T) y := by
      have := ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap i hF hX c.source c.target c.square)) d'
      change c.target.chart.inv.hom.app (op T) ((yoneda.map c.schemeMap).app (op T) d') = _
      rw [this]
      exact ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.hom.app (op T)) c.target.chart.hom_inv_id) _
    exact hR.symm.trans (hbd'.symm.trans hL)
  -- Build an object in CategoricalPullback (i T) (f T) from y and z'
  haveI := hEcell (op T)
  haveI := hEc' (op T)
  haveI := hEc (op T)
  let iso_if : (i.app ⟨op T⟩).toFunctor.obj
        ((c.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ≅
      (f.app ⟨op T⟩).toFunctor.obj
        ((c'.target.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk z'))) :=
    { hom := (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
        (c.target.object.v.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hyz)) ≫
        (m.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z'))
      inv := (m.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) ≫
        (c.target.object.v.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hyz.symm)) ≫
        (c.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y))
      hom_inv_id := by
        simp only [Category.assoc]
        have hm1 : (m.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) ≫
            (m.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) = 𝟙 _ := by
          have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')))
            m.2.hom_inv_id
          exact h
        rw [reassoc_of% hm1, ← (c.target.object.v.app ⟨op T⟩).toFunctor.map_comp_assoc,
          eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)))
          c.square.2.inv_hom_id
        exact h
      inv_hom_id := by
        simp only [Category.assoc]
        have hc1 : (c.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
            (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) = 𝟙 _ := by
          have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)))
            c.square.2.hom_inv_id
          exact h
        rw [reassoc_of% hc1, ← (c.target.object.v.app ⟨op T⟩).toFunctor.map_comp_assoc,
          eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')))
          m.2.inv_hom_id
        exact h }
  let P_if : Limits.CategoricalPullback (i.app ⟨op T⟩).toFunctor (f.app ⟨op T⟩).toFunctor :=
    ⟨(c.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk y)),
     (c'.target.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk z')),
     iso_if⟩
  let wF' := (Ecell (op T)).objPreimage P_if
  let ewF' := (Ecell (op T)).objObjPreimageIso P_if
  let P_c' : Limits.CategoricalPullback (i'.app ⟨op T⟩).toFunctor (c'.target.object.v.app ⟨op T⟩).toFunctor :=
    ⟨wF', ULift.up (Discrete.mk z'),
      { hom := ewF'.hom.snd
        inv := ewF'.inv.snd
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.snd ewF'.hom_inv_id
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.snd ewF'.inv_hom_id }⟩
  let x₀ : c'.source.object.V.obj.obj (op T) := ((Ec' (op T)).objPreimage P_c').down.as
  let ex₀ : (Ec' (op T)).obj (ULift.up (Discrete.mk x₀)) ≅ P_c' :=
    (Ec' (op T)).mapIso (eqToIso (ulift_discrete_eq_chart ((Ec' (op T)).objPreimage P_c')).symm) ≪≫
      (Ec' (op T)).objObjPreimageIso P_c'
  have hx₀_z' : c'.square.1.hom.app (op T) x₀ = z' := Discrete.eq_of_hom ex₀.hom.snd
  -- Show q.1 x₀ = y by exhibiting an iso (Ec (op T)).obj (q.1 x₀) ≅ (Ec (op T)).obj y!
  have hx₀_y : q.1.hom.app (op T) x₀ = y := by
    let e_to_target : (Ec (op T)).obj (ULift.up (Discrete.mk y)) ≅
        (Mtgt.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₀)) := by
      let eFst : (c.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk y)) ≅
          (g.app ⟨op T⟩).toFunctor.obj ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₀))) :=
        { hom := ewF'.inv.fst ≫ (g.app ⟨op T⟩).toFunctor.map ex₀.inv.fst
          inv := (g.app ⟨op T⟩).toFunctor.map ex₀.hom.fst ≫ ewF'.hom.fst
          hom_inv_id := by
            rw [Category.assoc, ← Category.assoc ((g.app ⟨op T⟩).toFunctor.map ex₀.inv.fst)]
            have h1 : ex₀.inv.fst ≫ ex₀.hom.fst = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.fst ex₀.inv_hom_id
            rw [← (g.app ⟨op T⟩).toFunctor.map_comp, h1, (g.app ⟨op T⟩).toFunctor.map_id, Category.id_comp]
            exact congrArg Limits.CategoricalPullback.Hom.fst ewF'.inv_hom_id
          inv_hom_id := by
            rw [Category.assoc]
            have h1 : ewF'.hom.fst ≫ ewF'.inv.fst = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.fst ewF'.hom_inv_id
            rw [reassoc_of% h1, ← (g.app ⟨op T⟩).toFunctor.map_comp]
            have h2 : ex₀.hom.fst ≫ ex₀.inv.fst = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.fst ex₀.hom_inv_id
            rw [h2]; exact CategoryTheory.Functor.map_id _ _ }
      let eSnd := @eqToIso ((ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩) _
        (ULift.up (Discrete.mk (c.square.1.hom.app (op T) y)))
        (ULift.up (Discrete.mk ((c'.square.1 ≫ m.1).hom.app (op T) x₀)))
        (congrArg (fun z => ULift.up (Discrete.mk z)) (hyz.trans (congrArg (m.1.hom.app (op T)) hx₀_z'.symm)))
      refine Limits.CategoricalPullback.mkIso eFst eSnd ?_
      change (i.app ⟨op T⟩).toFunctor.map (ewF'.inv.fst ≫ (g.app ⟨op T⟩).toFunctor.map ex₀.inv.fst) ≫
          (cellTgt.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x₀)) =
        (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) ≫
          (c.target.object.v.app ⟨op T⟩).toFunctor.map eSnd.hom
      rw [hcellTgt_hom, (i.app ⟨op T⟩).toFunctor.map_comp, Category.assoc]
      have hcell_nat : (i.app ⟨op T⟩).toFunctor.map ((g.app ⟨op T⟩).toFunctor.map ex₀.inv.fst) ≫
          (cell.hom.as.app ⟨op T⟩).toNatTrans.app
            ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₀))) =
          (cell.hom.as.app ⟨op T⟩).toNatTrans.app wF' ≫
            (f.app ⟨op T⟩).toFunctor.map ((i'.app ⟨op T⟩).toFunctor.map ex₀.inv.fst) :=
        (cell.hom.as.app ⟨op T⟩).toNatTrans.naturality ex₀.inv.fst
      rw [reassoc_of% hcell_nat]
      have hex₀_w : (i'.app ⟨op T⟩).toFunctor.map ex₀.inv.fst ≫
          (c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x₀)) =
          ewF'.hom.snd ≫ (c'.target.object.v.app ⟨op T⟩).toFunctor.map ex₀.inv.snd := ex₀.inv.w
      rw [← (f.app ⟨op T⟩).toFunctor.map_comp_assoc, hex₀_w, (f.app ⟨op T⟩).toFunctor.map_comp, Category.assoc]
      have hew_w : (i.app ⟨op T⟩).toFunctor.map ewF'.inv.fst ≫
          (cell.hom.as.app ⟨op T⟩).toNatTrans.app wF' ≫ (f.app ⟨op T⟩).toFunctor.map ewF'.hom.snd =
          iso_if.hom := by
        have hw1 := ewF'.inv.w
        change (i.app ⟨op T⟩).toFunctor.map ewF'.inv.fst ≫ (cell.hom.as.app ⟨op T⟩).toNatTrans.app wF' =
          iso_if.hom ≫ (f.app ⟨op T⟩).toFunctor.map ewF'.inv.snd at hw1
        rw [reassoc_of% hw1, ← (f.app ⟨op T⟩).toFunctor.map_comp]
        have hsnd1 : ewF'.inv.snd ≫ ewF'.hom.snd = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.snd ewF'.inv_hom_id
        rw [hsnd1, (f.app ⟨op T⟩).toFunctor.map_id, Category.comp_id]
      rw [reassoc_of% hew_w]
      have hm_nat : (f.app ⟨op T⟩).toFunctor.map ((c'.target.object.v.app ⟨op T⟩).toFunctor.map ex₀.inv.snd) ≫
          (m.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app (op T) x₀))) =
          (m.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) ≫
            (c.target.object.v.app ⟨op T⟩).toFunctor.map ((ofPresheafHom m.1.hom).app ⟨op T⟩ |>.toFunctor.map ex₀.inv.snd) :=
        (m.2.inv.as.app ⟨op T⟩).toNatTrans.naturality ex₀.inv.snd
      rw [Category.assoc, Category.assoc, hm_nat]
      dsimp only [iso_if]
      have hm2 : (m.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) ≫
          (m.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) = 𝟙 _ := by
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')))
          m.2.hom_inv_id
        exact h
      rw [reassoc_of% hm2, ← (c.target.object.v.app ⟨op T⟩).toFunctor.map_comp]
      congr 2
      exact Subsingleton.elim _ _
    exact (hEc_uniq (op T) (hq_to_iso q ⟨hφ, h2⟩ (op T) x₀) e_to_target).1
  let a₀ : T ⟶ c'.source.U := c'.source.chart.hom.hom.app (op T) x₀
  have ha₀_1 : a₀ ≫ c'.schemeMap = b' := by
    have := ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap i' hF' hX' c'.source c'.target c'.square)) a₀
    change (yoneda.map c'.schemeMap).app (op T) a₀ = b'
    rw [this]
    have hinv : c'.source.chart.inv.hom.app (op T) a₀ = x₀ :=
      ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.hom.app (op T)) c'.source.chart.hom_inv_id) x₀
    change c'.target.chart.hom.hom.app (op T) (c'.square.1.hom.app (op T) (c'.source.chart.inv.hom.app (op T) a₀)) = b'
    rw [hinv, hx₀_z']
    exact ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.hom.app (op T)) c'.target.chart.inv_hom_id) b'
  have ha₀_2 : a₀ ≫ relativeChartMap g hF' hF c'.source c.source q = d' := by
    have := ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap g hF' hF c'.source c.source q)) a₀
    change (yoneda.map (relativeChartMap g hF' hF c'.source c.source q)).app (op T) a₀ = d'
    rw [this]
    have hinv : c'.source.chart.inv.hom.app (op T) a₀ = x₀ :=
      ConcreteCategory.congr_hom (CC := fun Z => Z)
        (congrArg (fun η => η.hom.app (op T)) c'.source.chart.hom_inv_id) x₀
    change c.source.chart.hom.hom.app (op T) (q.1.hom.app (op T) (c'.source.chart.inv.hom.app (op T) a₀)) = d'
    rw [hinv, hx₀_y]
    exact ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.hom.app (op T)) c.source.chart.inv_hom_id) d'
  refine ⟨a₀, ⟨ha₀_1, ha₀_2⟩, ?_⟩
  -- Uniqueness of a : T ⟶ c'.source.U
  intro a ⟨ha1, ha2⟩
  let x : c'.source.object.V.obj.obj (op T) := c'.source.chart.inv.hom.app (op T) a
  have hx_z' : c'.square.1.hom.app (op T) x = z' := by
    have := ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap i' hF' hX' c'.source c'.target c'.square)) a
    have h1 := congrArg (c'.target.chart.inv.hom.app (op T)) ha1
    change c'.target.chart.inv.hom.app (op T) ((yoneda.map c'.schemeMap).app (op T) a) = z' at h1
    rw [this] at h1
    exact (ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.hom.app (op T)) c'.target.chart.hom_inv_id) _).symm.trans h1
  have hx_y : q.1.hom.app (op T) x = y := by
    have := ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.app (op T)) (relativeChartMap_yonedaMap g hF' hF c'.source c.source q)) a
    have h1 := congrArg (c.source.chart.inv.hom.app (op T)) ha2
    change c.source.chart.inv.hom.app (op T) ((yoneda.map (relativeChartMap g hF' hF c'.source c.source q)).app (op T) a) = y at h1
    rw [this] at h1
    exact (ConcreteCategory.congr_hom (CC := fun Z => Z)
      (congrArg (fun η => η.hom.app (op T)) c.source.chart.hom_inv_id) _).symm.trans h1
  -- Show x = x₀ via Ecell and Ec'
  have hx_eq : x = x₀ := by
    let e_if : (Ecell (op T)).obj ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≅ P_if :=
      let eFst : (g.app ⟨op T⟩).toFunctor.obj ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≅
          (c.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk y)) :=
        { hom := (q.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (c.source.object.v.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_y))
          inv := (c.source.object.v.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_y.symm)) ≫
            (q.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          hom_inv_id := by
            rw [Category.assoc, ← (c.source.object.v.app ⟨op T⟩).toFunctor.map_comp_assoc,
              eqToHom_trans, eqToHom_refl, (c.source.object.v.app ⟨op T⟩).toFunctor.map_id,
              Category.id_comp]
            have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
              q.2.inv_hom_id
            exact h
          inv_hom_id := by
            rw [Category.assoc]
            have hq1 : (q.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                (q.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
              have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
                q.2.hom_inv_id
              exact h
            rw [reassoc_of% hq1, ← (c.source.object.v.app ⟨op T⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
              (c.source.object.v.app ⟨op T⟩).toFunctor.map_id] }
      let eSnd : (i'.app ⟨op T⟩).toFunctor.obj ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≅
          (c'.target.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk z')) :=
        { hom := (c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (c'.target.object.v.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_z'))
          inv := (c'.target.object.v.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_z'.symm)) ≫
            (c'.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          hom_inv_id := by
            rw [Category.assoc, ← (c'.target.object.v.app ⟨op T⟩).toFunctor.map_comp_assoc,
              eqToHom_trans, eqToHom_refl, (c'.target.object.v.app ⟨op T⟩).toFunctor.map_id,
              Category.id_comp]
            have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
              c'.square.2.inv_hom_id
            exact h
          inv_hom_id := by
            rw [Category.assoc]
            have hc'1 : (c'.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                (c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
              have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
                c'.square.2.hom_inv_id
              exact h
            rw [reassoc_of% hc'1, ← (c'.target.object.v.app ⟨op T⟩).toFunctor.map_comp, eqToHom_trans, eqToHom_refl,
              (c'.target.object.v.app ⟨op T⟩).toFunctor.map_id] }
      Limits.CategoricalPullback.mkIso eFst eSnd (by
      change (i.app ⟨op T⟩).toFunctor.map eFst.hom ≫ iso_if.hom =
        (cell.hom.as.app ⟨op T⟩).toNatTrans.app ((c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫
          (f.app ⟨op T⟩).toFunctor.map eSnd.hom
      dsimp only [eFst, eSnd, iso_if]
      rw [Functor.map_comp, Functor.map_comp, Category.assoc]
      have hc_nat : (i.app ⟨op T⟩).toFunctor.map ((c.source.object.v.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_y))) ≫
          (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk y)) =
          (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app (op T) x))) ≫
            (c.target.object.v.app ⟨op T⟩).toFunctor.map
              ((ofPresheafHom c.square.1.hom).app ⟨op T⟩ |>.toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_y))) :=
        (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.naturality _
      rw [reassoc_of% hc_nat]
      have hw := h2 (op T) x
      have hq_inv : (q.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (q.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
          q.2.inv_hom_id
        exact h
      have hcsq_inv : (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app (op T) x))) ≫
          (c.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app (op T) x))) = 𝟙 _ := by
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app
          (ULift.up (Discrete.mk (q.1.hom.app (op T) x)))) c.square.2.inv_hom_id
        exact h
      have hc'sq_inv : (c'.square.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
        have h := congrArg (fun η => (η.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
          c'.square.2.hom_inv_id
        exact h
      have hm_nat : (c.target.object.v.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => (ULift.up (Discrete.mk z) :
              (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩))
              (congrArg (m.1.hom.app (op T)) hx_z'))) ≫
          (m.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z')) =
          (m.2.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (c'.square.1.hom.app (op T) x))) ≫
            (f.app ⟨op T⟩).toFunctor.map ((c'.target.object.v.app ⟨op T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => (ULift.up (Discrete.mk z) :
                (ofAlgSpace c'.target.object.V).toSchPseudofunctor.obj ⟨op T⟩)) hx_z'))) := by
        have hnat := ((m.2.hom.as.app ⟨op T⟩).toNatTrans.naturality
          (eqToHom (congrArg (fun z => (ULift.up (Discrete.mk z) :
            (ofAlgSpace c'.target.object.V).toSchPseudofunctor.obj ⟨op T⟩)) hx_z')))
        have hmap_eq : ((ofPresheafHom m.1.hom).app ⟨op T⟩).toFunctor.map
            (@eqToHom ((ofAlgSpace c'.target.object.V).toSchPseudofunctor.obj ⟨op T⟩) _ _ _
              (congrArg (fun z => (ULift.up (Discrete.mk z) :
                (ofAlgSpace c'.target.object.V).toSchPseudofunctor.obj ⟨op T⟩)) hx_z')) =
            @eqToHom ((ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩) _ _ _
              (congrArg (fun z => (ULift.up (Discrete.mk z) :
                (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩))
                (congrArg (m.1.hom.app (op T)) hx_z')) := Subsingleton.elim _ _
        change (c.target.object.v.app ⟨op T⟩).toFunctor.map _ ≫ _ = _ at hnat
        erw [hmap_eq] at hnat
        exact hnat
      have hmid : ((c.target.object.v.app ⟨op T⟩).toFunctor.map
            ((ofPresheafHom c.square.1.hom).app ⟨op T⟩ |>.toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_y))) ≫
          (c.target.object.v.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hyz))) =
          (c.target.object.v.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun k : c'.source.object.V ⟶ c.target.object.V =>
              (ULift.up (Discrete.mk (k.hom.app (op T) x)) :
                (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩)) hφ)) ≫
          (c.target.object.v.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => (ULift.up (Discrete.mk z) :
              (ofAlgSpace c.target.object.V).toSchPseudofunctor.obj ⟨op T⟩))
              (congrArg (m.1.hom.app (op T)) hx_z'))) := by
        rw [← (c.target.object.v.app ⟨op T⟩).toFunctor.map_comp,
          ← (c.target.object.v.app ⟨op T⟩).toFunctor.map_comp]
        congr 1; exact Subsingleton.elim _ _
      rw [reassoc_of% hmid, hm_nat]
      have hstep := congrArg (fun k =>
        (i.app ⟨op T⟩).toFunctor.map ((q.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (c.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (q.1.hom.app (op T) x))) ≫
        k ≫ (f.app ⟨op T⟩).toFunctor.map ((c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫
        (f.app ⟨op T⟩).toFunctor.map ((c'.target.object.v.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_z')))) hw
      simp only [Category.assoc] at hstep
      rw [reassoc_of% hcsq_inv, ← (i.app ⟨op T⟩).toFunctor.map_comp_assoc, hq_inv,
        (i.app ⟨op T⟩).toFunctor.map_id, Category.id_comp] at hstep
      rw [← (f.app ⟨op T⟩).toFunctor.map_comp_assoc, hc'sq_inv] at hstep
      erw [CategoryTheory.Functor.map_id, Category.id_comp] at hstep
      exact hstep.symm)
    let ew : (c'.source.object.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅ wF' :=
      (Ecell (op T)).preimageIso (e_if ≪≫ ewF'.symm)
    let e_c' : (Ec' (op T)).obj (ULift.up (Discrete.mk x)) ≅ P_c' := by
      refine Limits.CategoricalPullback.mkIso ew
        (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z)) hx_z')) ?_
      change (i'.app ⟨op T⟩).toFunctor.map ew.hom ≫ ewF'.hom.snd =
        (c'.square.2.inv.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (c'.target.object.v.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hx_z'))
      have hew_map : (Ecell (op T)).map ew.hom = e_if.hom ≫ ewF'.inv := by
        simp [ew, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
      have hsnd := congrArg Limits.CategoricalPullback.Hom.snd hew_map
      change (i'.app ⟨op T⟩).toFunctor.map ew.hom = e_if.hom.snd ≫ ewF'.inv.snd at hsnd
      rw [hsnd, Category.assoc]
      have h1 : ewF'.inv.snd ≫ ewF'.hom.snd = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.snd ewF'.inv_hom_id
      rw [h1, Category.comp_id]
      rfl
    let ex := (Ec' (op T)).preimageIso (e_c' ≪≫ ex₀.symm)
    exact Discrete.eq_of_hom ex.hom
  have h1 := congrArg (c'.source.chart.hom.hom.app (op T)) hx_eq
  exact (ConcreteCategory.congr_hom (CC := fun Z => Z)
    (congrArg (fun η => η.hom.app (op T)) c'.source.chart.inv_hom_id) a).symm.trans h1

end HodgeAtoms
