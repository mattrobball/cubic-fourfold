module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

/-- An isomorphism of lifts induces an isomorphism of the corresponding
base-changed lift points. Its first projection is the first projection of
the given isomorphism of lifts, and its second projection is the identity. -/
theorem squareZeroBaseChangedLiftPoint_mapIso
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : StackInGroupoids.Hom X S)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    {x x' : LiftOf i p g h' γ T T'} (e : x ≅ x') :
    ∃ a : squareZeroBaseChangedLiftPoint i p g h' γ x ≅
        squareZeroBaseChangedLiftPoint i p g h' γ x',
      (CategoricalPullback.π₁ (component p T') (component h' T')).map a.hom =
        e.hom.fst ∧
      (CategoricalPullback.π₂ (component p T') (component h' T')).map a.hom = 𝟙 _ := by
  let xv : CategoricalPullback
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare i p))
      ((Functor.const (Discrete PUnit.{1})).obj
        ⟨TestPoint g T, TestPoint h' T', squareZeroFibreComparison i p g h' γ⟩) := x
  let xv' : CategoricalPullback
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare i p))
      ((Functor.const (Discrete PUnit.{1})).obj
        ⟨TestPoint g T, TestPoint h' T', squareZeroFibreComparison i p g h' γ⟩) := x'
  refine ⟨CategoricalPullback.mkIso
    ⟨e.hom.fst, e.inv.fst, ?_, ?_⟩ (Iso.refl _) ?_, rfl, rfl⟩
  · have h := congrArg CategoricalPullback.Hom.fst e.hom_inv_id
    exact h
  · have h := congrArg CategoricalPullback.Hom.fst e.inv_hom_id
    exact h
  · show (component p T').map e.hom.fst ≫
        ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso xv'.iso).hom =
      ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso xv.iso).hom ≫
        (component h' T').map (𝟙 _)
    have h := congrArg
      (CategoricalPullback.π₂ (component p T) (restrict S i)).map e.hom.w
    rw [Functor.map_comp, Functor.map_comp] at h
    change (component p T').map e.hom.fst ≫
        (CategoricalPullback.π₂ (component p T) (restrict S i)).map xv'.iso.hom =
      (CategoricalPullback.π₂ (component p T) (restrict S i)).map xv.iso.hom ≫
        𝟙 (TestPoint h' T') at h
    simp only [Functor.mapIso_hom]
    rw [← CategoryTheory.Functor.map_id (component h' T')
      (ULift.up (Discrete.mk (𝟙 T')))] at h
    exact h

/-- Naturality of the unique reduction: transporting the reduction of `x'`
back along the base-changed lift isomorphism gives the reduction of `x`. -/
theorem squareZeroBaseChangedLiftReduction_mapIso
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : StackInGroupoids.Hom X S)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    {x x' : LiftOf i p g h' γ T T'} (e : x ≅ x')
    (a : squareZeroBaseChangedLiftPoint i p g h' γ x ≅
        squareZeroBaseChangedLiftPoint i p g h' γ x')
    (ha₁ : (CategoricalPullback.π₁ (component p T') (component h' T')).map a.hom =
      e.hom.fst)
    (_ha₂ : (CategoricalPullback.π₂ (component p T') (component h' T')).map a.hom =
      𝟙 _) :
    let Y := BaseChanged p h'
    let t := squareZeroBaseChangedPoint i p g h' γ
    let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
    let pr := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
    let α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.1 ⟨op T⟩)).app idT
    let C := CategoricalPullback (component p T) (restrict S i)
    let d : C := ⟨TestPoint g T, TestPoint h' T', squareZeroFibreComparison i p g h' γ⟩
    let z : CategoricalPullback
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i p))
        ((Functor.const (Discrete PUnit.{1})).obj d) := x
    let z' : CategoricalPullback
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i p))
        ((Functor.const (Discrete PUnit.{1})).obj d) := x'
    let π₁ := CategoricalPullback.π₁ (component p T) (restrict S i)
    ∀ (r : (restrict Y i).obj (squareZeroBaseChangedLiftPoint i p g h' γ x) ≅
        TestPoint t.1 T)
      (r' : (restrict Y i).obj (squareZeroBaseChangedLiftPoint i p g h' γ x') ≅
        TestPoint t.1 T),
      (component pr T).map r.hom ≫ α.hom = (π₁.mapIso z.iso).hom →
      (component pr T).map r'.hom ≫ α.hom = (π₁.mapIso z'.iso).hom →
      (restrict Y i).mapIso a ≪≫ r' = r := by
  intro Y t idT pr α C d z z' π₁ r r' hr hr'
  have ha₁' : a.hom.fst = e.hom.fst := ha₁
  have hpr : (component pr T).map ((restrict Y i).map a.hom) =
      (restrict X i).map e.hom.fst := by
    have h1 : (component pr T).map ((restrict Y i).map a.hom) =
        ((restrict Y i).map a.hom).fst := rfl
    have h2 : ((restrict Y i).map a.hom).fst = (restrict X i).map a.hom.fst := rfl
    exact h1.trans (h2.trans (congrArg (restrict X i).map ha₁'))
  have hπ : (restrict X i).map e.hom.fst ≫ (π₁.mapIso z'.iso).hom =
      (π₁.mapIso z.iso).hom := by
    have hw := congrArg π₁.map e.hom.w
    rw [Functor.map_comp, Functor.map_comp] at hw
    have hfst : π₁.map
        (((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i p)).map e.hom.fst) =
        (restrict X i).map e.hom.fst := rfl
    rw [hfst] at hw
    simp only [Functor.const_obj_map] at hw
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hw
    rw [← Functor.mapIso_hom, ← Functor.mapIso_hom] at hw
    exact hw
  have step0 : ((restrict Y i).mapIso a ≪≫ r').hom =
      (restrict Y i).map a.hom ≫ r'.hom := by
    rw [Iso.trans_hom, Functor.mapIso_hom]
  have step1 : (component pr T).map (((restrict Y i).mapIso a ≪≫ r').hom) =
      (component pr T).map ((restrict Y i).map a.hom) ≫
        (component pr T).map r'.hom :=
    (congrArg (component pr T).map step0).trans (Functor.map_comp _ _ _)
  have hs : (component pr T).map (((restrict Y i).mapIso a ≪≫ r').hom) ≫ α.hom =
      (π₁.mapIso z.iso).hom :=
    ((congrArg (· ≫ α.hom) step1).trans (Category.assoc _ _ _)).trans
      ((congrArg₂ (· ≫ ·) hpr hr').trans hπ)
  exact (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).unique hs hr

/-- Converse of `squareZeroBaseChangedLiftPoint_mapIso`. -/
theorem lift_isIsomorphic_of_liftPoint_iso
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : StackInGroupoids.Hom X S)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (x x' : LiftOf i p g h' γ T T')
    (ψ : squareZeroBaseChangedLiftPoint i p g h' γ x ≅
        squareZeroBaseChangedLiftPoint i p g h' γ x')
    (hψ : (restrict (BaseChanged p h') i).map ψ.hom ≫
        (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x').exists.choose.hom =
      (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom) :
    IsIsomorphic x x' := by
  have hr := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose_spec
  have hr' := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x').exists.choose_spec
  revert hψ hr hr'
  generalize (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose = r
  generalize (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x').exists.choose = r'
  intro hψ hr hr'
  let t := squareZeroBaseChangedPoint i p g h' γ
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let pr := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
  let α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.1 ⟨op T⟩)).app idT
  let d : CategoricalPullback (component p T) (restrict S i) :=
    ⟨TestPoint g T, TestPoint h' T', squareZeroFibreComparison i p g h' γ⟩
  let z : CategoricalPullback
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare i p))
      ((Functor.const (Discrete PUnit.{1})).obj d) := x
  let z' : CategoricalPullback
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare i p))
      ((Functor.const (Discrete PUnit.{1})).obj d) := x'
  let π₁ := CategoricalPullback.π₁ (component p T) (restrict S i)
  let π₂ := CategoricalPullback.π₂ (component p T) (restrict S i)
  have hr1 : (component pr T).map r.hom ≫ α.hom = (π₁.mapIso z.iso).hom := hr
  have hr1' : (component pr T).map r'.hom ≫ α.hom = (π₁.mapIso z'.iso).hom := hr'
  let φ : z.fst ≅ z'.fst :=
    ⟨ψ.hom.fst, ψ.inv.fst, congrArg CategoricalPullback.Hom.fst ψ.hom_inv_id,
      congrArg CategoricalPullback.Hom.fst ψ.inv_hom_id⟩
  have h1 : (restrict X i).map φ.hom ≫ (π₁.mapIso z'.iso).hom = (π₁.mapIso z.iso).hom := by
    have hcomp : (component pr T).map ((restrict (BaseChanged p h') i).map ψ.hom ≫ r'.hom) =
        (component pr T).map ((restrict (BaseChanged p h') i).map ψ.hom) ≫
          (component pr T).map r'.hom := Functor.map_comp _ _ _
    have e1 : (component pr T).map ((restrict (BaseChanged p h') i).map ψ.hom) ≫
        (component pr T).map r'.hom ≫ α.hom = (component pr T).map r.hom ≫ α.hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ α.hom) (hcomp.symm.trans (congrArg (component pr T).map hψ)))
    exact (congrArg ((restrict X i).map φ.hom ≫ ·) hr1'.symm).trans (e1.trans hr1)
  have h2 : (component p T').map φ.hom ≫ (π₂.mapIso z'.iso).hom = (π₂.mapIso z.iso).hom := by
    have hw := ψ.hom.w
    let pt : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
    let σ : pt ⟶ pt := ψ.hom.snd
    have hσ : σ = 𝟙 pt := Discrete.hom_eq
    have hs : (component h' T').map σ = 𝟙 (TestPoint h' T') :=
      (congrArg (component h' T').map hσ).trans (CategoryTheory.Functor.map_id _ _)
    exact hw.trans ((congrArg ((π₂.mapIso z.iso).hom ≫ ·) hs).trans (Category.comp_id _))
  have key : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare i p)).map φ.hom ≫ z'.iso.hom = z.iso.hom := by
    apply CategoricalPullback.hom_ext
    · exact h1
    · exact h2
  have hiso : z ≅ z' := CategoricalPullback.mkIso φ (eqToIso (Subsingleton.elim _ _))
    (key.trans (Category.comp_id _).symm)
  exact ⟨hiso⟩

end HodgeAtoms.Stack
