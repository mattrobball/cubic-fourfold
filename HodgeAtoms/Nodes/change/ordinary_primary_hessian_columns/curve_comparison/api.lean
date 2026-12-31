module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_families_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.naturality_app.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.pullback_equivalence

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


/-- The reindexing base change cell forgets to an identity on the total space. -/
theorem reindex_forgetful_map
    {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (τ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex τ.toEmbedding, η.of.property⟩⟩)
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    let q := forgetfulMorphismOn P
    let r := markedMapReindexSlice sY n P τ hP
    ∀ ξ : (P.fullsubcategory.comp catULift.{1}).obj a,
      HEq (((q.app b).toFunctor.map
        (ULift.up ((r.naturality f).hom.toNatTrans.app ξ))).hom.iso.hom.1.left.hom)
        (𝟙 (((q.app b).toFunctor.obj
          ((P.fullsubcategory.map f ≫ r.app b).toFunctor.obj ξ)).obj.of.space.left.obj)) := by
  intro q r ξ
  apply heq_of_eq
  change yoneda.map (markedMapReindexSliceNatObj sY n P τ hP
    f ξ).hom.hom.iso.hom.hom.curve.hom = _
  rw [markedMapReindexSliceNatObj_hom_curve_hom, yoneda.map_id]
  rfl

/-- Forgetting the stable map commutes with relabelling on base change arrows. -/
theorem reindex_forgetful_naturality
    {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (τ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex τ.toEmbedding, η.of.property⟩⟩)
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let q := forgetfulMorphismOn P
    let r := markedMapReindexSlice sY n P τ hP
    let RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    ∀ ξ : (P.fullsubcategory.comp catULift.{1}).obj a,
      HEq (((q ≫ RfamOf τ).naturality f).hom.toNatTrans.app ξ)
        (((liftStrongTrans.{1} r ≫ q).naturality f).hom.toNatTrans.app ξ) := by
  intro abs q r RfamOf ξ
  let η := q ≫ RfamOf τ
  let θ := liftStrongTrans.{1} r ≫ q
  have obj (T) (x : (P.fullsubcategory.comp catULift.{1}).obj T) :
      (η.app T).toFunctor.obj x = (θ.app T).toFunctor.obj x := rfl
  have ext {T : Scheme.{0}} {x y x' y' : (markedCurveFamilies.{0} n).obj ⟨op T⟩}
      {u : x ⟶ y} {v : x' ⟶ y'} (hx : x = x') (hy : y = y')
      (h : HEq u.hom.iso.hom.1.left.hom v.hom.iso.hom.1.left.hom) : HEq u v := by
    subst x' y'
    exact heq_of_eq (markedCurveFamilies_hom_ext (eq_of_heq h))
  have hLift {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (u : F ⟶ G)
      {a b} (f : a ⟶ b) (x : F.obj a) :
      ((liftStrongTrans.{1} u).naturality f).hom.toNatTrans.app x =
        ULift.up ((u.naturality f).hom.toNatTrans.app x) := by
    apply ULift.ext
    change 𝟙 _ ≫ ((u.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hFam (τ : Equiv.Perm (Fin n)) {a b : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (x : (abs.comp (markedCurveFamilies.{0} n)).obj a) :
      ((RfamOf τ).naturality f).hom.toNatTrans.app x = 𝟙 _ := by
    change (markedCurveFamiliesReindexNatIso n τ (abs.map f)).hom.app x = _
    rw [markedCurveFamiliesReindexNatIso_hom_app]
    rfl
  have hl := Pseudofunctor.StrongTrans.comp_naturality_hom_app
    (liftStrongTrans.{1} r) q f ξ
  rw [hLift] at hl
  have hr := Pseudofunctor.StrongTrans.comp_naturality_hom_app q (RfamOf τ) f ξ
  rw [hFam] at hr
  refine HEq.trans (heq_of_eq (hr.trans (Category.comp_id _))) (HEq.trans ?_ (heq_of_eq hl.symm))
  refine ext (obj b (((P.fullsubcategory.comp catULift.{1}).map f).toFunctor.obj ξ))
    (congrArg ((abs.comp (markedCurveFamilies.{0} n)).map f).toFunctor.obj (obj a ξ)) ?_
  rw [markedCurveFamilies_comp_left_hom]
  have hn : ((q.app b).toFunctor.map
      (ULift.up ((r.naturality f).hom.toNatTrans.app ξ))).hom.iso.hom.1.left.hom =
      𝟙 _ := by
    exact eq_of_heq (reindex_forgetful_map sY n P τ hP f ξ)
  rw [hn]
  refine HEq.trans ?_ (heq_of_eq (Category.id_comp _).symm)
  rfl

/-- Projecting the universal prestable curve commutes with relabelling on base change arrows. -/
theorem reindex_projection_naturality (n : ℕ) (τ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    let RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    let RcurOf (τ : Equiv.Perm (Fin n)) :=
      liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n τ))
    ∀ X : (((universalPrestableCurve.{0} n).over S).comp catULift.{1}).obj a,
      HEq (((piUniv ≫ RfamOf τ).naturality f).hom.toNatTrans.app X)
        (((RcurOf τ ≫ piUniv).naturality f).hom.toNatTrans.app X) := by
  intro S abs piUniv RfamOf RcurOf X
  apply heq_of_eq
  have hLift {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (u : F ⟶ G)
      {a b} (f : a ⟶ b) (x : F.obj a) :
      ((liftStrongTrans.{1} u).naturality f).hom.toNatTrans.app x =
        ULift.up ((u.naturality f).hom.toNatTrans.app x) := by
    apply ULift.ext
    change 𝟙 _ ≫ ((u.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hFam (τ : Equiv.Perm (Fin n)) {a b : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (x : (abs.comp (markedCurveFamilies.{0} n)).obj a) :
      ((RfamOf τ).naturality f).hom.toNatTrans.app x = 𝟙 _ := by
    change (markedCurveFamiliesReindexNatIso n τ (abs.map f)).hom.app x = _
    rw [markedCurveFamiliesReindexNatIso_hom_app]
    rfl
  have hpi (Z : (((universalPrestableCurve.{0} n).over S).comp catULift.{1}).obj a) :
      (piUniv.naturality f).hom.toNatTrans.app Z = 𝟙 _ := by
    refine Eq.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
      (markedCurveStackLiftToFamilies n S) f Z) ?_
    rw [hLift]
    change ((markedCurveStackLiftToFamilies n S).app b).toFunctor.map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hc : ((RcurOf τ).naturality f).hom.toNatTrans.app X = 𝟙 _ := by
    rw [hLift]
    apply ULift.ext
    change (curvePseudofunctorReindexNatIso n τ (abs.map f)).hom.toNatTrans.app X = 𝟙 _
    rw [curvePseudofunctorReindexNatIso_hom_app]
    rfl
  have hl := Pseudofunctor.StrongTrans.comp_naturality_hom_app (RcurOf τ) piUniv f X
  have hr := Pseudofunctor.StrongTrans.comp_naturality_hom_app piUniv (RfamOf τ) f X
  rw [hpi, hFam, CategoryTheory.Functor.map_id] at hr
  rw [hc, hpi, CategoryTheory.Functor.map_id] at hl
  exact hr.trans hl.symm

/-- Fibrewise identifications of two section graphs over the identity on the base
are automatically compatible with changes of base. -/
theorem tautologicalCurve_section_relabel
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S : Scheme.{0} := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
    let V := ((universalPrestableCurve.{0} n).over S).comp catULift.{1}
    let q := degreeForgetfulMorphism Y n β
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    let fst := TauCeti.Stack.twoFiberProduct.fst.{0,1,0,1} q piUniv
    ∀ (r : M ⟶ M) (s : (tautologicalCurve Y n β).1 ⟶ V)
      (e : (fst ≫ r) ≫ q ≅ s ≫ piUniv),
    let ρ := TauCeti.Stack.twoFiberProduct.lift.{0,1,0,1} q piUniv (fst ≫ r) s e
    (∀ T (ξ : M.obj T), ∃ c : ((universalSections Y n β i ≫ ρ).app T).toFunctor.obj ξ ≅
        ((r ≫ universalSections Y n β j).app T).toFunctor.obj ξ,
        HEq c.hom.fst (𝟙 ((r.app T).toFunctor.obj ξ))) →
      Nonempty (universalSections Y n β i ≫ ρ ≅ r ≫ universalSections Y n β j) := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro S M V q piUniv fst r s e ρ hc
  let c := fun T ξ => (hc T ξ).choose
  have h (T) (ξ : M.obj T) : (c T ξ).hom.fst = 𝟙 ((r.app T).toFunctor.obj ξ) :=
    eq_of_heq (hc T ξ).choose_spec
  have hExt {T : LocallyDiscrete (Over S)ᵒᵖ}
      {x y : (tautologicalCurve Y n β).1.obj T} {f g : x ⟶ y}
      (h : f.fst = g.fst) : f = g := by
    apply CategoricalPullback.hom_ext h
    have w : x.iso.hom ≫ (piUniv.app T).toFunctor.map f.snd =
        x.iso.hom ≫ (piUniv.app T).toFunctor.map g.snd := by
      rw [← f.w, ← g.w, h]
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ⟨op T.as.unop.left⟩)).map_injective ((cancel_epi x.iso.hom).mp w)
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (NatIso.ofComponents
    (c T) (fun {x y} k => by
      apply hExt
      change (r.app T).toFunctor.map k ≫ (c T y).hom.fst =
        (c T x).hom.fst ≫ (r.app T).toFunctor.map k
      erw [h, h, Category.comp_id]))) ?_⟩
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext ξ
  apply hExt
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  change (c b ((M.map f).toFunctor.obj ξ)).hom.fst ≫
      (r.naturality f).hom.toNatTrans.app ξ ≫ 𝟙 _ =
    ((r.app b).toFunctor.map (𝟙 _) ≫ ((fst ≫ r).naturality f).hom.toNatTrans.app
      (((universalSections Y n β i).app a).toFunctor.obj ξ)) ≫
      (M.map f).toFunctor.map (c a ξ).hom.fst
  erw [h, h]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  change 𝟙 _ ≫ (r.naturality f).hom.toNatTrans.app ξ ≫ 𝟙 _ =
    ((r.app b).toFunctor.map (𝟙 _) ≫ (r.app b).toFunctor.map (𝟙 _) ≫
      (r.naturality f).hom.toNatTrans.app ξ) ≫ (M.map f).toFunctor.map (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm

/-- Reindexing comparison with identity components for the forgetful morphism. -/
theorem reindex_forgetful_cell
    {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (τ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ) (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex τ.toEmbedding, η.of.property⟩⟩) :
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let q := forgetfulMorphismOn P
    let r := markedMapReindexSlice sY n P τ hP
    let RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    ∃ e : liftStrongTrans.{1} r ≫ q ≅ q ≫ RfamOf τ, ∀ T x,
      HEq ((e.hom.as.app T).toNatTrans.app x)
        (𝟙 (((q ≫ RfamOf τ).app T).toFunctor.obj x)) := by
  intro abs q r RfamOf
  have strict {B : Type 1} [Category.{0} B] {F G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1,1}}
      (η θ : F ⟶ G)
      (ho : ∀ T x, (η.app T).toFunctor.obj x = (θ.app T).toFunctor.obj x)
      (hm : ∀ T {x y : F.obj T} (k : x ⟶ y),
        HEq ((η.app T).toFunctor.map k) ((θ.app T).toFunctor.map k))
      (hn : ∀ {a b} (f : a ⟶ b) x, HEq ((η.naturality f).hom.toNatTrans.app x)
        ((θ.naturality f).hom.toNatTrans.app x)) :
      ∃ e : η ≅ θ, ∀ T x, HEq ((e.hom.as.app T).toNatTrans.app x)
        (𝟙 ((θ.app T).toFunctor.obj x)) := by
    have sq {C : Type 1} [Category.{1} C] {x y z w : C} {u : x ⟶ y} {v : z ⟶ w}
        (p : x = z) (q : y = w) (h : HEq u v) :
        u ≫ eqToHom q = eqToHom p ≫ v := by
      subst z w
      cases eq_of_heq h
      simp
    have eqid {C : Type 1} [Category.{1} C] {x y : C} (p : x = y) :
        HEq (eqToHom p) (𝟙 y) := by subst y; rfl
    let A (T) := Cat.Hom.isoMk (NatIso.ofComponents (F := (η.app T).toFunctor)
      (G := (θ.app T).toFunctor) (fun x => eqToIso (ho T x))
      (fun {x y} k => sq (ho T x) (ho T y) (hm T k)))
    refine ⟨Pseudofunctor.StrongTrans.isoMk A ?_, fun T x => eqid (ho T x)⟩
    intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change eqToHom (ho b ((F.map f).toFunctor.obj x)) ≫ (θ.naturality f).hom.toNatTrans.app x =
      (η.naturality f).hom.toNatTrans.app x ≫ (G.map f).toFunctor.map (eqToHom (ho a x))
    rw [eqToHom_map]
    exact (sq (ho b ((F.map f).toFunctor.obj x))
      (congrArg (G.map f).toFunctor.obj (ho a x)) (hn f x)).symm
  refine strict (liftStrongTrans.{1} r ≫ q) (q ≫ RfamOf τ) (fun _ _ => rfl) ?_
    (fun f x => (reindex_forgetful_naturality sY n P τ hP f x).symm)
  intro T x y k
  apply heq_of_eq
  apply markedCurveFamilies_hom_ext
  rfl

/-- Reindexing comparison with identity components for the projection morphism. -/
theorem reindex_projection_cell (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let piUniv :=
      Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
        (markedCurveStackLiftToFamilies n S)
    let RfamOf (τ : Equiv.Perm (Fin n)) :=
      abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
    let RcurOf (τ : Equiv.Perm (Fin n)) :=
      liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n τ))
    ∃ e : RcurOf τ ≫ piUniv ≅ piUniv ≫ RfamOf τ, ∀ T x,
      HEq ((e.inv.as.app T).toNatTrans.app x)
        (𝟙 (((piUniv ≫ RfamOf τ).app T).toFunctor.obj x)) := by
  intro S abs piUniv RfamOf RcurOf
  let e : RcurOf τ ≫ piUniv ≅ piUniv ≫ RfamOf τ := by
    refine Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) ?_)) ?_
    · intro x y k
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact shrinkHoms_inverse_map_functor_map _
    · intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      change 𝟙 _ ≫ ((piUniv ≫ RfamOf τ).naturality f).hom.toNatTrans.app X =
        ((RcurOf τ ≫ piUniv).naturality f).hom.toNatTrans.app X ≫
          ((abs.comp (markedCurveFamilies.{0} n)).map f).toFunctor.map (𝟙 _)
      rw [Category.id_comp, CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact eq_of_heq (reindex_projection_naturality n τ f X)
  exact ⟨e, fun _ _ => HEq.rfl⟩

/-- A map of a two-fibre product induced by maps of the factors, with cells
that are identities, sends a point to the expected point. -/
theorem twoFiberProduct_lift_point {S : Scheme.{0}}
    {A B C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (q : A ⟶ C) (p : B ⟶ C)
    (r : A ⟶ A) (s : B ⟶ B) (R : C ⟶ C) (e₁ : r ≫ q ≅ q ≫ R) (e₂ : s ≫ p ≅ p ≫ R)
    (o₁ : ∀ T x, ((r ≫ q).app T).toFunctor.obj x = ((q ≫ R).app T).toFunctor.obj x)
    (o₂ : ∀ T x, ((s ≫ p).app T).toFunctor.obj x = ((p ≫ R).app T).toFunctor.obj x)
    (h₁ : ∀ T x, HEq ((e₁.hom.as.app T).toNatTrans.app x)
      (𝟙 (((q ≫ R).app T).toFunctor.obj x)))
    (h₂ : ∀ T x, HEq ((e₂.inv.as.app T).toNatTrans.app x)
      (𝟙 (((p ≫ R).app T).toFunctor.obj x))) :
    let fst := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} q p
    let snd := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} q p
    let E : (fst ≫ r) ≫ q ≅ (snd ≫ s) ≫ p :=
      (α_ fst r q) ≪≫ Bicategory.whiskerLeftIso fst e₁ ≪≫ (α_ fst q R).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{0, 1, 0, 1} q p) R ≪≫
      (α_ snd p R) ≪≫ Bicategory.whiskerLeftIso snd e₂.symm ≪≫ (α_ snd s p).symm
    let ρ := TauCeti.Stack.twoFiberProduct.lift.{0, 1, 0, 1} q p (fst ≫ r) (snd ≫ s) E
    ∀ T (X Y : CategoricalPullback (q.app T).toFunctor (p.app T).toFunctor),
      (r.app T).toFunctor.obj X.fst = Y.fst → (s.app T).toFunctor.obj X.snd = Y.snd →
      HEq ((R.app T).toFunctor.map X.iso.hom) Y.iso.hom →
      ∃ c : (show CategoricalPullback (q.app T).toFunctor (p.app T).toFunctor from
          (ρ.app T).toFunctor.obj X) ≅ Y, HEq c.hom.fst (𝟙 Y.fst) := by
  intro fst snd E ρ T X Y hf hs hi
  have graph {A B C : Type 1} [Category.{1} A] [Category.{1} B] [Category.{1} C]
      {f : A ⥤ C} {g : B ⥤ C} (x y : CategoricalPullback f g)
      (hf : x.fst = y.fst) (hs : x.snd = y.snd)
      (he : HEq x.iso.hom y.iso.hom) :
      ∃ c : x ≅ y, HEq c.hom.fst (𝟙 y.fst) := by
    obtain ⟨a, b, u⟩ := x
    obtain ⟨a', b', v⟩ := y
    change a = a' at hf
    change b = b' at hs
    subst a' b'
    have e : u = v := Iso.ext (eq_of_heq he)
    subst v
    exact ⟨Iso.refl _, HEq.rfl⟩
  have clean {C : Type 1} [Category.{1} C] (K : C ⥤ C) {z z' : C} (i : z ⟶ z')
      {a b : C} (u : a ⟶ K.obj z) (v : K.obj z' ⟶ b)
      (ha : a = K.obj z) (hb : b = K.obj z')
      (hu : HEq u (𝟙 (K.obj z))) (hv : HEq v (𝟙 (K.obj z'))) :
      HEq (𝟙 _ ≫ u ≫ 𝟙 _ ≫ K.map i ≫ 𝟙 _ ≫ v ≫ 𝟙 _) (K.map i) := by
    subst a b
    rw [eq_of_heq hu, eq_of_heq hv]
    simp only [Category.id_comp, Category.comp_id, heq_eq_eq]
  refine graph _ Y hf hs (HEq.trans ?_ hi)
  exact clean (R.app T).toFunctor X.iso.hom ((e₁.hom.as.app T).toNatTrans.app X.fst)
    ((e₂.inv.as.app T).toNatTrans.app X.snd) (o₁ T X.fst) (o₂ T X.snd)
    (h₁ T X.fst) (h₂ T X.snd)

theorem reindexCurve_marking (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) (T : Scheme.{0})
    (Z : (markedCurveFamilies.{0} n).obj ⟨op T⟩) :
    (MarkedCurveSections.reindexCurveFunctor σ T).obj
        ((MarkedCurveSections.markingFunctor n (σ j) T).obj ((ShrinkHoms.functor.{0} _).obj Z)) =
      (MarkedCurveSections.markingFunctor n j T).obj ((ShrinkHoms.functor.{0} _).obj
        ((MarkedCurveSections.reindexFibreFunctor σ T).obj Z)) := by
  rfl

theorem universalSections_snd (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (j : Fin n) (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T) :
    letI := degreeStableMapProperty_isClosed Y n β
    let piUniv := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
    let X : CategoricalPullback ((degreeForgetfulMorphism Y n β).app T).toFunctor
      (piUniv.app T).toFunctor := ((universalSections Y n β j).app T).toFunctor.obj ξ
    X.snd = ULiftHom.up.{0, 1, 1}.obj ((MarkedCurveSections.markingFunctor n j T.as.unop.left).obj
      ((ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)).obj
        (((degreeForgetfulMorphism Y n β).app T).toFunctor.obj ξ))) := by
  rfl

theorem section_snd
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T) :
    letI := degreeStableMapProperty_isClosed Y n β
    let abs : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let r := liftStrongTrans.{1} (markedMapReindexSlice Y.structureMap n
      (degreeStableMapProperty Y n β) σ
        (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))
    let piUniv := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
    let CP (T) := CategoricalPullback ((degreeForgetfulMorphism Y n β).app T).toFunctor
      (piUniv.app T).toFunctor
    let X : CP T := ((universalSections Y n β (σ j)).app T).toFunctor.obj ξ
    let Z : CP T := ((universalSections Y n β j).app T).toFunctor.obj
      ((r.app T).toFunctor.obj ξ)
    ((liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n σ))).app T).toFunctor.obj
      X.snd = Z.snd := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro abs r piUniv CP X Z
  let c := ((liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n σ))).app T).toFunctor
  let q := ((degreeForgetfulMorphism Y n β).app T).toFunctor
  have a := congrArg c.obj (universalSections_snd Y n β (σ j) T ξ)
  have b := congrArg (ULiftHom.up.{0, 1, 1} : MarkedCurveSections.Curve n T.as.unop.left ⥤
      ULiftHom.{1} (MarkedCurveSections.Curve n T.as.unop.left)).obj (reindexCurve_marking n σ j T.as.unop.left (q.obj ξ))
  have d := universalSections_snd Y n β j T ((r.app T).toFunctor.obj ξ)
  have e : (MarkedCurveSections.reindexFibreFunctor σ T.as.unop.left).obj (q.obj ξ) =
      q.obj ((r.app T).toFunctor.obj ξ) := by rfl
  have f := congrArg (fun W => (ULiftHom.up.{0, 1, 1} : MarkedCurveSections.Curve n T.as.unop.left ⥤
      ULiftHom.{1} (MarkedCurveSections.Curve n T.as.unop.left)).obj
    ((MarkedCurveSections.markingFunctor n j T.as.unop.left).obj
      ((ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)).obj W))) e
  exact a.trans (b.trans (f.trans d.symm))

theorem section_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) (j : Fin n) (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj T) :
    letI := degreeStableMapProperty_isClosed Y n β
    let abs : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let r := liftStrongTrans.{1} (markedMapReindexSlice Y.structureMap n
      (degreeStableMapProperty Y n β) σ
        (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))
    let piUniv := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
    let CP (T) := CategoricalPullback ((degreeForgetfulMorphism Y n β).app T).toFunctor
      (piUniv.app T).toFunctor
    let X : CP T := ((universalSections Y n β (σ j)).app T).toFunctor.obj ξ
    let Z : CP T := ((universalSections Y n β j).app T).toFunctor.obj
      ((r.app T).toFunctor.obj ξ)
    HEq (((abs.whiskerLeft (markedCurveFamiliesReindex.{0} n σ)).app T).toFunctor.map
      X.iso.hom) Z.iso.hom := by
  exact heq_of_eq (CategoryTheory.Functor.map_id _ _)

end HodgeAtoms.Stack
