module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.rigid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_of_iso
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "at(" f "," z ")" => (CoGrothendieck.map f).obj z
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem seidelPointChart {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    (hT : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over]
    (d : (schemeStack Pt).toSchPseudofunctor ⟶ M(Y,n,β).X.toSchPseudofunctor)
    (hd : (fib[M(Y,n,β).toBase,⟨op Pt⟩].obj (fib[d,⟨op Pt⟩].obj ⟨⟨𝟙 Pt⟩⟩)).down.as = 𝟙 Pt)
    {X : Scheme.{0}} (p : X ⟶ Pt) (j : Fin n → (Pt ⟶ X)) (hj : ∀ i, j i ≫ p = 𝟙 Pt)
    (R : (X ⟶ Y.scheme) → Prop)
    (geo : ∀ u : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 Pt))⟩,
      (∀ i, (degreeEvaluationOver Y n β (Over.mk (𝟙 Pt)) i u).left =
        (fib[(stableMapMarkedEvaluationOver Y T₁ hT n β (𝟙 T₁) i).left,⟨op Pt⟩].obj
          (fib[d,⟨op Pt⟩].obj ⟨⟨𝟙 Pt⟩⟩)).down.as) →
      ∃ (c : X ⟶ Y.scheme) (e : X ≅ u.obj.of.obj.curve.total), R c ∧
        e.hom ≫ u.obj.of.obj.curve.toBase = p ∧
        (∀ i, j i ≫ e.hom = u.obj.of.obj.curve.marking i) ∧
        c = e.hom ≫ u.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 Pt) ∧
        Mono u.obj.of.obj.map) :
    Subsingleton (d ⟶ d) ∧
    ∃ (c : X ⟶ Y.scheme) (v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack T.p T.q)),
      R c ∧ IsTwoCartesian v (schemeStackMap p) (pulledCurves T.p T.q) d ∧
      Nonempty (Cell(schemeStack X,schemeStack Y.scheme;schemeStackMap c,v.vcomp T.theory.F)) ∧
      ∀ (i : Fin n)
        (σ : StackInGroupoids.Hom M(Y,n,β).X (twoFibreProductStack T.p T.q))
        (r : Cell(M(Y,n,β).X,M(Y,n,β).X; σ.vcomp (pulledCurves T.p T.q),
          Pseudofunctor.StrongTrans.id M(Y,n,β).X.toSchPseudofunctor)),
        (∀ (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩),
          μ.point T.p S (fib[σ,⟨op S⟩].obj w) ≫
            μ.familyMap (fib[T.p,⟨op S⟩].map ((r.hom.as.app ⟨op S⟩).toNatTrans.app w)) =
          (μ.family (fib[T.p,⟨op S⟩].obj w)).marking i) →
        Nonempty (Cell(schemeStack Pt,twoFibreProductStack T.p T.q;
          d.vcomp σ,(schemeStackMap (j i)).vcomp v)) := by
  let := degreeStableMapProperty_isClosed Y n β
  let w := fib[d,⟨op Pt⟩].obj ⟨⟨𝟙 Pt⟩⟩
  obtain ⟨g,u,hu⟩ := exists_inclFibre_obj_eq
    (F := (degreeStableMapProperty Y n β).fullsubcategory) (V := Pt) w
  have hg : g = 𝟙 Pt := by
    change (fib[M(Y,n,β).toBase,⟨op Pt⟩].obj w).down.as = _ at hd
    rw [← hu] at hd
    exact hd
  subst g
  obtain ⟨c,e,hc,hp,hm,hc',hmono⟩ := geo u (fun i =>
    (stableMapMarkedEvaluationOver_of_iso Y T₁ hT n β (𝟙 T₁) i (Over.mk (𝟙 Pt))
      w u (eqToIso hu.symm)).symm)
  refine ⟨seidelMonoCell Y n β (Over.mk (𝟙 Pt)) d u ⟨eqToIso hu.symm⟩ hmono,?_⟩
  have h : ∃ a : X ≅ (stableMapCurve Y n β).obj (CoGrothendieck.mk Pt w),
      a.hom ≫ stableMapCurveBase (CoGrothendieck.mk Pt w) = p ∧
      (∀ i, j i ≫ a.hom = (stableMapCurveMark i (CoGrothendieck.mk Pt w)).1) ∧
      c = a.hom ≫ target(Y,n,β,CoGrothendieck.mk Pt w) := by
    rw [← hu]
    refine ⟨e,?_,?_,hc'⟩
    · change e.hom ≫ u.obj.of.obj.curve.toBase ≫ 𝟙 _ = p
      rw [Category.comp_id,hp]
    · intro i
      change j i ≫ e.hom = 𝟙 _ ≫ u.obj.of.obj.curve.marking i
      rw [Category.id_comp,hm]
  obtain ⟨a,ha,hj',he⟩ := h
  obtain ⟨v,hsq,ht,hmark⟩ := seidelCurveChart μ d a p ha
  refine ⟨c,v,hc,hsq,?_,fun i => hmark i (j i) (hj i) (hj' i)⟩
  rw [he]
  exact ht
end HodgeAtoms
