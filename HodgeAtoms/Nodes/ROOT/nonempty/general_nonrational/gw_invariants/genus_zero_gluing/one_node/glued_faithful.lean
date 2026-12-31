module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_family
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

/-- Forgetting the map to the target is faithful on arrows of stable maps. -/
theorem PrestableTheory.p_faithful {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)}
    {n : ℕ} {T : PrestableTheory Y n β} (m : T.CurveModel) (S : Scheme.{0}) :
    (T.p.app ⟨op S⟩).toFunctor.Faithful := by
  let F := M(Y,n,β).X.toSchPseudofunctor
  let I := CoGrothendieck.ι F S
  haveI : I.Faithful := coGrothendieckIota_faithful _ _
  haveI : (stableMapFamily Y n β).Faithful := (qrrStableMapFamilyFullyFaithful Y n β).2
  refine ⟨?_⟩
  intro r r' u v h
  apply I.map_injective
  apply (stableMapFamily Y n β).map_injective
  apply markedMapCurveMap_ext
  · apply Over.OverMorphism.ext
    obtain ⟨e, he⟩ := stableMapFamily_iota_map_base_left_eqToHom Y n β S u
    obtain ⟨e', he'⟩ := stableMapFamily_iota_map_base_left_eqToHom Y n β S v
    exact he.trans he'.symm
  · have eq : (CoGrothendieck.map (T.p.vcomp m.b)).map (I.map u) =
        (CoGrothendieck.map (T.p.vcomp m.b)).map (I.map v) := by
      unfold I
      rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      exact congrArg (fun t => (CoGrothendieck.ι (markedCurveStack n) S).map
        ((m.b.app ⟨op S⟩).toFunctor.map t)) h
    have a := m.total_map (I.map u)
    rw [eq] at a
    have b := a.symm.trans (m.total_map (I.map v))
    exact yoneda.map_injective ((cancel_epi (m.total (I.obj r)).hom).mp b)

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ}
    {P Q D : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (hPcart : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (j : StackOver.Hom Q (StackOver.twoFibreProduct test i)) (hj : j.left.IsFiberwiseEquiv)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (hx'cell : Nonempty (Cell(Q.X, M(Y,n₁,β₁).X; j.left.vcomp matched(test,i,x,M(Y,n₁,β₁)).left, x'.left)))
    (hy'cell : Nonempty (Cell(Q.X, M(Y,n₂,β₂).X; j.left.vcomp matched(test,i,y,M(Y,n₂,β₂)).left, y'.left)))
    (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (e₁ : Cell(Q.X, T₁.B; x'.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y'.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left))
include x y hPcart μ₁ μ₂ a₁ a₂ test i j hj x' y' hx'cell hy'cell e₁ e₂ in
/-- The two curves recover both piece arrows and hence the arrow of the matching stack. -/
theorem gluedMaps_faithful (S : Scheme.{0}) :
    ((twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c).app ⟨op S⟩).toFunctor.Faithful := by
  haveI : ((j.left.app ⟨op S⟩).toFunctor).IsEquivalence := (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hj S
  obtain ⟨cellx⟩ := hx'cell
  obtain ⟨celly⟩ := hy'cell
  obtain ⟨cellP, hPlift⟩ := hPcart.exists_lift_isEquivalence
  haveI : ((TauCeti.Stack.twoFiberProduct.lift M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase x.left y.left cellP).app ⟨op S⟩).toFunctor.IsEquivalence :=
    hPlift (op S)
  refine ⟨?_⟩
  intro r r' e e' h
  have hβd : ((q.left.app ⟨op S⟩).toFunctor.map e) = ((q.left.app ⟨op S⟩).toFunctor.map e') :=
    congrArg CategoricalPullback.Hom.snd h
  have key {n : ℕ} {βn : H₂(Y)} {T_ : PrestableTheory Y n βn} (m : T_.CurveModel)
      (x_ : StackOver.Hom Q M(Y,n,βn)) (a : StackOver.Hom D T_.base)
      (cell : Cell(Q.X, T_.B; x_.left.vcomp T_.p, q.left.vcomp a.left)) :
      (x_.left.app ⟨op S⟩).toFunctor.map e = (x_.left.app ⟨op S⟩).toFunctor.map e' := by
    haveI := PrestableTheory.p_faithful m S
    apply (T_.p.app ⟨op S⟩).toFunctor.map_injective
    apply (cancel_mono ((cell.hom.as.app ⟨op S⟩).toNatTrans.app r')).mp
    exact ((cell.hom.as.app ⟨op S⟩).toNatTrans.naturality e).trans
      ((congrArg (fun t => (cell.hom.as.app ⟨op S⟩).toNatTrans.app r ≫
        (a.left.app ⟨op S⟩).toFunctor.map t) hβd).trans
        ((cell.hom.as.app ⟨op S⟩).toNatTrans.naturality e').symm)
  have hx' := key μ₁ x' a₁ e₁
  have hy' := key μ₂ y' a₂ e₂
  have hJ : ((j.left.app ⟨op S⟩).toFunctor.map e) = ((j.left.app ⟨op S⟩).toFunctor.map e') := by
    apply CategoricalPullback.hom_ext
    · haveI : ((TauCeti.Stack.twoFiberProduct.lift M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase x.left y.left cellP).app ⟨op S⟩).toFunctor.Faithful :=
        inferInstance
      apply Functor.map_injective
        ((TauCeti.Stack.twoFiberProduct.lift M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase x.left y.left cellP).app ⟨op S⟩).toFunctor
      apply CategoricalPullback.hom_ext
      · have h1 : ((x.left.app ⟨op S⟩).toFunctor.map (((j.left.app ⟨op S⟩).toFunctor.map e).fst)) =
            (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r) ≫
              ((x'.left.app ⟨op S⟩).toFunctor.map e) ≫
              inv (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r') := by
          rw [← cancel_mono (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r')]
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          exact (cellx.hom.as.app ⟨op S⟩).toNatTrans.naturality e
        have h1' : ((x.left.app ⟨op S⟩).toFunctor.map (((j.left.app ⟨op S⟩).toFunctor.map e').fst)) =
            (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r) ≫
              ((x'.left.app ⟨op S⟩).toFunctor.map e') ≫
              inv (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r') := by
          rw [← cancel_mono (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r')]
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          exact (cellx.hom.as.app ⟨op S⟩).toNatTrans.naturality e'
        exact h1.trans ((congrArg (fun t => ((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r ≫
          t ≫ inv (((cellx.hom.as.app ⟨op S⟩).toNatTrans).app r')) hx').trans h1'.symm)
      · have h2 : ((y.left.app ⟨op S⟩).toFunctor.map (((j.left.app ⟨op S⟩).toFunctor.map e).fst)) =
            (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r) ≫
              ((y'.left.app ⟨op S⟩).toFunctor.map e) ≫
              inv (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r') := by
          rw [← cancel_mono (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r')]
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          exact (celly.hom.as.app ⟨op S⟩).toNatTrans.naturality e
        have h2' : ((y.left.app ⟨op S⟩).toFunctor.map (((j.left.app ⟨op S⟩).toFunctor.map e').fst)) =
            (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r) ≫
              ((y'.left.app ⟨op S⟩).toFunctor.map e') ≫
              inv (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r') := by
          rw [← cancel_mono (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r')]
          simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          exact (celly.hom.as.app ⟨op S⟩).toNatTrans.naturality e'
        exact h2.trans ((congrArg (fun t => ((celly.hom.as.app ⟨op S⟩).toNatTrans).app r ≫
          t ≫ inv (((celly.hom.as.app ⟨op S⟩).toNatTrans).app r')) hy').trans h2'.symm)
    · exact HodgeAtoms.schemeStack_hom_subsingleton (S := Y.over.left) ⟨op S⟩ _ _
  exact Functor.map_injective (j.left.app ⟨op S⟩).toFunctor hJ
end HodgeAtoms.Stack
