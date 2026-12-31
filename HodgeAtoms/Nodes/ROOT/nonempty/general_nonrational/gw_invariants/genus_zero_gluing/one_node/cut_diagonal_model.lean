module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».chow.refined_gysin

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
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

local notation "coord(" Y "," n "," r ")" => (Over.homMk (WidePullback.π (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) (WidePullback.π_arrow (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) :
    schemePower (SmoothProjectiveComplexVariety.over Y) n ⟶ SmoothProjectiveComplexVariety.over Y)
local notation "values(" Y "," n₁ "," n₂ ")" =>
  Over.mk (pullback.fst (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) n₂).hom ≫
      (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom)
local notation "matching(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  Over.mk (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left ≫
    ((coord(Y,n₁,i₁)).left ≫ (SmoothProjectiveComplexVariety.over Y).hom))
local notation "phiSch(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  pullback.map (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) n₂).hom
    (SmoothProjectiveComplexVariety.over Y).hom (SmoothProjectiveComplexVariety.over Y).hom
    (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left (𝟙 (Spec (.of ℂ)))
    (by rw [CategoryTheory.Category.comp_id]; exact (Over.w (coord(Y,n₁,i₁))).symm)
    (by rw [CategoryTheory.Category.comp_id]; exact (Over.w (coord(Y,n₂,i₂))).symm)
local notation "incSch(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  pullback.lift (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left)
    (pullback.snd (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left) (by
      rw [← Over.w (coord(Y,n₁,i₁)), ← Over.w (coord(Y,n₂,i₂)), ← Category.assoc,
        pullback.condition, Category.assoc])

/-- **The matching locus as a diagonal condition.** The stable maps cut at one node are the locus of the
product of the two stable-map stacks on which the values at the two marks agree, and the refined Gysin
pullback along the matching locus is the one along the diagonal of `Y`. -/
theorem OneNodeCut.exists_diagonalModel {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    ∃ (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
      (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y.over)))
      (_ : SmoothAlgebraicStackOfDimension (schemeOverStack Y.over) dimY(Y))
      (test : StackOver.Hom C.P (schemeOverStack sq(Y.over)))
      (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
      (_ : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
      (hi : IsStackRegularClosedImmersionOfCodimension dimY(Y) i.left)
      (_ : Nonempty (Cell(C.P.X, schemeStack Y.over.left;
        test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
        C.x.left.vcomp value(Y,n₁,β₁,i₁))))
      (_ : Nonempty (Cell(C.P.X, schemeStack Y.over.left;
        test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
        C.y.left.vcomp value(Y,n₂,β₂,i₂))))
      (g : StackOver.Hom (StackOver.twoFibreProduct test i) M(Y,k,β))
      (_ : OneNodeCutGluing Y i₁ i₂ e matched(test,i,C.x,M(Y,n₁,β₁)) matched(test,i,C.y,M(Y,n₂,β₂)) g)
      (q : StackOver.Hom (StackOver.twoFibreProduct C.test C.ι) (StackOver.twoFibreProduct test i))
      (_ : q.left.IsFiberwiseEquiv) (flat : IsFlatMorphismDMStacks q.left)
      (pure : IsPureRelativeDimensionDMStacks q.left 0)
      (_ : Nonempty (Cell((StackOver.twoFibreProduct C.test C.ι).X, C.P.X;
        q.left.vcomp (StackOver.twoFibreProductFst test i).left,
        (StackOver.twoFibreProductFst C.test C.ι).left)))
      (_ : Nonempty (Cell((StackOver.twoFibreProduct C.test C.ι).X, M(Y,k,β).X;
        q.left.vcomp g.left, C.p.left))),
      ∀ (a : ℤ) (z : rationalChowGroup C.P.X a),
        refinedGysin C.matching_dm C.values_dm C.product_dm C.ι C.test dimY(Y) C.regular a z =
          rationalChowReindex (Int.add_zero _) (rationalChowFlatPullback
            (twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test)
            (twoFibreProduct_dmFiniteType hY hT C.product_dm i test) q flat 0 pure (a - (dimY(Y) : ℤ))
            (refinedGysin hY hT C.product_dm i test dimY(Y) hi a z)) := by
  haveI : IsSeparated (sq(Y.over)).hom := by
    show IsSeparated (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  haveI : LocallyOfFiniteType (sq(Y.over)).hom := by
    show LocallyOfFiniteType (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  haveI : QuasiCompact (sq(Y.over)).hom := by
    show QuasiCompact (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    infer_instance
  have hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y.over)) :=
    Stack.schemeStackOver_dm_ft sq(Y.over)
  have hY : IsSeparatedDMFiniteType (schemeOverStack Y.over) := Stack.schemeStackOver_dm_ft Y.over
  have sm : SmoothAlgebraicStackOfDimension (schemeOverStack Y.over) dimY(Y) :=
    ⟨schemeStack_isAlgebraicStack _, schemeStack_smoothOver Y.over.hom Y.smooth,
      smoothSchemeStack_hasDimensionAt Y.over.hom (d := dimY(Y)) inferInstance⟩
  obtain ⟨v, hv⟩ := oneNodeCutProjectionHom (Y := Y) (i₁ := i₁) (i₂ := i₂)
  let test : StackOver.Hom C.P (schemeOverStack sq(Y.over)) :=
    (show C.P.toOver ⟶ (schemeOverStack sq(Y.over)).toOver from C.test ≫ v)
  let i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)) :=
    ⟨schemeStackMap (pullback.diagonal Y.over.hom), 𝟙 _, by
      show (schemeStackMap (pullback.diagonal Y.over.hom)).vcomp
        (schemeStackMap (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)) =
        schemeStackMap Y.over.hom ≫ 𝟙 (schemeStack (Spec (.of ℂ)))
      rw [← schemeStackMap_comp_eq, Category.comp_id, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]⟩
  let v' : StackOver.Hom (schemeOverStack matching(Y,n₁,n₂,i₁,i₂)) (schemeOverStack Y.over) :=
    ⟨schemeStackMap (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left ≫
      (coord(Y,n₁,i₁)).left), 𝟙 _, by
        show (schemeStackMap (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left ≫
          (coord(Y,n₁,i₁)).left)).vcomp (schemeStackMap Y.over.hom) =
          schemeStackMap matching(Y,n₁,n₂,i₁,i₂).hom ≫ 𝟙 (schemeStack (Spec (.of ℂ)))
        rw [← schemeStackMap_comp_eq, Category.comp_id, Category.assoc]
        rfl⟩
  have hi : IsStackRegularClosedImmersionOfCodimension dimY(Y) i.left :=
    oneNodeCutDiagonalRegular (Y := Y)
  haveI : Flat (coord(Y,n₁,i₁)).left := powerProjection_flat Y.over.hom n₁ i₁
  haveI : Flat (coord(Y,n₂,i₂)).left := powerProjection_flat Y.over.hom n₂ i₂
  have hb : IsTwoCartesian v'.left C.ι.left i.left v.left := by
    rw [hv, C.inclusion]
    exact schemePullbackIsTwoCartesian (flatMatching_pullbackSquare_flat Y
      (coord(Y,n₁,i₁)) (coord(Y,n₂,i₂)) incSch(Y,n₁,n₂,i₁,i₂)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1
  haveI : Smooth phiSch(Y,n₁,n₂,i₁,i₂) := oneNodeCutPhiSmooth
  obtain ⟨l, hl⟩ := oneNodeCutProjectionDim (Y := Y) (i₁ := i₁) (i₂ := i₂)
  have flat : IsFlatMorphismDMStacks v.left := by
    rw [hv]
    exact schemeStackMap_isFlatMorphismDMStacks
  have pure : IsPureRelativeDimensionDMStacks v.left l := by
    rw [hv]
    exact schemeStackMap_isPureRelativeDimensionDMStacks
  obtain ⟨q, he, hq, hqn, hf, hg⟩ := oneNodeCutGysinComparison hY hT C.matching_dm
    C.values_dm C.product_dm i C.ι test C.test dimY(Y) v v' flat l pure hb ⟨Iso.refl _⟩ hi C.regular
  obtain ⟨s, _, hs, hqs⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv q he
  let g : StackOver.Hom (StackOver.twoFibreProduct test i) M(Y,k,β) :=
    (show (StackOver.twoFibreProduct test i).toOver ⟶ M(Y,k,β).toOver from s ≫ C.p)
  obtain ⟨εx⟩ := cutInverseProjectionCell q s hs _ _ C.x hf
  obtain ⟨εy⟩ := cutInverseProjectionCell q s hs _ _ C.y hf
  obtain ⟨G⟩ := cutGluingTransport s (g' := g) εx εy (Iso.refl _) C.glue
  obtain ⟨h₁,h₂⟩ := oneNodeCutProjectionCells C v hv
  exact ⟨hY, hT, sm, test, i, rfl, hi, h₁, h₂, g, G, q, he, hq, hqn, hf,
    cutInverseGluingCell q s hs hqs C.p, hg⟩

end HodgeAtoms
