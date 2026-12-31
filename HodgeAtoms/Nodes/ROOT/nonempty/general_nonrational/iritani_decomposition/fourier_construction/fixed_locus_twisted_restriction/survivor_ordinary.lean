module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_classifier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_domains
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
attribute [local irreducible] markedMapPull markedMapPullComp
attribute [local instance_reducible] StackOver.toOver StackOver.ofSlice stableMapDMRealization

open MarkedCurveSections
local notation "cm(" x ")" => Pseudofunctor.CoGrothendieck.map x

/-- A slice isomorphism carries the comparison with ordinary forgetting to
the lifted absolute classifier. -/
theorem bigJFixed_survivor_lift {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (g : sliceExtension P.fullsubcategory ⟶ markedCurveStack n)
    (j : P.fullsubcategory ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
    (l : P.fullsubcategory ⟶ prestableCurveStack n S)
    (kl : j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g ≅ l)
    (e : liftStrongTrans.{1} l ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P) :
    Nonempty (liftStrongTrans.{1} (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
      markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P) :=
  ⟨Bicategory.whiskerRightIso (liftStrongTransIso kl) (markedCurveStackLiftToFamilies n S) ≪≫ e⟩

local notation "S" => Spec (CommRingCat.of ℂ)
/-- A classifier agreeing with ordinary forgetting on the slice gives a natural
identification with the universal stable domains. -/
theorem bigJFixed_survivor_total (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let M := stableMapDMRealization Y n β
    letI := degreeStableMapProperty_isClosed Y n β
    let D := degreeStableMapProperty Y n β
    ∀ (j : D.fullsubcategory ⟶ (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension D.fullsubcategory)) (_ : IsSliceInclusion.{1,0,0,1} D.fullsubcategory j)
      (g : M.X.toSchPseudofunctor ⟶ markedCurveStack n)
      (_ : liftStrongTrans.{1} (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫
        markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism Y n β),
      ∃ t : ∀ z : M.X.toSchPseudofunctor.CoGrothendieck,
        (familyOf (cm(g).obj z).fiber).space.left.obj ≅ yoneda.obj ((stableMapCurve Y n β).obj z),
      (∀ z, (t z).hom ≫ yoneda.map (stableMapCurveBase z) =
        (familyOf (cm(g).obj z).fiber).space.hom.hom) ∧
      (∀ z j, ((familyOf (cm(g).obj z).fiber).marking j).hom ≫ (t z).hom =
        yoneda.map (stableMapCurveMark j z).1) ∧
      ∀ {z w} (u : z ⟶ w), HodgeAtoms.Stack.markedCurveTotalMap (cm(g).map u) ≫ (t w).hom =
        (t z).hom ≫ yoneda.map ((stableMapCurve Y n β).map u) := by
  intro M
  let := degreeStableMapProperty_isClosed Y n β
  intro D j hj g hg
  let d : sliceExtension D.fullsubcategory ⟶ markedCurveStack n := g
  have H := @bigJFixed_survivor_tau _ _ Y.structureMap n D (degreeStableMapProperty_isClosed Y n β)
    d j hj hg
  exact H

/-- An absolute lift of ordinary curve forgetting induces the cotangent
line of the given domain model. -/
theorem bigJFixed_survivor_realize (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) {P : PrestableTheory Y n β} (μ₁ : P.CurveModel)
    {hG hG' : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS hS' : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    {E : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG',hS'⟩}
    (hN : IsPrestableMarkedCotangentRepresentation i hG hS N)
    (hE : IsPrestableMarkedCotangentRepresentation i hG' hS' E) :
    letI := degreeStableMapProperty_isClosed Y n β
    let D := degreeStableMapProperty Y n β
    ∀ (j : D.fullsubcategory ⟶ (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension D.fullsubcategory)) (_ : IsSliceInclusion.{1,0,0,1} D.fullsubcategory j)
      (g : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ markedCurveStack n)
      (l : D.fullsubcategory ⟶ prestableCurveStack n S)
      (_ : j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g ≅ l)
      (_ : liftStrongTrans.{1} l ≫ markedCurveStackLiftToFamilies n S ≅ degreeForgetfulMorphism Y n β),
      Nonempty ((stackFiniteLocallyFree_pullback (Z := (stableMapDMRealization Y n β).X)
        (Y := ⟨markedCurveStack n,hG',hS'⟩) g E).carrier ≅
        (stackFiniteLocallyFree_pullback (Z := (stableMapDMRealization Y n β).X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) (P.p ≫ μ₁.b) N).carrier) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro D j hj g l kl e
  let hg := (@bigJFixed_survivor_lift _ _ Y.structureMap n D (degreeStableMapProperty_isClosed Y n β)
    g j l kl e).some
  have H := bigJFixed_survivor_total Y n β j hj g hg
  refine H.elim fun t ht => ?_
  refine bigJFixed_survivor_domains (Q := (stableMapDMRealization Y n β).X) (P.p ≫ μ₁.b)
    g hN hE (Iso.refl (stableMapCurve Y n β)) μ₁.total t
    (fun z => stableMapCurveBase z) (fun z => stableMapCurveBase z)
    (fun z => (stableMapCurveMark i z).1) (fun z => (stableMapCurveMark i z).1)
    μ₁.total_base ht.1 (fun z => μ₁.total_mark z i) (fun z => ht.2.1 z i)
    ?_ ?_ (fun _ => Category.id_comp _) (fun _ => Category.comp_id _)
  · intro z w u
    exact μ₁.total_map u
  · intro z w u
    have hn := ht.2.2 u
    rw [markedCurveTotalMap_def] at hn
    exact hn

/-- The ordinary pullback of the quotient marked line along the atlas equals
the marked line of any model of the stable domains. -/
theorem bigJFixed_survivor_ordinary (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let Q := stackActionQuotient T X.stack X.action
    let a := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    ∀ {P : PrestableTheory Y n β} (μ₁ : P.CurveModel)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      {N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩},
      IsPrestableMarkedCotangentRepresentation i hG hS N →
      Nonempty ((stackFiniteLocallyFree_pullback a L).carrier ≅
        (stackFiniteLocallyFree_pullback (Z := (stableMapDMRealization Y n β).X)
          (Y := ⟨markedCurveStack n,hG,hS⟩) (P.p ≫ μ₁.b) N).carrier) := by
  intro X Q a L hL P μ₁ hG hS N hN
  let := degreeStableMapProperty_isClosed Y n β
  let D := degreeStableMapProperty Y n β
  obtain ⟨j,hj⟩ := exists_isSliceInclusion D.fullsubcategory
  have K := bigJFixed_survivor_classifier T X.stack (degreeStableMapCoherentAction Y T hT n β)
    n i (stableMapLabelledCurveForgetting Y T hT n β).choose L
    ((isStableMapQuotientMarkedLine_iff Y T hT n β (𝟙 T) i L).mp hL) hj
  refine K.elim fun hG' k => k.elim fun hS' k => k.elim fun E k =>
    k.elim fun g k => k.elim fun l k => ?_
  let e := (bigJFixed_survivor_forget Y T hT n β l k.2.2.1).some
  exact ⟨k.2.1.some ≪≫ (bigJFixed_survivor_realize Y n β i μ₁ hN k.1 j hj g l k.2.2.2.some e).some⟩

end HodgeAtoms.Stack
