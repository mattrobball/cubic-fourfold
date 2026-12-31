module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_join
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "tot" => HodgeAtoms.markedCurveTotalMap

local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))


local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

/-- The marked label on an arm acts on the inverse normalized loop by the
specified character at the torus point giving the translation. -/
theorem bigJFixed_loop_arm (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S₀} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (v : ∀ U : Over S₀, (U ⟶ T.X) → Γ(U.left,⊤))
      (_ : BigJFixedLabelWeight T X ⟨markedCurveStack n,hG,hS⟩ (α ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose) N v)

      {P : PrestableTheory Y n β} (m : P.CurveModel) {W Q : StackOver S₀}
      (j : StackOver.Hom W Q) (p : StackOver.Hom Q (OnBase X))
    (t : StackOver.Hom W ⟨schemeStack T.X.left, schemeStackMap T.X.hom⟩)
    (w : St Q.X ⟶ St W.X)
    (_hw : ∀ (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩),
      ((ap(t.left,V)).obj ((ap(w,V)).obj x)).down.as =
        (1 : Over.mk (((ap(W.toBase,V)).obj ((ap(w,V)).obj x)).down.as) ⟶ T.X).left)
,
    let M : FppfSliceStack S₀ := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack Y n β⟩
    let i := coherentActionUnderlyingMap T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
      M (degreeStableMapCoherentAction Y T hT n β) α
    let τ : St W.X ⟶ St (stableMapDMRealization Y n β).X := j.left ≫ p.left ≫ i.left
    ∃ ξ : τ ≫ P.p ≅ τ ≫ P.p, Bicategory.whiskerLeftIso w ξ = Iso.refl _ ∧
      (∀ V (x : ob(W.X,V)), bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose
        gen(t.left,W.X,x) (m.family ((ap(τ ≫ P.p,V)).obj x)).space.hom.hom
        (m.domainValue ((ap(τ,V)).obj x) (𝟙 _))
        (m.domainValue ((ap(τ,V)).obj x) ((ξ.inv.as.app ⟨op V⟩).toNatTrans.app x))) ∧
      ∀ V (x : ob(W.X,V)), ∃ (U : Over S₀) (e : U.left = V) (g : U ⟶ T.X),
        eqToHom e.symm ≫ g.left = ((ap(t.left,V)).obj x).down.as ∧
        BigJFixedLoopScalar (τ ≫ P.p) ξ m.b N V x ((eqToHom e.symm).appTop.hom (v U g)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α hG hS N v hv P m W Q j p t w hw M i τ
  let q : StackOver.Hom W (OnBase X) :=
    (show W.toOver ⟶ (OnBase X).toOver from
      (show W.toOver ⟶ Q.toOver from j) ≫ (show Q.toOver ⟶ (OnBase X).toOver from p))
  let D := cm(q.left) ⋙ sliceExtensionTotalComparison X.val
  obtain ⟨g,hg,hu,ht⟩ := bigJFixed_loop_parameter T t w hw X q
  obtain ⟨l,hl,hJ⟩ := bigJFixed_loop_underlying T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
    M (degreeStableMapCoherentAction Y T hT n β) α j.left p.left
  let e : ∀ z, (D.obj z).base.left = z.base := fun z => ((ap(q.left,z.base)).obj z.fiber).2
  obtain ⟨ξ,hξ,hv',hs⟩ := bigJFixed_loop_join Y T hT n β α l hl N v hv m τ w t.left
    D hJ e g hg hu (fun z => ht z.base z.fiber)
  refine ⟨ξ,hξ,hv',fun V x => ⟨_,e ⟨V,x⟩,g ⟨V,x⟩,?_,hs V x⟩⟩
  have h := ht V x V (𝟙 V)
  rw [Category.id_comp] at h
  refine h.symm.trans ?_
  have h₁ := (ap(t.left,V)).map (((St W.X).mapId ⟨op V⟩).hom.toNatTrans.app x)
  exact Discrete.eq_of_hom (show ((ap(t.left,V)).obj (((St W.X).map (𝟙 V).op.toLoc).toFunctor.obj x)).down ⟶
    ((ap(t.left,V)).obj x).down from h₁)
end HodgeAtoms.Stack
