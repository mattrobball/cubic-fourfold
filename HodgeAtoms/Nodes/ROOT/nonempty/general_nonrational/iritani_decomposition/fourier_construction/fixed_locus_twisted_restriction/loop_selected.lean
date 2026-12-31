module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_of_translates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_scalar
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
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2


local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),
  schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver S₀)

local notation "gen(" g "," Q "," r ")" => (fun (V : Scheme.{0}) t =>
  (ap(g,V)).obj (((St Q).map (Quiver.Hom.op t).toLoc).toFunctor.obj r))

/-- Restriction to the section preserves the scalar after changing the group. -/
theorem bigJFixed_loop_select_of_arm (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (v : ∀ U : Over S₀, (U ⟶ T.X) → Γ(U.left,⊤))
      {P : PrestableTheory Y n β} (m : P.CurveModel) {W Q : StackOver S₀}
      (j : StackOver.Hom W Q)
    (t : StackOver.Hom W ⟨schemeStack T.X.left, schemeStackMap T.X.hom⟩)
    (w : St Q.X ⟶ St W.X)
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : T.X ⟶ L) (ha : (schemeTargetAction T Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (t₀ : St W.X ⟶ St (schemeStack L.left))
    (hg : t.left.vcomp (schemeStackMap δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j.left ≅ 𝟙 (St Q.X))
    (g : StackOver.Hom Q (stableMapDMRealization Y n β)) :
    ∀ (τ : St W.X ⟶ St (stableMapDMRealization Y n β).X), τ = j.left ≫ g.left →
    (∃ ξ : τ ≫ P.p ≅ τ ≫ P.p, Bicategory.whiskerLeftIso w ξ = Iso.refl _ ∧
      (∀ V (x : ob(W.X,V)), bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose
        gen(t.left,W.X,x) (m.family ((ap(τ ≫ P.p,V)).obj x)).space.hom.hom
        (m.domainValue ((ap(τ,V)).obj x) (𝟙 _))
        (m.domainValue ((ap(τ,V)).obj x) ((ξ.inv.as.app ⟨op V⟩).toNatTrans.app x))) ∧
      ∀ V (x : ob(W.X,V)), ∃ (U : Over S₀) (e : U.left = V) (g : U ⟶ T.X),
        eqToHom e.symm ≫ g.left = ((ap(t.left,V)).obj x).down.as ∧
        BigJFixedLoopScalar (τ ≫ P.p) ξ m.b N V x ((eqToHom e.symm).appTop.hom (v U g))) →
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops j.left w us aY t₀ g P V →
    ∃ u, V u ∧ ∀ S (x : ob(Q.X,S)), ∃ (U : Over S₀) (e : U.left = S) (b : U ⟶ T.X),
      eqToHom e.symm ≫ b.left = ((ap(t.left,S)).obj ((ap(s,S)).obj x)).down.as ∧
      BigJFixedLoopScalar (g.left.vcomp P.p) u m.b N S x ((eqToHom e.symm).appTop.hom (v U b)) := by
  intro τ he hh V hV
  subst τ
  obtain ⟨ξ,hξ,ht,hs⟩ := hh
  obtain ⟨R,hR,h⟩ := (bigJFixed_section_loops_iff ..).mp hV
  have hr := bigJFixed_family_of_translates j.left w aY t₀ g P R m hR ξ hξ
    (fun S x => bigJFixed_prefix_change δ ha hg x (ht S x))
  refine ⟨_,(h _).mpr ⟨ξ,hr,rfl⟩,fun S x => ?_⟩
  obtain ⟨U,e,b,hb,hu⟩ := hs S ((ap(s,S)).obj x)
  refine ⟨U,e,b,hb,?_⟩
  let d := α_ (show St W.X ⟶ St Q.X from j.left) (show St Q.X ⟶ St (stableMapDMRealization Y n β).X from g.left) P.p
  exact bigJFixed_section_scalar us (g.left.vcomp P.p) (d.symm ≪≫ ξ ≪≫ d) m.b N S x _
    (bigJFixed_loop_scalar_conjugate d ξ _ (Iso.self_symm_id_assoc d _) m.b N S _ _ hu)

/-- Evaluate the normalized translating loop at a section after changing the group. -/
theorem bigJFixed_loop_selected (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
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
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : T.X ⟶ L) (_ha : (schemeTargetAction T Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_hg : t.left.vcomp (schemeStackMap δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j.left ≅ 𝟙 (St Q.X)),
    let M : FppfSliceStack S₀ := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
    let i := coherentActionUnderlyingMap T X (trivialCoherentAction (yonedaGrp.obj T) X.val)
      M (degreeStableMapCoherentAction Y T hT n β) α
    ∀ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (_ : (g.left : St Q.X ⟶ St (stableMapDMRealization Y n β).X) = @CategoryStruct.comp SchPseudofunctor.{0} _ (St Q.toOver.left) (St (OnBase X).toOver.left) (St (stableMapDMRealization Y n β).X) p.left i.left),
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops j.left w us aY t₀ g P V →
    ∃ u, V u ∧ ∀ S (x : ob(Q.X,S)), ∃ (U : Over S₀) (e : U.left = S) (b : U ⟶ T.X),
      eqToHom e.symm ≫ b.left = ((ap(t.left,S)).obj ((ap(s,S)).obj x)).down.as ∧
      BigJFixedLoopScalar (g.left.vcomp P.p) u m.b N S x ((eqToHom e.symm).appTop.hom (v U b)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α hG hS N v hv P m W Q j p t w hw L _ aY δ ha t₀ hg s us
  dsimp only
  intro g he V hV
  refine bigJFixed_loop_select_of_arm Y T n β N v m j t w aY δ ha t₀ hg s us g _ ?_
    (bigJFixed_loop_arm.{0,0} Y T hT n β α N v hv m j p t w hw) V hV
  erw [he]
  rfl
end HodgeAtoms.Stack
