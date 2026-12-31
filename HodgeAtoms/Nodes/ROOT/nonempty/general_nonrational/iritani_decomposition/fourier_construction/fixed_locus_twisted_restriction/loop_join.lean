module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_realize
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


/-- A natural torus point and a comparison of total functors suffice to read
the labelled scalar on the normalized translating loop. -/
theorem bigJFixed_loop_join (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S₀} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (l : X.val ⟶ (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (v : ∀ U : Over S₀, (U ⟶ T.X) → Γ(U.left,⊤))
      (_ : BigJFixedLabelWeight T X ⟨markedCurveStack n,hG,hS⟩ (α ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose) N v)

      {P : PrestableTheory Y n β} (m : P.CurveModel) {W Q : StackInGroupoids.{0}}
      (τ : St W ⟶ St (stableMapDMRealization Y n β).X) (w : St Q ⟶ St W)
      (t : St W ⟶ St (schemeStack T.X.left))
      (D : CoGrothendieck (St W) ⥤ X.val.CoGrothendieck)
      (_ : cm(τ) ⋙ sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory =
        D ⋙ cm(l))
      (e : ∀ z, (D.obj z).base.left = z.base)
      (g : ∀ z, (D.obj z).base ⟶ T.X)
      (_ : ∀ {z u} (f : z ⟶ u), (D.map f).base ≫ g u = g z)
      (_ : ∀ z, g (cm(w).obj z) = 1)

      (_ : ∀ z V (k : V ⟶ z.base), ((ap(t,V)).obj (((St W).map k.op.toLoc).toFunctor.obj z.fiber)).down.as =
        k ≫ eqToHom (e z).symm ≫ (g z).left),
    let r := fun z => (eqToHom (e z).symm).appTop.hom (v _ (g z))
    ∃ ξ : τ ≫ P.p ≅ τ ≫ P.p, Bicategory.whiskerLeftIso w ξ = Iso.refl _ ∧
      (∀ V (x : ob(W,V)), bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose
        gen(t,W,x) (m.family ((ap(τ ≫ P.p,V)).obj x)).space.hom.hom
        (m.domainValue ((ap(τ,V)).obj x) (𝟙 _))
        (m.domainValue ((ap(τ,V)).obj x) ((ξ.inv.as.app ⟨op V⟩).toNatTrans.app x))) ∧
      ∀ V (x : ob(W,V)), BigJFixedLoopScalar (τ ≫ P.p) ξ m.b N V x (r ⟨V,x⟩) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α l hl hG hS N v hv P m W Q τ w t D hJ e g hg hw ht r
  obtain ⟨E,he,hu,hn,hs⟩ := bigJFixed_loop_slice Y T hT n β α l hl N v hv (cm(w)) D g hg hw
  have h := bigJFixed_loop_realize m T τ w t N r
  rw [hJ] at h
  exact h E hu hn (fun z => ⟨g z,e z,v _ (g z),ht z,he z,hs z,rfl⟩)
end HodgeAtoms.Stack
