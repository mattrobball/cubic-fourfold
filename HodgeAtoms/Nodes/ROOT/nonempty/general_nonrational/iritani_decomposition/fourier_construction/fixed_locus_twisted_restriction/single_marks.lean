module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_common
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false

open CategoryTheory.Pseudofunctor (CoGrothendieck)

seal stableMapDMRealization in
/-- The marked comparison on prescribed models uses the specified
first Cartesian square and the given section identifications. -/
theorem bigJFixed_single_marks {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {Δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x₁ : StackOver.Hom Q M(Y,k,Δ)) (x₂ : StackOver.Hom Q M(F,m,β))
  (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z)
  (E₁ : D[Q.X])
  (v₁ : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x₁.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
      (E₁ ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  (E₂ : D[Q.X])
  (v₂ : ∀ (j : Fin m) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x₂.left.vcomp (value(F,m,β,j).vcomp (schemeStackMap i.left)), t) →
      (E₂ ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  (T₁ : PrestableTheory Y k Δ) (T₂ : PrestableTheory F m β)
  (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
  (ρ : Fin k → Fin m) :
    let L := CoGrothendieck.map x₁.left
    let R := CoGrothendieck.map x₂.left
    ∀ u : L ⋙ stableMapCurve Y k Δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) →
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k Δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) →
      (∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1) →
    let U₁ := twoFibreProductStack T₁.p T₁.q
    let U₂ := twoFibreProductStack T₂.p T₂.q
    let π₁ : StackInGroupoids.Hom U₁ M(Y,k,Δ).X := fst(T₁.p,T₁.q)
    let π₂ : StackInGroupoids.Hom U₂ M(F,m,β).X := fst(T₂.p,T₂.q)
    let F₁ := T₁.theory.F
    let F₂ := T₂.theory.F.vcomp (schemeStackMap i.left)
    ∀ (e₁ : E₁ ≅ (dmStackDerivedPullback x₁.left T₁.theory.hM hQ.1).obj
        ((R*(π₁,T₁.theory.hM,T₁.theory.hU)).obj ((dmStackDerivedPullback F₁ (SDM Y.scheme) T₁.theory.hU).obj Z)))
      (e₂ : E₂ ≅ (dmStackDerivedPullback x₂.left T₂.theory.hM hQ.1).obj
        ((R*(π₂,T₂.theory.hM,T₂.theory.hU)).obj ((dmStackDerivedPullback F₂ (SDM Y.scheme) T₂.theory.hU).obj Z)))
      (_h₁ : bigJFixed_model_marks hQ Z (𝟙 Y.over) x₁ E₁ v₁ T₁ μ₁ F₁ e₁)
      (_h₂ : bigJFixed_model_marks hQ Z i x₂ E₂ v₂ T₂ μ₂ F₂ e₂)
      (V : StackInGroupoids.{0}) (hV : IsDeligneMumford V) (p : StackInGroupoids.Hom V Q.X)
      (l : StackInGroupoids.Hom V U₁)
      (sl : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π₁ x₁.left l p),
    ∃ (r : StackInGroupoids.Hom V U₂)
      (sr : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π₂ x₂.left r p)
      (he : l.vcomp F₁ = r.vcomp F₂),
    let G := l.vcomp F₁
    ∃ (φ : E₁ ≅ (R*(p,hQ.1,hV)).obj ((dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z))
      (ψ : E₂ ≅ (R*(p,hQ.1,hV)).obj ((dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z))
      (j₀ : E₁ ≅ E₂),
    φ.hom = e₁.hom ≫ mapBaseChange T₁.theory.hM T₁.theory.hU hV (SDM Y.scheme)
      π₁ F₁ l hQ.1 (ϖ := p) (g := x₁.left) (G := G) (cartesianSquareCell sl).symm (Iso.refl _) Z ∧
    ψ.hom = e₂.hom ≫ mapBaseChange T₂.theory.hM T₂.theory.hU hV (SDM Y.scheme)
      π₂ F₂ r hQ.1 (ϖ := p) (g := x₂.left) (G := G) (cartesianSquareCell sr).symm (eqToIso he.symm) Z ∧
    j₀ = φ ≪≫ ψ.symm ∧ ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme; x₁.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))),t))
    (ζ' : Cell(Q.X,schemeStack Y.scheme; x₂.left.vcomp (value(F,m,β,ρ j).vcomp (schemeStackMap i.left)),t)),
    v₁ j t ζ = j₀.hom ≫ v₂ (ρ j) t ζ' := by
  intro L R u hb ht hm U₁ U₂ π₁ π₂ F₁ F₂ e₁ e₂ m₁ m₂ V hV p l sl
  have a₁ := (bigJFixed_model_marks_iff ..).mp m₁
  have a₂ := (bigJFixed_model_marks_iff ..).mp m₂
  obtain ⟨r,⟨sr⟩,he,hs⟩ := bigJFixed_single_common hQ.1 i x₁ x₂ μ₁ μ₂ ρ u hb ht hm p l sl
  let G := l.vcomp F₁
  let ε₁ : Cell(V,schemeStack Y.scheme; l.vcomp F₁,G) := Iso.refl _
  let ε₂ : Cell(V,schemeStack Y.scheme; r.vcomp F₂,G) := eqToIso he.symm
  have bc₁ := (mapBaseChange_isIso T₁.theory.hM T₁.theory.hU hQ.1 hV
    (bigJFixed_universal_nodal T₁) F₁ sl ε₁ hZ).1
  have bc₂ := (mapBaseChange_isIso T₂.theory.hM T₂.theory.hU hQ.1 hV
    (bigJFixed_universal_nodal T₂) F₂ sr ε₂ hZ).1
  let φ := e₁ ≪≫ @asIso _ _ _ _ _ bc₁
  let ψ := e₂ ≪≫ @asIso _ _ _ _ _ bc₂
  refine ⟨r,sr,he,φ,ψ,φ ≪≫ ψ.symm,rfl,rfl,rfl,?_⟩
  intro j t ζ ζ'
  obtain ⟨s₁,c₁,η₁,hm₁,hv₁⟩ := a₁ j
  obtain ⟨s₂,c₂,η₂,hm₂,hv₂⟩ := a₂ (ρ j)
  obtain ⟨s,d,hl,hr⟩ := hs j
  obtain ⟨kl,pl⟩ := bigJFixed_model_cell x₁ T₁ μ₁ p l sl j s₁ c₁ hm₁ s d hl
  obtain ⟨kr,pr⟩ := bigJFixed_model_cell x₂ T₂ μ₂ p r sr (ρ j) s₂ c₂ hm₂ s d hr

  let η : Cell(Q.X,schemeStack Y.scheme; s.vcomp G,t) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) s l F₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) kl F₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) x₁.left s₁ F₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x₁.left η₁ ≪≫ ζ
  have h₁ : v₁ j t ζ = φ.hom ≫ mapValue hQ.1 hV (SDM Y.scheme) p G s d η Z := by
    have h := mapValue_baseChange T₁.theory.hM T₁.theory.hU hQ.1 hV (SDM Y.scheme)
      _ F₁ l (cartesianSquareCell sl).symm ε₁ s₁ c₁ s d kl pl η₁ η ζ (schemeStack_cell_eq _ _) Z
    exact (hv₁ t ζ).trans ((congrArg (fun f => e₁.hom ≫ f) h).trans (Category.assoc e₁.hom _ _).symm)
  have h₂ : v₂ (ρ j) t ζ' = ψ.hom ≫ mapValue hQ.1 hV (SDM Y.scheme) p G s d η Z := by
    have h := mapValue_baseChange T₂.theory.hM T₂.theory.hU hQ.1 hV (SDM Y.scheme)
      _ F₂ r (cartesianSquareCell sr).symm ε₂ s₂ c₂ s d kr pr η₂ η ζ' (schemeStack_cell_eq _ _) Z
    exact (hv₂ t ζ').trans ((congrArg (fun f => e₂.hom ≫ f) h).trans (Category.assoc e₂.hom _ _).symm)
  refine h₁.trans ?_
  rw [h₂]
  change φ.hom ≫ _ = (φ.hom ≫ ψ.inv) ≫ ψ.hom ≫ _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
