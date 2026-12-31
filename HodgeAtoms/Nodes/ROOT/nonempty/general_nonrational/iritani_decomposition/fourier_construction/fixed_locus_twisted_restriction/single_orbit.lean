module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_law.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_intertwine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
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

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "transport(" p "," q "," η ")" =>
  pulledCurveBaseMap p I(q) η
local notation "over(" p "," r "," q "," η ")" =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over p I(q) η).symm

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {Δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (x₁ : StackOver.Hom Q M(Y,k,Δ)) (x₂ : StackOver.Hom Q M(F,m,β))
  (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z)
  {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
  (hW : IsDeligneMumford GP(J,Y))
  (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
  (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
    (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)

include hZ in
seal stableMapDMRealization in
/-- For a single fixed component the prescribed models admit one equivariant
comparison preserving all specified evaluation maps. -/
theorem bigJFixed_single_orbit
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
    let U₂ := twoFibreProductStack T₂.p T₂.q
    let π₂ : StackInGroupoids.Hom U₂ M(F,m,β).X := fst(T₂.p,T₂.q)
    let F₂ := T₂.theory.F.vcomp (schemeStackMap i.left)
    ∀ (e₂ : E₂ ≅ (dmStackDerivedPullback x₂.left T₂.theory.hM hQ.1).obj
        ((R*(π₂,T₂.theory.hM,T₂.theory.hU)).obj ((dmStackDerivedPullback F₂ (SDM Y.scheme) T₂.theory.hU).obj Z)))
      (_h₂ : bigJFixed_model_marks hQ Z i x₂ E₂ v₂ T₂ μ₂ F₂ e₂)
      (a₁ : E₁ ⟶ E₁) (a₂ : E₂ ⟶ E₂),
    bigJFixed_marked_orbit (Y := Y) (J := J) (k := k) (β := Δ) hQ Z pt hW act α x₁ T₁ μ₁ (Iso.refl _) E₁ a₁ v₁ →
    bigJFixed_single_law (Y := Y) (J := J) (F := F) (m := m) (β := β) hQ Z pt hW act α x₂ T₂ i E₂ a₂ e₂ →
    ∃ j₀ : E₁ ≅ E₂, a₁ ≫ j₀.hom = j₀.hom ≫ a₂ ∧
    ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme; x₁.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))),t))
    (ζ' : Cell(Q.X,schemeStack Y.scheme; x₂.left.vcomp (value(F,m,β,ρ j).vcomp (schemeStackMap i.left)),t)),
    v₁ j t ζ = j₀.hom ≫ v₂ (ρ j) t ζ' := by
  intro L R u hb ht hm U₂ π₂ F₂ e₂ m₂ a₁ a₂ orb law
  refine Exists.elim ((bigJFixed_marked_orbit_iff ..).mp orb) fun e₁ h => ?_
  have m₁ := h.1
  let π := pulledCurves T₁.p T₁.q
  let V := twoFibreProductStack x₁.left π
  have hV : IsDeligneMumford V := by
    apply twoFibreProductStack_isDeligneMumford x₁.left π hQ.1 T₁.theory.hM.isAlgebraicStack
      T₁.theory.hU.isAlgebraicStack
    have flat := isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian T₁.p T₁.q) T₁.flat
    obtain ⟨a,b,c⟩ := (isRepresentableWith_iff _).mp flat
    exact (isRepresentableWith_iff _).mpr ⟨a,b,fun S t => ⟨(c S t).choose,trivial⟩⟩
  have hx := h.2 x₁.left T₁.p (Iso.refl _) (Iso.refl _) (by
    apply Iso.ext
    ext W x
    change 𝟙 _ ≫ (T₁.p.app W).toFunctor.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id]) hV
  obtain ⟨sl,j,y,v,χ,hz,hχ,ha⟩ := (bigJFixed_curve_action_iff ..).mp hx
  obtain ⟨r,sr,he,φ,ψ,j₀,hφ,hψ,hj,marks⟩ :=
    bigJFixed_single_marks hQ i x₁ x₂ Z hZ E₁ v₁ E₂ v₂ T₁ T₂ μ₁ μ₂ ρ u hb ht hm
      e₁ e₂ m₁ m₂ V hV _ _ sl
  refine ⟨j₀, ?_, marks⟩
  obtain ⟨h,hc⟩ := bigJFixed_single_identity x₁.left π
  refine bigJFixed_single_intertwine (Y := Y) (J := J) (F := F) (m := m) (β := β) hQ Z pt hW act α x₂ T₂ i E₂ a₂ e₂ law E₁ a₁
    hV _ r sr _ _ h hc _ _ he
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ T₁.theory.F).symm
    φ ψ j₀ hψ hj j y v χ hz hχ ?_
  rw [hφ]
  exact ha

end HodgeAtoms.Stack
