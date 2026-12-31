module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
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

/-- The evaluation comparison uses the specified Cartesian square and its canonical base-change map. -/
theorem bigJFixed_model_eval_explicit
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β))
  (E : D[Q.X])
  (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))
  (T : PrestableTheory W k β) (μ : T.CurveModel) :
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∀ (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
  (e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(π,T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z))),
  (∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
  ∃ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) ∧
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F s c η Z) ≫
      ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z) →
  ∀ {D : StackOver base} (q : StackOver.Hom Q D) (a : StackOver.Hom D T.base)
    (b : Cell(Q.X,T.B; x.left.vcomp T.p,q.left.vcomp a.left)),
    let V := twoFibreProductStack q.left (pulledCurves a.left T.q)
    let p : StackInGroupoids.Hom V Q.X := fst(q.left,pulledCurves a.left T.q)
    let L := pulledFamilyMap T.p T.q q.left x.left a.left b
    let G := L.vcomp F
    ∀ (hV : IsDeligneMumford V) (sq : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) π x.left L p),
  ∃ u : E ≅ (R*(p,hQ.1,hV)).obj ((dmStackDerivedPullback G (SDM Y.scheme) hV).obj Z),
  u.hom = e.hom ≫ mapBaseChange T.theory.hM T.theory.hU hV (SDM Y.scheme) π F L hQ.1
    (cartesianSquareCell sq).symm (Iso.refl _) Z ∧
  ∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
    ∀ (r : StackInGroupoids.Hom Q.X V)
    (d : Cell(Q.X,Q.X; Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor, r.vcomp p)),
    (∀ (S : Scheme.{0}) (w : Q.X.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[r.vcomp L,⟨op S⟩].obj w) =
      (μ.family (fib[T.p,⟨op S⟩].obj (fib[π,⟨op S⟩].obj
        (fib[r.vcomp L,⟨op S⟩].obj w)))).marking j) →
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    ∃
    (η' : Cell(Q.X,schemeStack Y.scheme; r.vcomp G,t)),
    v j t ζ = u.hom ≫ mapValue hQ.1 hV (SDM Y.scheme) p G r d η' Z := by
  intro M₀ U π F e hv D q a b V p L G hV sq
  let ε : Cell(V,schemeStack Y.scheme; L.vcomp F,G) := Iso.refl _
  have hbc := (mapBaseChange_isIso T.theory.hM T.theory.hU hQ.1 hV
    (bigJFixed_universal_nodal T) F sq ε hZ).1
  refine ⟨e ≪≫ @asIso _ _ _ _ _ hbc,rfl,?_⟩
  intro j y r d hr t ζ
  obtain ⟨s,c,η,hm,h⟩ := hv j
  obtain ⟨κ,hπ⟩ := bigJFixed_model_cell x T μ p L sq j s c hm r d hr
  let η' : Cell(Q.X,schemeStack Y.scheme; r.vcomp G,t) :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) r L F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) x.left s F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left η ≪≫ ζ
  refine ⟨η', (h t ζ).trans ?_⟩
  have hh := mapValue_baseChange T.theory.hM T.theory.hU hQ.1 hV (SDM Y.scheme)
    π F L (cartesianSquareCell sq).symm ε s c r d κ hπ η η' ζ (schemeStack_cell_eq _ _) Z
  exact (congrArg (fun f => e.hom ≫ f) hh).trans (Category.assoc e.hom _ _).symm

end HodgeAtoms.Stack
