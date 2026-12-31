module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_mark
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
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

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(Y)}
  (x : StackOver.Hom Q M(Y,k,β))
  (T : PrestableTheory Y k β) (μ : T.CurveModel)

seal stableMapDMRealization in
/-- The evaluation operators on this model can be computed using the
very same sections pulled from the prestable base. -/
theorem bigJFixed_actual_values :
    let π : StackInGroupoids.Hom (twoFibreProductStack T.p T.q) M(Y,k,β).X := fst(T.p,T.q)
    let H := dmStackDerivedPullback x.left T.theory.hM hQ.1
    let E := H.obj ((R*(π,T.theory.hM,T.theory.hU)).obj
      ((dmStackDerivedPullback T.theory.F (SDM Y.scheme) T.theory.hU).obj Z))
    ∃ v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,β,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z),
      bigJFixed_model_marks hQ Z (𝟙 Y.over) x E v T μ T.theory.F (Iso.refl _) ∧
      ∀ j : Fin k,
      let y := value(Y,k,β,j).vcomp (schemeStackMap (𝟙 Y.scheme))
      ∃ (r : StackInGroupoids.Hom T.B T.C)
        (b : Cell(T.B,T.B; Pseudofunctor.StrongTrans.id T.B.toSchPseudofunctor, r.vcomp T.q)),
      let s := pulledCurveSection T.p r b
      let c := pulledCurveSection_over T.p r b
      ∃ η : Cell(M(Y,k,β).X,schemeStack Y.scheme; s.vcomp T.theory.F,y),
        (∀ (S : Scheme.{0}) (w : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op S⟩),
          μ.point T.p S (fib[s,⟨op S⟩].obj w) ≫
            μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
          (μ.family (fib[T.p,⟨op S⟩].obj w)).marking j) ∧
        ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
        v j t ζ = H.map (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π T.theory.F s c η Z) ≫
          ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
            dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z := by
  intro π H E
  choose r b hm he using bigJFixed_actual_mark μ
  let s (j : Fin k) := pulledCurveSection T.p (r j) (b j)
  let c (j : Fin k) := pulledCurveSection_over T.p (r j) (b j)
  let y (j : Fin k) := value(Y,k,β,j).vcomp (schemeStackMap (𝟙 Y.scheme))
  let η (j : Fin k) : Cell(M(Y,k,β).X,schemeStack Y.scheme; (s j).vcomp T.theory.F,y j) :=
    (he j).some ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) value(Y,k,β,j)).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) value(Y,k,β,j) (eqToIso schemeStackMap_id_eq.symm)
  let v (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (y j),t)) :=
    H.map (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π T.theory.F (s j) (c j) (η j) Z) ≫
      ((dmDerivedPullbackCompIso (y j) x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z
  refine ⟨v, (bigJFixed_model_marks_iff ..).mpr ?_, fun j => ⟨r j,b j,η j,hm j,fun _ _ => rfl⟩⟩
  intro M₀ U π₀ j
  exact ⟨s j,c j,η j,hm j,fun _ _ => (Category.id_comp _).symm⟩

end HodgeAtoms.Stack
