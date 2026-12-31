module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_orbit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_pulled
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_eval_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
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

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y : SmoothProjectiveComplexVariety} (Z : D[schemeStack Y.scheme])
  {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
  (hW : IsDeligneMumford GP(J,Y))
  (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
  (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
    (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z)
  {k : ℕ} {β : H₂(Y)} (g : StackOver.Hom Q M(Y,k,β)) (P : PrestableTheory Y k β)
  (μ : P.CurveModel) (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
  (A : D[Q.X]) (a : A ⟶ A)
  (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; g.left.vcomp ev(Y,k,β,𝟙 Y.over,l),t) →
      (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))


set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism

/-- At an actual marking the section operator and the target operator
from the same point commute with evaluation. -/
theorem bigJFixed_marked_value (hZ : IsBundleComplex Z)
    (hf : M(Y,k,β).toBase = P.p.vcomp P.theory.b)
    (orb : bigJFixed_marked_orbit hQ Z pt hW act α g P μ v A a w)
    (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ζ : Cell(Q.X,schemeStack Y.scheme;g.left.vcomp ev(Y,k,β,𝟙 Y.over,j),t))
    (b : (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z ⟶
      (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z)
    (hb : bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) (Q.toBase.vcomp (schemeStackMap pt.left)) Z α t b) :
    a ≫ w j t ζ = w j t ζ ≫ b := by
  let p : StackOver.Hom M(Y,k,β) P.base := Over.homMk P.p hf.symm
  let q : StackOver.Hom Q P.base := Over.homMk (g.left.vcomp P.p) (Over.w (g ≫ p))
  let γ : StackOver.Hom P.base P.base := Over.homMk I(P.B) (Category.id_comp (obj := StackInGroupoids.{0}) P.theory.b)
  let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p)).symm
  have hc : c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) v I(P.B) = v ≪≫ c := by
    apply Iso.ext
    exact (Bicategory.rightUnitor_inv_naturality (B := SchPseudofunctor.{0}) v.hom).symm
  obtain ⟨hU,_⟩ := P.pulled_isProperNodalFamily hQ q g γ c
  obtain ⟨ew,hw,h⟩ := (bigJFixed_marked_orbit_iff ..).mp orb
  obtain ⟨sq,i,u,v',χ,⟨hi⟩,hχ,hm⟩ := (bigJFixed_curve_action_iff ..).mp (h q.left γ.left c v hc hU)
  obtain ⟨r,d,hr⟩ := bigJFixed_prestable_section μ.toCurveStackModel j
  let s := pulledCurveSection γ.left r d
  let e := pulledCurveSection_over γ.left r d
  have hs := bigJFixed_model_pulled g P μ q γ c j s e (by
    intro S x
    apply (bigJFixed_mark_plain _ _ j).mpr
    exact hr γ.left S _ ((γ.left.app ⟨op S⟩).toFunctor.obj x) (𝟙 _))
  obtain ⟨f,hf',he⟩ := bigJFixed_model_eval_explicit (Y := Y) (W := Y) hQ Z hZ
    (𝟙 Y.over) g A w P μ P.theory.F ew ((bigJFixed_model_marks_iff ..).mp hw) q γ c hU sq
  obtain ⟨η,hη⟩ := he j (pulledCurveSection q.left s e) (pulledCurveSection_over q.left s e) hs t ζ
  let ι := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left ≪≫ v.symm
  have eq := bigJFixed_loop_value (Q := Q) ι s e Y.structureMap pt hQ.1 (SDM Y.scheme)
    Z hU hW act α _ _ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
    χ i u v' hi hχ t η b hb
  erw [hη,hf',← Category.assoc a,hm,Category.assoc,Category.assoc _ _ b,eq] <;> rfl

end HodgeAtoms.Stack
