module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_loop_cut

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_law.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_coefficient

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
  {F : SmoothProjectiveComplexVariety} {m : ℕ} {β : H₂(F)}
  (x₂ : StackOver.Hom Q M(F,m,β)) (P₂ : PrestableTheory F m β) (i : F.over ⟶ Y.over)
  (E₂ : D[Q.X]) (a₂ : E₂ ⟶ E₂)
  (e₂ : E₂ ≅ (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).obj
    ((R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU)).obj
      ((dmStackDerivedPullback (P₂.theory.F.vcomp (schemeStackMap i.left))
        (SDM Y.scheme) P₂.theory.hU).obj Z)))

/-- For maps into the fixed centre the target action on the coefficient induces the section law on every Cartesian test. -/
theorem bigJFixed_single_law_of_node :
  let U := twoFibreProductStack P₂.p P₂.q
  let M₀ := M(F,m,β)
  let π : StackInGroupoids.Hom U M₀.X := fst(P₂.p,P₂.q)
  let F₂ := P₂.theory.F.vcomp (schemeStackMap i.left)
  let K := (dmStackDerivedPullback F₂ (SDM Y.scheme) P₂.theory.hU).obj Z
  let point := π.vcomp (M₀.toBase.vcomp (schemeStackMap pt.left))
  ∀ b : K ⟶ K,
    bigJFixed_node_action P₂.theory.hU (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) point Z α F₂ b →
    a₂ ≫ e₂.hom = e₂.hom ≫ (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).map
      ((R*(π,P₂.theory.hM,P₂.theory.hU)).map b) →
    bigJFixed_single_law hQ Z pt hW act α x₂ P₂ i E₂ a₂ e₂ := by
  intro U M₀ π F₂ K point b hb ha
  apply (bigJFixed_single_law_iff ..).mpr
  intro _ _ _ V hV p r sr k c h hc G G' j u v χ hj hχ y w
  obtain ⟨i₀,u₀,v₀,⟨hi⟩,hb₀⟩ := (bigJFixed_node_action_iff ..).mp hb
  obtain ⟨hj⟩ := hj
  have ebase : x₂.left.vcomp M₀.toBase = Q.toBase := x₂.w
  have hj' : Cell(V,schemeStack J.left;j.vcomp (actFst (G := J) YS(Y).toBase),
      (p.vcomp x₂.left).vcomp (M₀.toBase.vcomp (schemeStackMap pt.left))) := by
    let z : Cell(Q.X,schemeStack base;Q.toBase,x₂.left.vcomp M₀.toBase) := eqToIso ebase.symm
    exact hj ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) z (schemeStackMap pt.left) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) x₂.left M₀.toBase (schemeStackMap pt.left)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) p x₂.left _).symm
  obtain ⟨e⟩ := bigJFixed_target_coordinates (Y := YS(Y)) (Q := M₀) pt π (p.vcomp x₂.left) r
    i₀ j (cartesianSquareCell sr).symm hi hj' u₀ u (Iso.refl _)
  let θ := w.symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h G ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) G
  have hχ' := bigJFixed_single_coefficient (SDM Y.scheme) hW P₂.theory.hU _ _ i₀ u₀ v₀
    Z α b hb₀ hV r j e u v χ hχ θ
  have hR := bigJFixed_identity_restriction hQ.1 hV (SDM Y.scheme) p G k c w h hc θ
    (Iso.self_symm_id_assoc w _) Z
  have hB := bigJFixed_base_coefficient P₂.theory.hM P₂.theory.hU hV hQ.1 (SDM Y.scheme)
    π F₂ r (ϖ := p) (g := x₂.left) (cartesianSquareCell sr).symm Z b
  erw [← Category.assoc,ha,Category.assoc,hB,hχ',
    (R*(p,hQ.1,hV)).map_comp ((dmEtaleDerivedTwoMorphism (SDM Y.scheme) hV θ).hom.app Z),
    ← Category.assoc (mapRestriction ..),hR,Category.id_comp,Category.assoc e₂.hom y]
  rfl

end HodgeAtoms.Stack
