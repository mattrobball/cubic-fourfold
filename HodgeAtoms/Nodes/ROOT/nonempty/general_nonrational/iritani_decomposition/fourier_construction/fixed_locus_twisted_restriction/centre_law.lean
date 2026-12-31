module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_loop_cut

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_law_of_node
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_pull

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


local notation "wr(" h "," f ")" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h f
local notation "wl(" f "," h ")" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f h
local notation "aa(" f "," g "," h ")" => Bicategory.associator (B := SchPseudofunctor.{0}) f g h

/-- Pull the point action on the target tangent complex over the fixed locus through the universal map and the direct image to obtain the centre section law. -/
theorem bigJFixed_centre_law :
  let U := twoFibreProductStack P₂.p P₂.q
  let M₀ := M(F,m,β)
  let π : StackInGroupoids.Hom U M₀.X := fst(P₂.p,P₂.q)
  let j : StackInGroupoids.Hom (schemeStack F.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
  let K := (dmStackDerivedPullback j (SDM Y.scheme) (SDM F.scheme)).obj Z
  let point := (schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)
  ∀ b : K ⟶ K,
    bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) point Z α j b →
    let t := dmDerivedPullbackCompIso j P₂.theory.F (SDM Y.scheme) (SDM F.scheme) P₂.theory.hU
    let b' := t.hom.app Z ≫ (dmStackDerivedPullback P₂.theory.F (SDM F.scheme) P₂.theory.hU).map b ≫
      t.inv.app Z
    a₂ ≫ e₂.hom = e₂.hom ≫ (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).map
      ((R*(π,P₂.theory.hM,P₂.theory.hU)).map b') →
    bigJFixed_single_law hQ Z pt hW act α x₂ P₂ i E₂ a₂ e₂ := by
  intro U M₀ π j K point b hb t b' ha
  let ρ : StackInGroupoids.Hom U P₂.C := TauCeti.Stack.twoFiberProduct.snd P₂.p P₂.q
  obtain ⟨eq⟩ := P₂.theory.valid.2.1
  obtain ⟨ep⟩ := P₂.theory.valid.2.2.1
  let u : Cell(U,schemeStack base;P₂.theory.F.vcomp (schemeStackMap F.structureMap),π.vcomp M₀.toBase) :=
    P₂.theory.eF ≪≫ wl(ρ,eq.symm) ≪≫ aa(ρ,P₂.q,P₂.theory.b).symm ≪≫
      wr((twoFibreProductComm P₂.p P₂.q).symm,P₂.theory.b) ≪≫ aa(π,P₂.p,P₂.theory.b) ≪≫ wl(π,ep)
  let r := schemeStackMap pt.left
  let hp := aa(P₂.theory.F,schemeStackMap F.structureMap,r).symm ≪≫ wr(u,r) ≪≫ aa(π,M₀.toBase,r)
  have hv := bigJFixed_node_pull (SDM F.scheme) (SDM Y.scheme) hW _ _ _ point Z α j b hb
    P₂.theory.hU P₂.theory.F _ hp (P₂.theory.F.vcomp j) (Iso.refl _)
  apply bigJFixed_single_law_of_node hQ Z pt hW act α x₂ P₂ i E₂ a₂ e₂ b' _ ha
  have hid : dmEtaleDerivedTwoMorphism (SDM Y.scheme) P₂.theory.hU (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (P₂.theory.F.vcomp j)) =
      Iso.refl _ := by
    apply Iso.ext
    apply NatTrans.ext
    funext A
    exact dmEtaleDerivedTwoMorphism_refl_app _ _ _ A
  erw [hid,Iso.trans_refl] at hv
  exact hv

end HodgeAtoms.Stack
