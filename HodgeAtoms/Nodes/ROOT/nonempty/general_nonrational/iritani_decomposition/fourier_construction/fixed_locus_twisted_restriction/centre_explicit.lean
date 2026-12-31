module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_orbit.api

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
  (μ₂ : P₂.CurveModel)

/-- **The sections of the centre on a chosen model.** The index complex of a chosen prestable theory
with the operator induced by the action at the central point has evaluations at the marks that are
the marked values of this model through the canonical comparison, and with them it is a central
orbit. -/
theorem bigJFixed_centre_explicit :
  let U := twoFibreProductStack P₂.p P₂.q
  let M₀ := M(F,m,β)
  let π : StackInGroupoids.Hom U M₀.X := fst(P₂.p,P₂.q)
  let j : StackInGroupoids.Hom (schemeStack F.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
  let K := (dmStackDerivedPullback j (SDM Y.scheme) (SDM F.scheme)).obj Z
  let point := (schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)
  ∀ b : K ⟶ K,
    bigJFixed_node_action (SDM F.scheme) (SDM Y.scheme) hW pr[J,Y] act
      (actFst (G := J) YS(Y).toBase) point Z α j b →
    let L : D[schemeStack F.scheme] ⥤ D[Q.X] :=
      dmStackDerivedPullback P₂.theory.F (SDM F.scheme) P₂.theory.hU ⋙
        (R*(π,P₂.theory.hM,P₂.theory.hU) : D[U] ⥤ D[M₀.X]) ⋙ dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1
    let e : L.obj K ≅ (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).obj
        ((R*(π,P₂.theory.hM,P₂.theory.hU)).obj
          ((dmStackDerivedPullback (P₂.theory.F.vcomp j) (SDM Y.scheme) P₂.theory.hU).obj Z)) :=
      (dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1).mapIso
        ((R*(π,P₂.theory.hM,P₂.theory.hU) : D[U] ⥤ D[M₀.X]).mapIso
          ((dmDerivedPullbackCompIso j P₂.theory.F (SDM Y.scheme) (SDM F.scheme)
            P₂.theory.hU).symm.app Z))
    ∃ v₂, bigJFixed_model_marks hQ Z i x₂ (L.obj K) v₂ P₂ μ₂ (P₂.theory.F.vcomp j) e ∧
      bigJFixed_centre_orbit hQ Z pt hW act α i x₂ (L.obj K) (L.map b) v₂ := by
  intro U M₀ π j K point b hb L e
  let H := dmStackDerivedPullback x₂.left P₂.theory.hM hQ.1
  let R : D[U] ⥤ D[M₀.X] := R*(π,P₂.theory.hM,P₂.theory.hU)
  let F₀ := dmStackDerivedPullback P₂.theory.F (SDM F.scheme) P₂.theory.hU
  let t := dmDerivedPullbackCompIso j P₂.theory.F (SDM Y.scheme) (SDM F.scheme) P₂.theory.hU
  obtain ⟨v,hv⟩ := bigJFixed_centre_values hQ Z i x₂ P₂ μ₂ (L.obj K) e
  refine ⟨v,hv,(bigJFixed_centre_orbit_iff ..).mpr ⟨P₂,μ₂,e,hv,?_⟩⟩
  refine bigJFixed_centre_law hQ Z pt hW act α x₂ P₂ i (L.obj K) (L.map b) e b hb ?_
  change H.map (R.map (F₀.map b)) ≫ H.map (R.map (t.inv.app Z)) =
    H.map (R.map (t.inv.app Z)) ≫ H.map (R.map (t.hom.app Z ≫ F₀.map b ≫ t.inv.app Z))
  erw [← H.map_comp, ← H.map_comp, ← R.map_comp, ← R.map_comp,t.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
