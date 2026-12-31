module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_family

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

open scoped MonObj
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
set_option cleanup.letToHave false


local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)



local notation "IsoT" => (Iso₀).hom.hom.hom
local notation "TV" => (Torus).X
local notation "TZ" => (splitTorusOver SpecC (ULift.{0} (Fin 1))).X
local notation "Rep(" Y ")" => (⟨schemeStack (Over.left Y),schemeStackMap (Over.hom Y)⟩ : StackOver SpecC)
local notation "sd(" Y ")" => schemeStack_isDeligneMumford Y
local notation "bas" => (sd(SpecC)).isAlgebraicStack

/-- Choose a single translation and its tangent coefficient. At the common
cover the node calculation uses exactly its section and cotangent differential. -/
theorem bigJFixed_target_source (Y : Over SpecC) [ModObj (T₀).X Y]
    (z : Over.mk (𝟙 SpecC) ⟶ TZ) (ρ : Torus ⟶ Torus)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom))
    {K : D[schemeStack Y.left]} (φ : K ≅ A.cotangentObject sd(Y.left) bas)
    (hK : IsBundleComplex K)
    (hU : IsDeligneMumford (groupSchemeActionProduct TV Rep(Y)).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct TV Base(SpecC)).X) :
    let t := z ≫ IsoT
    let pt := t ≫ ρ.hom.hom
    let a := (SemiCartesianMonoidalCategory.toUnit Y ≫ (pt ≫ (chr ≫ cochr).hom.hom)) • (𝟙 Y)
    let u := schemeStackMap a.left
    let y := schemeStackMap Y.hom
    let M := Rep(Y)
    let Z := (groupSchemeActionProduct TV M).X
    let p : St Z ⟶ St (schemeStack Y.left) := pr[TV,M]
    let h := sd(Y.left)
    let L := A.cotangentObject h bas
    let I := Pseudofunctor.StrongTrans.id (St (schemeStack Y.left))
    let P := dmStackDerivedPullback p h hU
    ∃ (q : St Z ⟶ St (schemeStack Y.left))
      (w : St (schemeStack Y.left) ⟶ St Z)
      (ep : w ≫ p ≅ I) (ea : w ≫ q ≅ u)
      (eu : u ≫ y ≅ y ≫ 𝟙 (St (schemeStack SpecC))),
    let R := dmStackDerivedPullback q h hU
    let d := (RelativeDmCotangentDescent h h bas bas y y u (𝟙 _) eu A A).val
    ∃ θ : P.obj L ≅ R.obj L,
      (dmEtaleDerivedTriangleComparison q w u ea hU h h).hom.app L ≫ d =
        (dmStackDerivedPullback w hU h).map θ.inv ≫
          (dmEtaleDerivedTriangleComparison p w I ep hU h h).hom.app L ≫
          (dmDerivedPullbackIdentityIso (schemeStack Y.left) h).hom.app L ∧
      w.vcomp (actFst (G := TV) y) = y.vcomp (schemeStackMap pt.left) ∧
    ∃ (α : R.obj (complexDual K) ⟶ P.obj (complexDual K))
      (b : (dmStackDerivedPullback u h h).obj (complexDual K) ⟶
        (dmStackDerivedPullback I h h).obj (complexDual K)),
      α ≫ dualPullback h hU p K =
        dualPullback h hU q K ≫ complexDualMap (P.mapIso φ ≪≫ θ ≪≫ R.mapIso φ.symm).hom ∧
      bigJFixed_target_point h hU p q (actFst (G := TV) y)
        (y.vcomp (schemeStackMap pt.left)) (complexDual K) α u b ∧
      bigJFixed_target_covers Y z ρ A φ u b := by
  intro t pt a u y M Z p h L I P
  have lift := bigJFixed_lift_section Y z ρ (𝟙 Torus) ρ (Category.comp_id _)
  let : ModObj TV Y := liftedTorusModObj Y
  let : ModObj TV Y := CategoryTheory.Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y
  let : ModObj TV Y := CategoryTheory.Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y
  let act := (schemeTargetAction Torus Y).choose
  obtain ⟨w,ep,hw,⟨ea⟩,⟨eu⟩⟩ := lift
  have data := bigJFixed_target_at act pt h bas hU hV A hK φ u eu w ep ea hw
  obtain ⟨s,_,m,B,hd,α,hα,hi,hp⟩ := data
  refine ⟨act.smul,w,ep,ea,eu,?_⟩
  intro R d
  have H := @bigJFixed_target_family Y _ z ρ A K φ hK hU hV eu hi
  exact ⟨_,hd,hw,α,_,hα,hp,H⟩

end HodgeAtoms.Stack
