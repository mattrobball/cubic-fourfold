module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_scalar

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

variable (Y : Over SpecC) [ModObj (T₀).X Y]
    (z : Over.mk (𝟙 SpecC) ⟶ TZ) (ρ : Torus ⟶ Torus)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom))
    {K : D[schemeStack Y.left]} (φ : K ≅ A.cotangentObject sd(Y.left) bas)
    (u : St (schemeStack Y.left) ⟶ St (schemeStack Y.left))
    (b : (dmStackDerivedPullback u sd(Y.left) sd(Y.left)).obj (complexDual K) ⟶
      (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.left)))
        sd(Y.left) sd(Y.left)).obj (complexDual K))


/-- The factorization by the identity gives the marked coefficient
for the lifted action itself at the image of the chosen point. -/
theorem bigJFixed_target_original (hc : bigJFixed_target_covers Y z ρ A φ u b) :
    let M := Rep(Y)
    let y := schemeStackMap Y.hom
    let p : St (groupSchemeActionProduct TV M).X ⟶ St (schemeStack Y.left) := pr[TV,M]
    letI : ModObj TV Y := liftedTorusModObj Y
    let a := (schemeTargetAction Torus Y).choose
    let pt := (z ≫ IsoT) ≫ ρ.hom.hom
    ∃ (hU : IsDeligneMumford (groupSchemeActionProduct TV M).X)
      (β : (dmStackDerivedPullback a.smul sd(Y.left) hU).obj (complexDual K) ⟶
        (dmStackDerivedPullback p sd(Y.left) hU).obj (complexDual K)),
      bigJFixed_target_point sd(Y.left) hU p a.smul (actFst (G := TV) y)
        (y.vcomp (schemeStackMap pt.left)) (complexDual K) β u b := by
  intro M y p a pt
  have cov := (bigJFixed_target_covers_iff ..).mp hc ρ (𝟙 Torus) (Category.comp_id _)
  let : ModObj TV Y := liftedTorusModObj Y
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y =
      (inferInstance : ModObj TV Y) := bigJFixed_scalar_id Torus Y
  dsimp only at cov
  rw [hid] at cov
  obtain ⟨_,s,_,m,B,hU,hV,β,_,hb⟩ := cov
  let σ := (IsoT ≫ ρ.hom.hom) ≫ (Iso₀).inv.hom.hom
  have e : (z ≫ σ) ≫ IsoT = pt := by
    have e' : (Iso₀).inv.hom.hom ≫ IsoT = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) (Iso₀).inv_hom_id
    change (z ≫ ((IsoT ≫ ρ.hom.hom) ≫ (Iso₀).inv.hom.hom)) ≫ IsoT = (z ≫ IsoT) ≫ ρ.hom.hom
    rw [Category.assoc,Category.assoc (IsoT ≫ ρ.hom.hom),e',Category.comp_id,Category.assoc]
  have e₁ : (z ≫ σ).left ≫ (IsoT).left = pt.left := congrArg (fun f => f.left) e
  refine ⟨hU,β,?_⟩
  rw [← e₁]
  exact hb

end HodgeAtoms.Stack
