module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekind.GysinTrivial
import StacksFrontier.AlgebraicGeometry.Chow.GysinFundamentalClass
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.chart_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.parameter_supported
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.zero_chart
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X

/-- On a presentation of a family over the affine line, classes whose
difference on the stack is supported at zero have equal scheme Gysin images. -/
theorem bivariantSupportedGysin {H : StackOver S₀} (hH : IsSeparatedDMFiniteType H)
    (K : ClosedSubstack H.X) (hK : IsSeparatedDMFiniteType (K.toStackOver H))
    (hiK : IsProperMorphismDMStacks hK hH (K.inclusionOver H))
    (t : StackInGroupoids.Hom H.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (z : StackInGroupoids.Hom K.toStack (schemeStack S₀))
    (hz : IsTwoCartesian z (K.inclusionOver H).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t)
    (Y : Over S₀) [LocallyOfFiniteType Y.hom] (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    (d : StackOver.Hom (schemeOverStack Y) H) (hd : d.left.IsFiberwiseEquiv)
    (hdp : IsProperMorphismDMStacks hY hH d)
    (τ : Y.left ⟶ 𝔸(PUnit.{1}; S₀)) (hτ : d.left.vcomp t = schemeStackMap τ) (k : ℤ)
    (u v : (fun n : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Y.hom n) (k+1))
    (ξ : rationalChowGroup K.toStack (k+1))
    (hξ : chowProperPushforward ℂ (k+1) hK hH _ hiK ξ =
      chowProperPushforward ℂ (k+1) hY hH d hdp (schemeRationalChow Y (k+1) u) -
      chowProperPushforward ℂ (k+1) hY hH d hdp (schemeRationalChow Y (k+1) v)) :
    let s := τ.appTop (AffineSpace.coord S₀ PUnit.unit)
    let G := (Stacks.Chow.gysinChowOfInvertible C₀ Y.hom k L₀(Y.left) s).toIntLinearMap.baseChange ℚ
    G u = G v := by
  intro s G
  let J := Stacks.Divisors.zeroScheme Y.left L₀(Y.left) s
  let A : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
  let j : A ⟶ Y := Over.homMk J.subschemeι rfl
  have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (J.subschemeι ≫ Y.hom))
  obtain ⟨hA, q, hqp, hq, hc, _⟩ := bivariantZeroChart K hK t z hz Y hY d hd τ hτ
  obtain ⟨w, hw⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hA hK q hq (k+1)).2 ξ
  obtain ⟨a, ha⟩ := (schemeRationalChow A (k+1)).surjective w
  obtain ⟨hj, hpush⟩ := bivariantPushChart hA hY hK hH hqp hdp hiK j
    ⟨eqToIso (by rw [schemeOverStackMap_left]; exact hc.symm)⟩
  have h := hpush (k+1) a
  rw [ha, hw, hξ, ← map_sub, ← map_sub] at h
  have heq := (schemeRationalChow Y (k+1)).injective
    ((chowProperPushforward_bijective_of_fiberwiseEquiv hY hH d hd (k+1)).1 h)
  rw [← sub_eq_zero, ← map_sub, ← heq]
  exact bivariantParameterSupported Y s k a

end HodgeAtoms.Stack
