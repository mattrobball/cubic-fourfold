module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public section
open Module TensorProduct exteriorPower
namespace HodgeAtoms
/-- The wedge map for a split short exact sequence is bijective when the submodule and quotient
have chosen finite bases of the indicated ranks. -/
@[blueprint "ses_wedge_bijective_free_case"]
theorem sesWedgeBijectiveOfBases
    {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {a b : ℕ}
    (bU : Module.Basis (Fin a) R U) (bW : Module.Basis (Fin b) R W)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (s : W →ₗ[R] V)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hs : g.comp s = LinearMap.id) :
    Function.Bijective (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s))) := by
  have hg : Function.Surjective g :=
    Function.RightInverse.surjective (LinearMap.congr_fun hs)
  let e := TauCeti.exteriorPower.shortExactEquivOfBasis hf hfg hg bU bW
  suffices h : TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s)) = e.toLinearMap by
    rw [h]
    exact e.bijective
  apply TensorProduct.ext
  refine exteriorPower.linearMap_ext (N := ↥(⋀[R]^b W) →ₗ[R] ↥(⋀[R]^(a + b) V)) ?_
  apply AlternatingMap.ext
  intro u
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  have hgw : g ∘ (s ∘ w) = w := by
    ext j
    exact LinearMap.congr_fun hs (w j)
  have he := TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti hf hfg hg bU bW u (s ∘ w)
  rw [hgw] at he
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti,
    LinearEquiv.coe_toLinearMap, e, he]
  exact exteriorPower.wedge_ιMulti (f ∘ u) (s ∘ w)
end HodgeAtoms
