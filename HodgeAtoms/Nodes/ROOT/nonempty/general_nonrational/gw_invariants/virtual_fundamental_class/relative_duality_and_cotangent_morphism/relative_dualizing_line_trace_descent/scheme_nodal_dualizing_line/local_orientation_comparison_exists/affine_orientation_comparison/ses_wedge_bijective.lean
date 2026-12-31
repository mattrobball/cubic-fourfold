module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.Determinant.ConstantRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_wedge_bijective.free_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_wedge_bijective.localized_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_wedge_bijective.localized_comparison

@[expose] public section
open Module TensorProduct exteriorPower

/-- For a split short exact sequence of finite projective modules of constant ranks a and b,
the wedge map induced by the injection and any section of the quotient is bijective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_wedge_bijective"]
theorem HodgeAtoms.sesWedgeBijective
    {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R W] [Module.Projective R W]
    {a b : ℕ} (ha : ∀ p, Module.rankAtStalk (R := R) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := R) W p = b)
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (s : W →ₗ[R] V)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hs : g.comp s = LinearMap.id) :
    Function.Bijective (TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s))) := by
  let φ := TensorProduct.lift ((wedge R V a b).compl₁₂ (map a f) (map b s))
  have h_bij : Function.Bijective φ := by
    apply bijective_of_localized_maximal
    intro P hP
    obtain ⟨bU, bW, hfP, hfgP, hsP⟩ :=
      HodgeAtoms.sesWedgeLocalizedData ha hb f g s hf hfg hs P
    have hlocal : Function.Bijective
        (TensorProduct.lift ((wedge (Localization P.primeCompl)
          (LocalizedModule P.primeCompl V) a b).compl₁₂
            (map a (LocalizedModule.map P.primeCompl f))
            (map b (LocalizedModule.map P.primeCompl s)))) :=
      HodgeAtoms.sesWedgeBijectiveOfBases bU bW
        (LocalizedModule.map P.primeCompl f) (LocalizedModule.map P.primeCompl g)
        (LocalizedModule.map P.primeCompl s) hfP hfgP hsP
    exact HodgeAtoms.sesWedgeLocalizedComparison f s P.primeCompl hlocal
  exact h_bij
