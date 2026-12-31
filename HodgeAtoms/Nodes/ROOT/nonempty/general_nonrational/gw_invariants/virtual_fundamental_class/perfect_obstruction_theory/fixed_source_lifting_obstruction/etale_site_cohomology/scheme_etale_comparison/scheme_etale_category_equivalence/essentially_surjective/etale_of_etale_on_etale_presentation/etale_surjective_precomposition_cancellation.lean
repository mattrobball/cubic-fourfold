module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Smooth.EtaleCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.SmoothArtin

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation.formally_unramified_of_etale_surjective_precomposition"]
theorem formally_unramified_of_etale_surjective_precomposition
    {W U V : Scheme} (e : W ⟶ U) (f : U ⟶ V)
    (he : Etale e) (hsurj : Surjective e) (hef : Etale (e ≫ f)) :
    FormallyUnramified f := by
  let heI : Etale e := he
  let hefI : Etale (e ≫ f) := hef
  let hsurjI : Surjective e := hsurj
  rw [formallyUnramified_iff]
  intro U₀ hU₀ V' hV' hUV
  let _ : Algebra Γ(V, U₀) Γ(U, V') := (f.appLE U₀ V' hUV).hom.toAlgebra
  show Algebra.FormallyUnramified Γ(V, U₀) Γ(U, V')
  rw [Algebra.formallyUnramified_iff_forall]
  intro q
  -- point of `U` corresponding to `q`, and a point of `W` above it
  set x : U := (hV'.isoSpec.inv q).1 with hxdef
  have hxV : x ∈ V' := (hV'.isoSpec.inv q).2
  have hqx : hV'.primeIdealOf ⟨x, hxV⟩ = q := by
    have h2 : ((hV'.isoSpec.inv ≫ hV'.isoSpec.hom)) q = q := by
      rw [hV'.isoSpec.inv_hom_id]
      rfl
    exact h2
  obtain ⟨w, hw⟩ := e.surjective x
  -- affine neighborhood of `w` lying over `V'`
  have hpre : w ∈ (↑(e ⁻¹ᵁ V') : Set W) := by
    show (e w) ∈ (↑V' : Set U)
    rw [hw]
    exact hxV
  have hopen : IsOpen (↑(e ⁻¹ᵁ V') : Set W) := (e ⁻¹ᵁ V').isOpen
  obtain ⟨_, ⟨W''', hW''', rfl⟩, hwW, hsub⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hpre hopen
  have hle' : W''' ≤ e ⁻¹ᵁ V' := hsub
  have hle'' : W''' ≤ (e ≫ f) ⁻¹ᵁ U₀ := by
    show W''' ≤ e ⁻¹ᵁ (f ⁻¹ᵁ U₀)
    exact hle'.trans (e.preimage_mono hUV)
  -- the two étale appLE ring maps into `C = Γ(W, W''')`
  have hEe : ((e.appLE V' W''' hle').hom).Etale := e.etale_appLE hV' hW''' hle'
  have hEef : (((e ≫ f).appLE U₀ W''' hle'').hom).Etale :=
    (e ≫ f).etale_appLE hU₀ hW''' hle''
  let _ : Algebra Γ(U, V') Γ(W, W''') := (e.appLE V' W''' hle').hom.toAlgebra
  let _ : Algebra Γ(V, U₀) Γ(W, W''') := ((e ≫ f).appLE U₀ W''' hle'').hom.toAlgebra
  let hEtBC : Algebra.Etale Γ(U, V') Γ(W, W''') := hEe
  let hEtAC : Algebra.Etale Γ(V, U₀) Γ(W, W''') := hEef
  let hTowABC : IsScalarTower Γ(V, U₀) Γ(U, V') Γ(W, W''') := by
    apply IsScalarTower.of_algebraMap_eq'
    show ((e ≫ f).appLE U₀ W''' hle'').hom =
      ((e.appLE V' W''' hle').hom).comp ((f.appLE U₀ V' hUV).hom)
    have hcc := Scheme.Hom.appLE_comp_appLE e f U₀ V' W''' hUV hle'
    rw [← CommRingCat.hom_comp]
    exact (congrArg CommRingCat.Hom.hom hcc).symm
  -- prime of `C` lying over `q`
  set q' : PrimeSpectrum Γ(W, W''') := hW'''.primeIdealOf ⟨w, hwW⟩ with hq'def
  have hPtEq : PrimeSpectrum.comap (e.appLE V' W''' hle').hom q' = q := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE (f := e) (x := w)
      V' hV' W''' hW''' hle' hwW
    have hsub2 : (⟨e w, hle' hwW⟩ : ↥V') = ⟨x, hxV⟩ := Subtype.ext hw
    rw [hsub2, hqx] at h
    exact h
  have hAlgEq : algebraMap Γ(U, V') Γ(W, W''') = (e.appLE V' W''' hle').hom :=
    RingHom.algebraMap_toAlgebra _
  have hIdEq : Ideal.comap (algebraMap Γ(U, V') Γ(W, W''')) q'.asIdeal
      = q.asIdeal := by
    have h := congrArg PrimeSpectrum.asIdeal hPtEq
    rw [PrimeSpectrum.comap_asIdeal, ← hAlgEq] at h
    exact h
  let hlie : q'.asIdeal.LiesOver q.asIdeal :=
    (Ideal.liesOver_iff _ _).mpr hIdEq.symm
  let hqp : q.asIdeal.IsPrime := q.isPrime
  let hqp' : q'.asIdeal.IsPrime := q'.isPrime
  let hAlg : Algebra (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver q.asIdeal q'.asIdeal
  -- `C_{q'}` is formally étale over `B_q`
  let hFETC : Algebra.FormallyEtale Γ(W, W''')
      (Localization.AtPrime q'.asIdeal) :=
    Algebra.FormallyEtale.of_isLocalization (q'.asIdeal.primeCompl)
  let hFETBCq' : Algebra.FormallyEtale Γ(U, V')
      (Localization.AtPrime q'.asIdeal) :=
    Algebra.FormallyEtale.comp Γ(U, V') Γ(W, W''')
      (Localization.AtPrime q'.asIdeal)
  let hFETBqCq' : Algebra.FormallyEtale (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal) :=
    Algebra.FormallyEtale.localization_base (q.asIdeal.primeCompl)
  -- `Ω` vanishes over `C_{q'}`, hence over `B_q` by faithful flatness
  let hFUACq' : Algebra.FormallyUnramified Γ(V, U₀)
      (Localization.AtPrime q'.asIdeal) :=
    Algebra.FormallyUnramified.comp Γ(V, U₀) Γ(W, W''')
      (Localization.AtPrime q'.asIdeal)
  have hSubT : Subsingleton Ω[Localization.AtPrime q'.asIdeal⁄Γ(V, U₀)] :=
    inferInstance
  have hSubTensor : Subsingleton
      (TensorProduct (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q'.asIdeal)
        Ω[Localization.AtPrime q.asIdeal⁄Γ(V, U₀)]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      Γ(V, U₀) (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal)).injective.subsingleton
  have hLocHom : IsLocalHom
      (algebraMap (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q'.asIdeal)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom _ _ _ hIdEq.symm
  let hFF : Module.FaithfullyFlat (Localization.AtPrime q.asIdeal)
      (Localization.AtPrime q'.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hSubBq : Subsingleton Ω[Localization.AtPrime q.asIdeal⁄Γ(V, U₀)] :=
    Module.FaithfullyFlat.lTensor_reflects_triviality
      (Localization.AtPrime q.asIdeal) (Localization.AtPrime q'.asIdeal)
      Ω[Localization.AtPrime q.asIdeal⁄Γ(V, U₀)]
  exact ⟨hSubBq⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation"]
theorem etale_surjective_precomposition_cancellation
    {W U V : Scheme} (e : W ⟶ U) (f : U ⟶ V)
    (he : Etale e) (hsurj : Surjective e) (hef : Etale (e ≫ f)) : Etale f := by
  have hcomp_smooth : Smooth (e ≫ f) := by infer_instance
  have hf_smooth : Smooth f :=
    (etale_source_locality W U V e f he hsurj).1 hcomp_smooth
  have hf_flat : Flat f := @AlgebraicGeometry.instFlatOfSmooth U V f hf_smooth
  have hf_lfp : LocallyOfFinitePresentation f :=
    @AlgebraicGeometry.instLocallyOfFinitePresentationOfSmooth U V f hf_smooth
  have hf_unramified : FormallyUnramified f :=
    formally_unramified_of_etale_surjective_precomposition e f he hsurj hef
  exact @Etale.of_formallyUnramified_of_flat _ _ f hf_flat hf_unramified hf_lfp

end HodgeAtoms.SmoothArtin
