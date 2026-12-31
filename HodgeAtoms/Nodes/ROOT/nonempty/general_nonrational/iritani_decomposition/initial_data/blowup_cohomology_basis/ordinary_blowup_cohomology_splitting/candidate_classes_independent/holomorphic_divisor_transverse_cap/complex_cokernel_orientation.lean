module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic

public section

open Module TauCeti

namespace HodgeAtoms

section Quotient

variable {V V' C C' : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
  [AddCommGroup C] [Module ℝ C] [AddCommGroup C'] [Module ℝ C']

/-- A real vector space `C` which is the quotient of a complex vector space `V` by a complex
subspace `S` is real isomorphic to `V ⧸ S`. -/
theorem exists_quotient_equiv (S : Submodule ℂ V) (g : V →ₗ[ℝ] C) (hg : Function.Surjective g)
    (hS : ∀ v, v ∈ S ↔ g v = 0) :
    ∃ i : (V ⧸ S) ≃ₗ[ℝ] C, ∀ v, i (Submodule.Quotient.mk v) = g v := by
  have h : S.restrictScalars ℝ = LinearMap.ker g := by
    ext v
    exact hS v
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv ℝ S).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg)), fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- A complex linear map `F` which induces a bijection of complex quotients induces a real linear
isomorphism of real vector spaces isomorphic to these quotients. -/
theorem exists_equiv_of_bijective_mapQ (S : Submodule ℂ V) (S' : Submodule ℂ V')
    (g : V →ₗ[ℝ] C) (hg : Function.Surjective g) (hS : ∀ v, v ∈ S ↔ g v = 0)
    (g' : V' →ₗ[ℝ] C') (hg' : Function.Surjective g') (hS' : ∀ v, v ∈ S' ↔ g' v = 0)
    (F : V →ₗ[ℂ] V') (hF : S ≤ S'.comap F) (hbij : Function.Bijective (S.mapQ S' F hF)) :
    ∃ ψ : C ≃ₗ[ℝ] C', ∀ v, ψ (g v) = g' (F v) := by
  obtain ⟨i, hi⟩ := exists_quotient_equiv S g hg hS
  obtain ⟨i', hi'⟩ := exists_quotient_equiv S' g' hg' hS'
  refine ⟨i.symm.trans (((LinearEquiv.ofBijective _ hbij).restrictScalars ℝ).trans i'),
    fun v ↦ ?_⟩
  rw [← hi v, LinearEquiv.trans_apply, LinearEquiv.trans_apply, i.symm_apply_apply, ← hi' (F v)]
  rfl

end Quotient

section Orientation

variable {E V C E' V' C' : Type*}
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [Module.Finite ℝ E]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [Module.Finite ℝ V]

/-- **Complex orientations in a short exact sequence.** For a short exact sequence
`0 → E → V → C → 0` of complex vector spaces, the complex orientations of `E` and `C` induce the
complex orientation of `V`. -/
theorem ofExact_complexOrientation [AddCommGroup C] [Module ℂ C] [Module ℝ C]
    [IsScalarTower ℝ ℂ C] [FiniteDimensional ℂ C] [Module.Finite ℝ C]
    {f : E →ₗ[ℂ] V} {g : V →ₗ[ℂ] C} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {m n : ℕ} (hm : 2 * finrank ℂ E = m) (hn : 2 * finrank ℂ C = n)
    (hV : 2 * finrank ℂ V = m + n) :
    Orientation.ofExact (f := f.restrictScalars ℝ) (g := g.restrictScalars ℝ) hf hfg hg
        (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
        (Orientation.reindex ℝ C (finCongr hn) (complexOrientation C))
        (finrank_real_eq_two_mul_finrank_complex.trans hm)
        (finrank_real_eq_two_mul_finrank_complex.trans hn) =
      Orientation.reindex ℝ V (finCongr hV) (complexOrientation V) := by
  subst hm hn
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, he, he'⟩ := hfg.splitSurjectiveEquiv hf ⟨s, hs⟩
  rw [Orientation.ofExact_eq_map_prod (f := f.restrictScalars ℝ) (g := g.restrictScalars ℝ)
    hf hfg hg (LinearEquiv.refl ℝ E) (e.symm.restrictScalars ℝ)
    (fun x ↦ (LinearMap.congr_fun he x).symm)
    (fun z ↦ (LinearMap.congr_fun he' (e.symm z)).trans
      (congrArg Prod.snd (e.apply_symm_apply z)))]
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply, Orientation.map_refl]
  rw [prod_complexOrientation, Orientation.map_reindex, LinearEquiv.map_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

variable [AddCommGroup C] [Module ℝ C] [Module.Finite ℝ C]

/-- The cokernel orientation of complex orientations is the complex orientation of the quotient,
read through any real isomorphism. -/
private theorem cokerOfExact_complexOrientation {f : E →ₗ[ℝ] V} {g : V →ₗ[ℝ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (fc : E →ₗ[ℂ] V) (hfc : ∀ x, f x = fc x) (i : (V ⧸ LinearMap.range fc) ≃ₗ[ℝ] C)
    (hi : ∀ v, i (Submodule.Quotient.mk v) = g v) {m n : ℕ} (hm : 2 * finrank ℂ E = m)
    (hV : 2 * finrank ℂ V = m + n) (hm' : finrank ℝ E = m) (hn' : finrank ℝ C = n)
    (hQ : 2 * finrank ℂ (V ⧸ LinearMap.range fc) = n) :
    Orientation.cokerOfExact hf hfg hg
        (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
        (Orientation.reindex ℝ V (finCongr hV) (complexOrientation V)) hm' hn' =
      Orientation.map (Fin n) i (Orientation.reindex ℝ (V ⧸ LinearMap.range fc) (finCongr hQ)
        (complexOrientation (V ⧸ LinearMap.range fc))) := by
  have hfc' : f = fc.restrictScalars ℝ := LinearMap.ext hfc
  subst hfc'
  have hex : Function.Exact fc (LinearMap.range fc).mkQ :=
    LinearMap.exact_iff.2 (Submodule.ker_mkQ _)
  have h := ofExact_complexOrientation (f := fc) (g := (LinearMap.range fc).mkQ) hf hex
    (Submodule.mkQ_surjective _) hm hQ hV
  have h' := Orientation.map_ofExact (f := fc.restrictScalars ℝ)
    (g := (LinearMap.range fc).mkQ.restrictScalars ℝ) hf hex
    (Submodule.mkQ_surjective _) hf hfg hg (LinearEquiv.refl ℝ E) (LinearEquiv.refl ℝ V) i
    (fun _ ↦ rfl) (fun v ↦ hi v)
    (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
    (Orientation.reindex ℝ (V ⧸ LinearMap.range fc) (finCongr hQ)
      (complexOrientation (V ⧸ LinearMap.range fc)))
    (finrank_real_eq_two_mul_finrank_complex.trans hm)
    (finrank_real_eq_two_mul_finrank_complex.trans hQ)
  simp only [Orientation.map_refl, Equiv.refl_apply] at h'
  rw [Orientation.cokerOfExact_eq_iff]
  exact h'.symm.trans h

variable
  [AddCommGroup E'] [Module ℂ E'] [Module ℝ E'] [IsScalarTower ℝ ℂ E'] [FiniteDimensional ℂ E']
  [Module.Finite ℝ E']
  [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V'] [FiniteDimensional ℂ V']
  [Module.Finite ℝ V'] [AddCommGroup C'] [Module ℝ C'] [Module.Finite ℝ C']

/-- **Cokernel orientations under a complex linear map.** Let `0 → E → V → C → 0` and
`0 → E' → V' → C' → 0` be real short exact sequences whose first maps are complex linear, and let
`F : V → V'` be complex linear and induce a real isomorphism `ψ : C ≃ C'`. Then `ψ` carries the
orientation of `C` induced by the complex orientations of `E` and `V` to that of `C'` induced by
the complex orientations of `E'` and `V'`. -/
theorem map_cokerOfExact_complexOrientation {f : E →ₗ[ℝ] V} {g : V →ₗ[ℝ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (fc : E →ₗ[ℂ] V) (hfc : ∀ x, f x = fc x)
    {f' : E' →ₗ[ℝ] V'} {g' : V' →ₗ[ℝ] C'}
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (fc' : E' →ₗ[ℂ] V') (hfc' : ∀ x, f' x = fc' x)
    (F : V →ₗ[ℂ] V') (ψ : C ≃ₗ[ℝ] C') (hψ : ∀ v, ψ (g v) = g' (F v)) {m m' n : ℕ}
    (hm : 2 * finrank ℂ E = m) (hV : 2 * finrank ℂ V = m + n) (hE : finrank ℝ E = m)
    (hC : finrank ℝ C = n)
    (hm' : 2 * finrank ℂ E' = m') (hV' : 2 * finrank ℂ V' = m' + n) (hE' : finrank ℝ E' = m')
    (hC' : finrank ℝ C' = n) :
    Orientation.map (Fin n) ψ (Orientation.cokerOfExact hf hfg hg
        (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
        (Orientation.reindex ℝ V (finCongr hV) (complexOrientation V)) hE hC) =
      Orientation.cokerOfExact hf' hfg' hg'
        (Orientation.reindex ℝ E' (finCongr hm') (complexOrientation E'))
        (Orientation.reindex ℝ V' (finCongr hV') (complexOrientation V')) hE' hC' := by
  have hS (v : V) : v ∈ LinearMap.range fc ↔ g v = 0 := by
    rw [hfg v]
    exact exists_congr fun x ↦ by rw [hfc x]
  have hS' (v : V') : v ∈ LinearMap.range fc' ↔ g' v = 0 := by
    rw [hfg' v]
    exact exists_congr fun x ↦ by rw [hfc' x]
  obtain ⟨i, hi⟩ := exists_quotient_equiv _ g hg hS
  obtain ⟨i', hi'⟩ := exists_quotient_equiv _ g' hg' hS'
  have hF : LinearMap.range fc ≤ (LinearMap.range fc').comap F := fun v hv ↦ by
    rw [Submodule.mem_comap, hS', ← hψ, (hS v).1 hv, map_zero]
  have hcomp (q : V ⧸ LinearMap.range fc) :
      i' ((LinearMap.range fc).mapQ (LinearMap.range fc') F hF q) = ψ (i q) := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mapQ_apply, hi', hi, hψ]
  have hbij : Function.Bijective
      ((LinearMap.range fc).mapQ (LinearMap.range fc') F hF) := by
    have h : Function.Bijective
        (i' ∘ (LinearMap.range fc).mapQ (LinearMap.range fc') F hF) := by
      rw [show (i' ∘ (LinearMap.range fc).mapQ (LinearMap.range fc') F hF) = ψ ∘ i from
        funext hcomp]
      exact ψ.bijective.comp i.bijective
    exact (i'.bijective.of_comp_iff' _).1 h
  let G := LinearEquiv.ofBijective _ hbij
  have hQ : 2 * finrank ℂ (V ⧸ LinearMap.range fc) = n := by
    rw [← hC, ← i.finrank_eq, finrank_real_eq_two_mul_finrank_complex]
  have hQ' : 2 * finrank ℂ (V' ⧸ LinearMap.range fc') = n := by
    rw [← hC', ← i'.finrank_eq, finrank_real_eq_two_mul_finrank_complex]
  rw [cokerOfExact_complexOrientation hf hfg hg fc hfc i hi hm hV hE hC hQ,
    cokerOfExact_complexOrientation hf' hfg' hg' fc' hfc' i' hi' hm' hV' hE' hC' hQ',
    ← Orientation.map_trans]
  have he : i.trans ψ = (G.restrictScalars ℝ).trans i' :=
    LinearEquiv.ext fun q ↦ (hcomp q).symm
  rw [he, Orientation.map_trans, Orientation.map_reindex, LinearEquiv.map_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

/-- **Cokernel orientations and complex linear surjections.** Let `0 → E → V → C → 0` be a real
short exact sequence whose first map is complex linear, and let a complex linear map `F : V → W`
induce a real isomorphism `ψ : C ≃ W`. Then `ψ` carries the orientation of `C` induced by the
complex orientations of `E` and `V` to the complex orientation of `W`. -/
theorem map_cokerOfExact_complexOrientation_of_surjective {f : E →ₗ[ℝ] V} {g : V →ₗ[ℝ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (fc : E →ₗ[ℂ] V) (hfc : ∀ x, f x = fc x)
    (F : V →ₗ[ℂ] V') (ψ : C ≃ₗ[ℝ] V') (hψ : ∀ v, ψ (g v) = F v) {m n : ℕ}
    (hm : 2 * finrank ℂ E = m) (hV : 2 * finrank ℂ V = m + n) (hE : finrank ℝ E = m)
    (hC : finrank ℝ C = n) (hW : 2 * finrank ℂ V' = n) :
    Orientation.map (Fin n) ψ (Orientation.cokerOfExact hf hfg hg
        (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
        (Orientation.reindex ℝ V (finCongr hV) (complexOrientation V)) hE hC) =
      Orientation.reindex ℝ V' (finCongr hW) (complexOrientation V') := by
  have hS (v : V) : v ∈ LinearMap.range fc ↔ g v = 0 := by
    rw [hfg v]
    exact exists_congr fun x ↦ by rw [hfc x]
  obtain ⟨i, hi⟩ := exists_quotient_equiv _ g hg hS
  have hF : LinearMap.range fc ≤ LinearMap.ker F := fun v hv ↦ by
    rw [LinearMap.mem_ker, ← hψ, (hS v).1 hv, map_zero]
  have hcomp (q : V ⧸ LinearMap.range fc) : (LinearMap.range fc).liftQ F hF q = ψ (i q) := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.liftQ_apply, hi, hψ]
  have hbij : Function.Bijective ((LinearMap.range fc).liftQ F hF) := by
    rw [show ⇑((LinearMap.range fc).liftQ F hF) = ψ ∘ i from funext hcomp]
    exact ψ.bijective.comp i.bijective
  let G := LinearEquiv.ofBijective _ hbij
  have hQ : 2 * finrank ℂ (V ⧸ LinearMap.range fc) = n := by
    rw [← hC, ← i.finrank_eq, finrank_real_eq_two_mul_finrank_complex]
  rw [cokerOfExact_complexOrientation hf hfg hg fc hfc i hi hm hV hE hC hQ,
    ← Orientation.map_trans]
  have he : i.trans ψ = G.restrictScalars ℝ := LinearEquiv.ext fun q ↦ (hcomp q).symm
  rw [he, Orientation.map_reindex, LinearEquiv.map_complexOrientation,
    Orientation.reindex_finCongr_reindex_finCongr]

end Orientation

end HodgeAtoms
