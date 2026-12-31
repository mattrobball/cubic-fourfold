module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.ideal_generators
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

/-- The ring map from the base ring to the functions on an open of a scheme over it. -/
local notation "κ(" p ", " W ")" =>
  RingHom.comp (CommRingCat.Hom.hom (Scheme.Hom.appLE p ⊤ W (le_preimage_top p W)))
    (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of _))))

variable {A : Type u} [CommRing A]

/-- **The coordinate of a curve with three disjoint sections.** Let `π : C ⟶ T` be separated with
three pairwise disjoint sections `x0, x1, xi`, and suppose that the ideal sheaves of `x0` and
`xi` are isomorphic. Then there is a morphism `C ⟶ ℙ¹_A` under which the points `0` and `∞` pull
back to `x0` and `xi`, and which takes `x1` to `1`. -/
theorem exists_hom_projectiveLine_of_iso {C T : Scheme.{u}} (π : C ⟶ T) (q : T ⟶ Spec (.of A))
    (x0 x1 xi : T ⟶ C) [IsClosedImmersion x0] [IsClosedImmersion xi]
    (h0 : x0 ≫ π = 𝟙 T) (h1 : x1 ≫ π = 𝟙 T) (hi : xi ≫ π = 𝟙 T)
    (h0i : Disjoint (Set.range x0) (Set.range xi)) (h10 : Disjoint (Set.range x1) (Set.range x0))
    (h1i : Disjoint (Set.range x1) (Set.range xi)) (e : x0.ker.sheaf ≅ xi.ker.sheaf) :
    ∃ g : C ⟶ projectiveLine A, g ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q ∧
      IsPullback x0 q g (polynomialPoint A (RingHom.id A) 0 0) ∧
      IsPullback xi q g (infinitySection A) ∧
      x1 ≫ g = q ≫ polynomialPoint A (RingHom.id A) 0 1 := by
  have mem0 (z : C) : z ∈ x0.ker.support.compl ↔ z ∉ Set.range x0 := by
    change z ∉ (x0.ker.support : Set C) ↔ _
    rw [x0.support_ker, x0.isClosedEmbedding.isClosed_range.closure_eq]
  have memi (z : C) : z ∈ xi.ker.support.compl ↔ z ∉ Set.range xi := by
    change z ∉ (xi.ker.support : Set C) ↔ _
    rw [xi.support_ker, xi.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨t, ht, w, hw, htw, hgt, hgw⟩ := exists_inverse_generators e
  generalize hVdef : xi.ker.support.compl = V at *
  generalize hWdef : x0.ker.support.compl = W at *
  have hcov : V ⊔ W = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    by_cases hz : z ∈ Set.range xi
    · exact Or.inr ((mem0 z).2 fun h => Set.disjoint_left.1 h0i h hz)
    · exact Or.inl ((memi z).2 hz)
  have h1V : ⊤ ≤ x1 ⁻¹ᵁ V := fun z _ => (memi _).2 (Set.disjoint_left.1 h1i ⟨z, rfl⟩)
  have h1W : ⊤ ≤ x1 ⁻¹ᵁ W := fun z _ => (mem0 _).2 (Set.disjoint_left.1 h10 ⟨z, rfl⟩)
  have h0V : ⊤ ≤ x0 ⁻¹ᵁ V := fun z _ => (memi _).2 (Set.disjoint_left.1 h0i ⟨z, rfl⟩)
  have hiW : ⊤ ≤ xi ⁻¹ᵁ W := fun z _ => (mem0 _).2 (Set.disjoint_right.1 h0i ⟨z, rfl⟩)
  -- normalize at the third section
  let a : Γ(T, ⊤) := x1.appLE V ⊤ h1V t
  let b : Γ(T, ⊤) := x1.appLE W ⊤ h1W w
  have hab : a * b = 1 := by
    have hVW : ⊤ ≤ x1 ⁻¹ᵁ (V ⊓ W) := fun z hz => ⟨h1V hz, h1W hz⟩
    have := congrArg (x1.appLE (V ⊓ W) ⊤ hVW) htw
    rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.map_appLE] at this
    exact this
  let c (U : C.Opens) : Γ(T, ⊤) →+* Γ(C, U) := (π.appLE ⊤ U (le_preimage_top π U)).hom
  have hcres {U U' : C.Opens} (h : U ≤ U') (r : Γ(T, ⊤)) :
      C.presheaf.map (homOfLE h).op (c U' r) = c U r := by
    change C.presheaf.map (homOfLE h).op (π.appLE ⊤ U' (le_preimage_top π U') r) = π.appLE ⊤ U (le_preimage_top π U) r
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hcx {U : C.Opens} (h : ⊤ ≤ x1 ⁻¹ᵁ U) (r : Γ(T, ⊤)) : x1.appLE U ⊤ h (c U r) = r := by
    change x1.appLE U ⊤ h (π.appLE ⊤ U (le_preimage_top π U) r) = r
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    simp only [h1]
    have e1 : (𝟙 T : T ⟶ T).appLE ⊤ ⊤ (le_preimage_top _ _) = 𝟙 _ :=
      (Scheme.Hom.app_eq_appLE (𝟙 T)).symm.trans Scheme.Hom.id_appTop
    exact congrArg (fun f : Γ(T, ⊤) ⟶ Γ(T, ⊤) => f r) e1
  have hunit (U : C.Opens) : c U b * c U a = 1 := by rw [← map_mul, mul_comm, hab, map_one]
  have hunit' (U : C.Opens) : c U a * c U b = 1 := by rw [← map_mul, hab, map_one]
  obtain ⟨g, hgV, hgW, hgp⟩ := exists_hom_projectiveLine (π ≫ q) V W hcov (c V b * t)
    (c W a * w) (by
      rw [map_mul, map_mul, hcres, hcres, mul_mul_mul_comm, hunit, htw, one_mul])
  have hsec {i : Fin 2} {U : C.Opens} {f : Γ(C, U)}
      (hg : U.ι ≫ g = U.toSpecΓ ≫ polynomialPoint A κ(π ≫ q, U) i f) (x : T ⟶ C)
      (hx : x ≫ π = 𝟙 T) (hU : ⊤ ≤ x ⁻¹ᵁ U) (r : A) (hr : x.appLE U ⊤ hU f = κ(q, ⊤) r) :
      x ≫ g = q ≫ polynomialPoint A (RingHom.id A) i r := by
    have : IsIso (⊤ : T.Opens).ι := inferInstanceAs (IsIso T.topIso.hom)
    have hq : x ≫ π ≫ q = q := by rw [← Category.assoc, hx, Category.id_comp]
    rw [← cancel_epi (⊤ : T.Opens).ι, chartMap_const, ← hr]
    have e := resLE_chartMap (π ≫ q) x U ⊤ hU i f
    rw [← hg, Scheme.Hom.resLE_comp_ι_assoc] at e
    rw [e]
    simp only [hq]
  have hx1 : x1 ≫ g = q ≫ polynomialPoint A (RingHom.id A) 0 1 :=
    hsec hgV x1 h1 h1V 1 (by
      rw [map_mul, hcx, map_one]
      exact (mul_comm _ _).trans hab)
  have kill {x : T ⟶ C} [IsClosedImmersion x] {U : C.Opens} (hU : ⊤ ≤ x ⁻¹ᵁ U) {f : Γ(C, U)}
      (hf : f ∈ x.ker.sections U) : x.appLE U ⊤ hU f = 0 := by
    rw [x.mem_ker_sections_iff] at hf
    have := congrArg (T.presheaf.map (homOfLE hU).op) hf
    rw [map_zero, ← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] at this
    exact this
  have hx0 : x0 ≫ g = q ≫ polynomialPoint A (RingHom.id A) 0 0 :=
    hsec hgV x0 h0 h0V 0 (by rw [map_mul, kill h0V ht, mul_zero, map_zero])
  have hxi : xi ≫ g = q ≫ polynomialPoint A (RingHom.id A) 1 0 :=
    hsec hgW xi hi hiW 0 (by rw [map_mul, kill hiW hw, mul_zero, map_zero])
  refine ⟨g, hgp, ?_, ?_, hx1⟩
  · refine isPullback_origin_of_chart g x0 q (π ≫ q) 0 V (c V b * t) hgV hgp hx0 ?_ ?_
    · intro z hz
      refine (memi z).2 ?_
      rintro ⟨y, rfl⟩
      rw [← Scheme.Hom.comp_apply, hxi, Scheme.Hom.comp_apply,
        polynomialPoint_mem_range_polynomialChartι_iff_of_ne A _ (by decide)] at hz
      exact hz (Ideal.zero_mem _)
    · intro U h s hs
      obtain ⟨r, hr⟩ := hgt U h s hs
      refine ⟨r * c U a, ?_⟩
      rw [map_mul, hcres, mul_assoc r, ← mul_assoc (c U a), hunit', one_mul]
      exact hr
  · rw [← polynomialPoint_zero]
    refine isPullback_origin_of_chart g xi q (π ≫ q) 1 W (c W a * w) hgW hgp hxi ?_ ?_
    · intro z hz
      refine (mem0 z).2 ?_
      rintro ⟨y, rfl⟩
      rw [← Scheme.Hom.comp_apply, hx0, Scheme.Hom.comp_apply,
        polynomialPoint_mem_range_polynomialChartι_iff_of_ne A _ (by decide)] at hz
      exact hz (Ideal.zero_mem _)
    · intro U h s hs
      obtain ⟨r, hr⟩ := hgw U h s hs
      refine ⟨r * c U b, ?_⟩
      rw [map_mul, hcres, mul_assoc r, ← mul_assoc (c U b), hunit, one_mul]
      exact hr
end HodgeAtoms
