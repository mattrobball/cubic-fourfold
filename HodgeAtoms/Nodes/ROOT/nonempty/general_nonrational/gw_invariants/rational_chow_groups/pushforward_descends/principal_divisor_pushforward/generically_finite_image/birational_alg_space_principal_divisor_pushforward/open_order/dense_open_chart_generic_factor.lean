module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism `f : T ⟶ U` of schemes whose every point is sent to a point of `U` specializing
to `x` factors through the canonical morphism `Spec(O_{U,x}) ⟶ U`. -/
@[blueprint "dense_open_chart_generic_factor"]
theorem denseOpenChartGenericFactor {U : Scheme.{u}} (T : Scheme.{u}) (x : U)
    (f : T ⟶ U) (hf : ∀ t : T, f t ⤳ x) :
    ∃ (g : T ⟶ Spec (U.presheaf.stalk x)), f = g ≫ U.fromSpecStalk x := by
  obtain ⟨_, ⟨V : U.Opens, hV, rfl⟩, hxV, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let x' : V := ⟨x, hxV⟩
  have htop : (⊤ : T.Opens) ≤ f ⁻¹ᵁ V := fun t _ => (hf t).mem_open V.is_open' hxV
  let φ : Γ(U, V) ⟶ Γ(T, ⊤) := f.appLE V ⊤ htop
  let _ := TopCat.Presheaf.algebra_section_stalk U.presheaf x'
  have hloc := hV.isLocalization_stalk x'
  have hunit : ∀ s : (hV.primeIdealOf x').asIdeal.primeCompl, IsUnit (φ.hom s) := by
    rintro ⟨s, hs⟩
    have hx_basic : x ∈ U.basicOpen s :=
      (hV.mem_basicOpen_iff_notMem_primeIdealOf x' s).mpr hs
    have hbasic_top : T.basicOpen (φ s) = ⊤ := by
      rw [eq_top_iff]
      intro t _
      have hft : f t ∈ U.basicOpen s := (hf t).mem_open (U.basicOpen s).is_open' hx_basic
      have hgerm : IsUnit (U.presheaf.germ V (f t) (htop trivial) s) :=
        (U.mem_basicOpen' s ⟨f t, htop trivial⟩).mp hft
      rw [T.mem_basicOpen_top (φ s) t]
      have h1 : f.app V ≫ T.presheaf.germ (f ⁻¹ᵁ V) t (htop trivial) =
          U.presheaf.germ V (f t) (htop trivial) ≫ f.stalkMap t :=
        (Scheme.Hom.germ_stalkMap f V t (htop trivial)).symm
      have h2 : φ ≫ T.presheaf.germ ⊤ t trivial =
          U.presheaf.germ V (f t) (htop trivial) ≫ f.stalkMap t := by
        dsimp only [φ, Scheme.Hom.appLE]
        rw [Category.assoc, T.presheaf.germ_res (homOfLE htop) t trivial]
        exact h1
      have heq := ConcreteCategory.congr_hom h2 s
      change T.presheaf.germ ⊤ t trivial (φ s) =
        f.stalkMap t (U.presheaf.germ V (f t) (htop trivial) s) at heq
      rw [heq]
      exact hgerm.map (f.stalkMap t).hom
    have hres : IsUnit (T.presheaf.map (eqToHom hbasic_top).op (φ s)) :=
      RingedSpace.isUnit_res_basicOpen T.toRingedSpace (φ s)
    have hcast : ∀ {W : T.Opens} (hW : W = ⊤) (r : Γ(T, ⊤)),
        IsUnit (T.presheaf.map (eqToHom hW).op r) → IsUnit r := by
      rintro W rfl r hr
      simpa using hr
    exact hcast hbasic_top (φ s) hres
  let ψ : U.presheaf.stalk x ⟶ Γ(T, ⊤) :=
    CommRingCat.ofHom (IsLocalization.lift (S := U.presheaf.stalk (x' : U))
      (M := (hV.primeIdealOf x').asIdeal.primeCompl) (g := φ.hom) hunit)
  have hgerm_ψ : U.presheaf.germ V x hxV ≫ ψ = φ := by
    ext s
    have h := IsLocalization.lift_eq (S := U.presheaf.stalk (x' : U))
      (M := (hV.primeIdealOf x').asIdeal.primeCompl) (g := φ.hom) hunit s
    rw [TopCat.Presheaf.stalk_open_algebraMap] at h
    exact h
  refine ⟨T.topIso.inv ≫ (⊤ : T.Opens).toSpecΓ ≫ Spec.map ψ, ?_⟩
  symm
  rw [← hV.fromSpecStalk_eq_fromSpecStalk hxV]
  dsimp only [IsAffineOpen.fromSpecStalk]
  rw [Category.assoc, Category.assoc, ← Spec.map_comp_assoc, hgerm_ψ]
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc f V ⊤ htop]
  have hV_spec : V.toSpecΓ ≫ hV.fromSpec = V.ι := by
    have : IsAffine V := hV
    dsimp only [IsAffineOpen.fromSpec]
    rw [← IsAffineOpen.isoSpec_hom hV, Iso.hom_inv_id_assoc]
  rw [hV_spec, Scheme.Hom.resLE_comp_ι]
  simp

end HodgeAtoms.Stack
