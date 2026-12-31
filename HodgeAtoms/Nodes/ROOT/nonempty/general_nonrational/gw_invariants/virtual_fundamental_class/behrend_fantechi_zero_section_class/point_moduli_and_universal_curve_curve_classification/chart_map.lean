module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Morphisms.Separated
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

/-- Every open is contained in the preimage of the whole target. -/
theorem le_preimage_top {Z Y : Scheme.{u}} (p : Z ⟶ Y) (W : Z.Opens) : W ≤ p ⁻¹ᵁ ⊤ :=
  le_top

/-- The ring map from the base ring to the functions on an open of a scheme over it. -/
local notation "κ(" p ", " W ")" =>
  RingHom.comp (CommRingCat.Hom.hom (Scheme.Hom.appLE p ⊤ W (le_preimage_top p W)))
    (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of _))))

variable {A : Type u} [CommRing A] {Z Z' : Scheme.{u}}

theorem toSpecΓ_specMap_coeff (p : Z ⟶ Spec (.of A)) (W : Z.Opens) :
    W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom κ(p, W)) = W.ι ≫ p := by
  have e : CommRingCat.ofHom κ(p, W) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appLE ⊤ W (le_preimage_top p W) := rfl
  rw [e, Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Scheme.Opens.toSpecΓ_top,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id, Scheme.Hom.resLE_comp_ι]

theorem coeff_comp (p : Z ⟶ Spec (.of A)) (a : Z' ⟶ Z) (W : Z.Opens) (W' : Z'.Opens)
    (h : W' ≤ a ⁻¹ᵁ W) : (a.appLE W W' h).hom.comp κ(p, W) = κ(a ≫ p, W') := by
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]

theorem coeff_res (p : Z ⟶ Spec (.of A)) {U W : Z.Opens} (h : U ≤ W) :
    (Z.presheaf.map (homOfLE h).op).hom.comp κ(p, W) = κ(p, U) := by
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]

/-- The morphism into a chart of the projective line given by a function lies over the base. -/
theorem chartMap_over (p : Z ⟶ Spec (.of A)) (W : Z.Opens) (i : Fin 2) (f : Γ(Z, W)) :
    (W.toSpecΓ ≫ polynomialPoint A κ(p, W) i f) ≫ (projectiveLine A ↘ Spec (.of A)) =
      W.ι ≫ p := by
  rw [Category.assoc, polynomialPoint_over, toSpecΓ_specMap_coeff]

theorem resLE_chartMap (p : Z ⟶ Spec (.of A)) (a : Z' ⟶ Z) (W : Z.Opens) (W' : Z'.Opens)
    (h : W' ≤ a ⁻¹ᵁ W) (i : Fin 2) (f : Γ(Z, W)) :
    a.resLE W W' h ≫ W.toSpecΓ ≫ polynomialPoint A κ(p, W) i f =
      W'.toSpecΓ ≫ polynomialPoint A κ(a ≫ p, W') i (a.appLE W W' h f) := by
  rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← coeff_comp p a W W' h]
  exact congrArg _ (SpecMap_polynomialPoint A κ(p, W) (a.appLE W W' h).hom i f)

theorem homOfLE_chartMap (p : Z ⟶ Spec (.of A)) {U W : Z.Opens} (h : U ≤ W) (i : Fin 2)
    (f : Γ(Z, W)) :
    Z.homOfLE h ≫ W.toSpecΓ ≫ polynomialPoint A κ(p, W) i f =
      U.toSpecΓ ≫ polynomialPoint A κ(p, U) i (Z.presheaf.map (homOfLE h).op f) := by
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, ← coeff_res p h]
  exact congrArg _ (SpecMap_polynomialPoint A κ(p, W) (Z.presheaf.map (homOfLE h).op).hom i f)

theorem chartMap_const (p : Z ⟶ Spec (.of A)) (W : Z.Opens) (i : Fin 2) (r : A) :
    W.ι ≫ p ≫ polynomialPoint A (RingHom.id A) i r =
      W.toSpecΓ ≫ polynomialPoint A κ(p, W) i (κ(p, W) r) := by
  rw [← Category.assoc, ← toSpecΓ_specMap_coeff, Category.assoc, SpecMap_polynomialPoint,
    RingHom.comp_id]

theorem toSpecΓ_specMap_injective {R : Type u} [CommRing R] (W : Z.Opens)
    {φ ψ : CommRingCat.of R ⟶ Γ(Z, W)}
    (h : W.toSpecΓ ≫ Spec.map φ = W.toSpecΓ ≫ Spec.map ψ) : φ = ψ := by
  have e := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    ← Category.assoc, ← Category.assoc, cancel_mono,
    Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality, cancel_epi] at e
  exact e

theorem chartMap_injective (p : Z ⟶ Spec (.of A)) (W : Z.Opens) (i : Fin 2) {f g : Γ(Z, W)}
    (h : W.toSpecΓ ≫ polynomialPoint A κ(p, W) i f =
      W.toSpecΓ ≫ polynomialPoint A κ(p, W) i g) : f = g := by
  rw [polynomialPoint_def, polynomialPoint_def, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h
  have e := congrArg (fun m => (CommRingCat.Hom.hom m) (X : A[X])) (toSpecΓ_specMap_injective W h)
  simpa using e

/-- Two morphisms on two open subschemes covering a scheme that agree on the intersection glue. -/
theorem exists_hom_of_two_opens {Y : Scheme.{u}} (U V : Z.Opens) (h : U ⊔ V = ⊤)
    (f : U.toScheme ⟶ Y) (g : V.toScheme ⟶ Y)
    (hfg : Z.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f = Z.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ g) :
    ∃ k : Z ⟶ Y, U.ι ≫ k = f ∧ V.ι ≫ k = g := by
  let W : Bool → Z.Opens := fun b => cond b U V
  have hW : TopologicalSpace.IsOpenCover W := by
    change ⨆ b, W b = ⊤
    rw [iSup_bool_eq]; exact h
  let F : ∀ b : Bool, (W b).toScheme ⟶ Y := fun b => match b with
    | true => f
    | false => g
  have hl : pullback.fst U.ι V.ι ≫ f = pullback.snd U.ι V.ι ≫ g := by
    rw [← cancel_epi (isPullback_opens_inf U V).isoPullback.hom]
    simpa using hfg
  have hr : pullback.fst V.ι U.ι ≫ g = pullback.snd V.ι U.ι ≫ f := by
    rw [← cancel_epi (pullbackSymmetry U.ι V.ι).hom]
    simpa using hl.symm
  have hd (W' : Z.Opens) (k : W'.toScheme ⟶ Y) :
      pullback.fst W'.ι W'.ι ≫ k = pullback.snd W'.ι W'.ι ≫ k := by
    rw [show pullback.fst W'.ι W'.ι = pullback.snd W'.ι W'.ι from
      (cancel_mono W'.ι).1 pullback.condition]
  have hF : ∀ x y, pullback.fst ((Z.openCoverOfIsOpenCover W hW).f x)
      ((Z.openCoverOfIsOpenCover W hW).f y) ≫ F x = pullback.snd _ _ ≫ F y := by
    rintro (_ | _) (_ | _)
    · exact hd V g
    · exact hr
    · exact hl
    · exact hd U f
  exact ⟨(Z.openCoverOfIsOpenCover W hW).glueMorphisms F hF,
    Scheme.Cover.ι_glueMorphisms (Z.openCoverOfIsOpenCover W hW) F hF true,
    Scheme.Cover.ι_glueMorphisms (Z.openCoverOfIsOpenCover W hW) F hF false⟩

/-- Functions on two opens covering a scheme that are inverse to each other on the intersection
define a morphism to the projective line. -/
theorem exists_hom_projectiveLine (p : Z ⟶ Spec (.of A)) (V W : Z.Opens) (h : V ⊔ W = ⊤)
    (t : Γ(Z, V)) (w : Γ(Z, W))
    (htw : Z.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op t *
      Z.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op w = 1) :
    ∃ g : Z ⟶ projectiveLine A, V.ι ≫ g = V.toSpecΓ ≫ polynomialPoint A κ(p, V) 0 t ∧
      W.ι ≫ g = W.toSpecΓ ≫ polynomialPoint A κ(p, W) 1 w ∧
      g ≫ (projectiveLine A ↘ Spec (.of A)) = p := by
  obtain ⟨g, hV, hW⟩ := exists_hom_of_two_opens V W h
    (V.toSpecΓ ≫ polynomialPoint A κ(p, V) 0 t) (W.toSpecΓ ≫ polynomialPoint A κ(p, W) 1 w) (by
      rw [homOfLE_chartMap, homOfLE_chartMap]
      exact congrArg _ (polynomialPoint_rev_of_mul_eq_one A _ 0 htw))
  refine ⟨g, hV, hW, Scheme.hom_ext_of_forall _ _ fun x => ?_⟩
  have hx : x ∈ V ⊔ W := h ▸ trivial
  rcases hx with hx | hx
  · exact ⟨V, hx, by rw [← Category.assoc, hV, chartMap_over]⟩
  · exact ⟨W, hx, by rw [← Category.assoc, hW, chartMap_over]⟩

/-- Let `g : Z ⟶ ℙ¹_A` be given over the preimage `V` of the `i`-th chart by the function `t`, and
let `x : T ⟶ Z` be a closed immersion whose ideal is generated over `V` by `t`. Then `x` is the
pullback along `g` of the origin of the `i`-th chart. -/
theorem isPullback_origin_of_chart {T : Scheme.{u}} (g : Z ⟶ projectiveLine A)
    (x : T ⟶ Z) [IsClosedImmersion x] (q : T ⟶ Spec (.of A)) (p : Z ⟶ Spec (.of A)) (i : Fin 2)
    (V : Z.Opens) (t : Γ(Z, V))
    (hg : V.ι ≫ g = V.toSpecΓ ≫ polynomialPoint A κ(p, V) i t)
    (hgp : g ≫ (projectiveLine A ↘ Spec (.of A)) = p)
    (hx : x ≫ g = q ≫ polynomialPoint A (RingHom.id A) i 0)
    (hV : ∀ z, g z ∈ Set.range (polynomialChartι A i) → z ∈ V)
    (hgen : ∀ (U : Z.Opens) (h : U ≤ V), ∀ s ∈ x.ker.sections U,
      ∃ r, s = r * Z.presheaf.map (homOfLE h).op t) :
    IsPullback x q g (polynomialPoint A (RingHom.id A) i 0) := by
  have hs : polynomialPoint A (RingHom.id A) i 0 ≫ (projectiveLine A ↘ Spec (.of A)) = 𝟙 _ := by
    rw [polynomialPoint_over]; exact Spec.map_id _
  have : IsClosedImmersion (polynomialPoint A (RingHom.id A) i 0) :=
    (polynomialPoint A (RingHom.id A) i 0).isClosedImmersion_of_comp_eq_id hs
  let a := pullback.fst g (polynomialPoint A (RingHom.id A) i 0)
  let b := pullback.snd g (polynomialPoint A (RingHom.id A) i 0)
  have hab : a ≫ g = b ≫ polynomialPoint A (RingHom.id A) i 0 := pullback.condition
  have hp : a ≫ p = b := by
    rw [← hgp, ← Category.assoc, hab, Category.assoc, hs, Category.comp_id]
  have hr : ⊤ ≤ a ⁻¹ᵁ V := by
    intro z _
    refine hV _ ?_
    have e : g (a z) = polynomialPoint A (RingHom.id A) i 0 (b z) := by
      rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply]
    rw [e]
    exact polynomialPoint_mem_range_polynomialChartι A _ i 0 _
  have ht : a.appLE V ⊤ hr t = 0 := by
    refine chartMap_injective (a ≫ p) ⊤ i ?_
    rw [← resLE_chartMap, ← hg, Scheme.Hom.resLE_comp_ι_assoc, hab, ← hp, chartMap_const,
      map_zero]
  have hker : x.ker ≤ a.ker := by
    intro U s hs
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    rw [← Scheme.IdealSheafData.sections_eq_ideal] at hs
    obtain ⟨r, hr'⟩ := hgen (U.1 ⊓ V) inf_le_right _
      (x.ker.map_mem_sections (homOfLE (inf_le_left : U.1 ⊓ V ≤ U.1)) hs)
    have hU : a ⁻¹ᵁ U.1 ≤ a ⁻¹ᵁ (U.1 ⊓ V) := fun z hz => ⟨hz, hr trivial⟩
    have e1 : a.app U.1 s = a.appLE (U.1 ⊓ V) (a ⁻¹ᵁ U.1) hU
        (Z.presheaf.map (homOfLE (inf_le_left : U.1 ⊓ V ≤ U.1)).op s) := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
    have e2 : a.appLE (U.1 ⊓ V) (a ⁻¹ᵁ U.1) hU
        (Z.presheaf.map (homOfLE (inf_le_right : U.1 ⊓ V ≤ V)).op t) = 0 := by
      have := congrArg ((pullback g (polynomialPoint A (RingHom.id A) i 0)).presheaf.map
        (homOfLE (le_top : a ⁻¹ᵁ U.1 ≤ ⊤)).op) ht
      rw [map_zero, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at this
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      exact this
    change a.app U.1 s = 0
    rw [e1, hr', map_mul, e2, mul_zero]
  let l := IsClosedImmersion.lift x a hker
  have hl : l ≫ x = a := IsClosedImmersion.lift_fac x a hker
  have hlq : l ≫ q = b := by
    calc l ≫ q = l ≫ (q ≫ polynomialPoint A (RingHom.id A) i 0) ≫
          (projectiveLine A ↘ Spec (.of A)) := by rw [Category.assoc, hs, Category.comp_id]
      _ = (l ≫ x) ≫ g ≫ (projectiveLine A ↘ Spec (.of A)) := by
          rw [← hx]; simp only [Category.assoc]
      _ = b := by rw [hl, hgp, hp]
  refine ⟨⟨hx⟩, ⟨PullbackCone.IsLimit.mk hx (fun s => pullback.lift s.fst s.snd s.condition ≫ l)
    (fun s => ?_) (fun s => ?_) (fun s m h1 _ => ?_)⟩⟩
  · rw [Category.assoc, hl]; exact pullback.lift_fst _ _ _
  · rw [Category.assoc, hlq]; exact pullback.lift_snd _ _ _
  · rw [← cancel_mono x, h1, Category.assoc, hl]; exact (pullback.lift_fst _ _ _).symm
end HodgeAtoms
