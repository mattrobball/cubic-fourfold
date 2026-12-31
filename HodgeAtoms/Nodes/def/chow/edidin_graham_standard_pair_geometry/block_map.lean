module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjCharts

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

variable {R κ : Type u} [CommRing R] {X : Scheme.{u}}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule κ R
local notation "𝔇" j => Proj.basicOpen (MvPolynomial.homogeneousSubmodule κ R) (MvPolynomial.X j)
local notation "𝔯" j:max k:max => Proj.awayToSection (MvPolynomial.homogeneousSubmodule κ R)
  (MvPolynomial.X j) (TauCeti.MvPolynomial.awayXRatio j k)

/-- `h : X ⟶ ℙ` is the morphism with homogeneous coordinates the functions `s`, over the
coefficients `c`. -/
structure IsBlockMap (c : R →+* Γ(X, ⊤)) (s : κ → Γ(X, ⊤))
    (h : X ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)) : Prop where
  coeff : h ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)
  preimage : ∀ j, h ⁻¹ᵁ (𝔇 j) = X.basicOpen (s j)
  ratio : ∀ j k,
    h.appLE (𝔇 j) (X.basicOpen (s j)) (preimage j).ge (𝔯 j k) *
        X.presheaf.map (homOfLE le_top).op (s j) =
      X.presheaf.map (homOfLE le_top).op (s k)

variable {c : R →+* Γ(X, ⊤)} {s s' : κ → Γ(X, ⊤)}
  {h h' : X ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)}

/-- The projective map of functions, taken as sections of the structure sheaf, has these
functions as homogeneous coordinates. -/
theorem isBlockMap_projectiveMap_unit (c : R →+* Γ(X, ⊤)) (L : InvertibleSheaf X)
    (hL : L.obj = _root_.SheafOfModules.unit X.ringCatSheaf) (s : κ → Γ(X, ⊤))
    (σ : κ → Γ(L.obj, ⊤)) (hσ : ∀ j, HEq (σ j) (s j))
    (hcover : ⨆ j, L.obj.nonvanishingLocus (σ j) = ⊤) :
    IsBlockMap c s (L.projectiveMap σ c hcover) := by
  obtain ⟨M, hM⟩ := L
  dsimp only at hL
  subst hL
  let L : InvertibleSheaf X := ⟨_root_.SheafOfModules.unit X.ringCatSheaf, hM⟩
  obtain rfl : σ = s := funext fun j => eq_of_heq (hσ j)
  have hloc : ∀ j, L.obj.nonvanishingLocus (σ j) = X.basicOpen (σ j) := fun j =>
    Scheme.Modules.nonvanishingLocus_unit (σ j)
  refine ⟨?_, fun j => ?_, fun j k => ?_⟩
  · exact L.projectiveMap_toSpecCoeff σ c hcover
  · exact (L.projectiveMap_preimage_basicOpen σ c hcover j).trans (hloc j)
  · have key : ∀ (V : X.Opens) (_ : V = L.obj.nonvanishingLocus (σ j))
        (hle : V ≤ L.projectiveMap σ c hcover ⁻¹ᵁ (𝔇 j)),
        (L.projectiveMap σ c hcover).appLE (𝔇 j) V hle (𝔯 j k) *
            X.presheaf.map (homOfLE le_top).op (σ j) =
          X.presheaf.map (homOfLE le_top).op (σ k) := by
      intro V hV hle
      subst hV
      have h1 := L.sectionRatio_smul σ j k
      rw [← L.projectiveMap_appLE_awayXRatio σ c hcover j k, L.sectionOnNonvanishing_def,
        L.sectionOnNonvanishing_def] at h1
      exact h1
    exact key _ (hloc j).symm _

/-- A morphism with given homogeneous coordinates exists when the coordinates have no common
zero. -/
theorem exists_isBlockMap (c : R →+* Γ(X, ⊤)) (s : κ → Γ(X, ⊤))
    (hs : ⨆ j, X.basicOpen (s j) = ⊤) :
    ∃ h : X ⟶ Proj 𝒜, IsBlockMap c s h := by
  let L : InvertibleSheaf X := ⟨_root_.SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  let σ : κ → Γ(L.obj, ⊤) := s
  have hloc : ∀ j, L.obj.nonvanishingLocus (σ j) = X.basicOpen (s j) := fun j =>
    Scheme.Modules.nonvanishingLocus_unit (s j)
  have hcover : ⨆ j, L.obj.nonvanishingLocus (σ j) = ⊤ := by simpa only [hloc] using hs
  exact ⟨L.projectiveMap σ c hcover,
    isBlockMap_projectiveMap_unit c L rfl s σ (fun _ => HEq.rfl) hcover⟩

/-- A morphism with given homogeneous coordinates is unique. -/
theorem IsBlockMap.unique (hs : ⨆ j, X.basicOpen (s j) = ⊤) (hh : IsBlockMap c s h)
    (hh' : IsBlockMap c s h') : h = h' := by
  refine h.ext_of_appLE_awayXRatio h' (hh.coeff.trans hh'.coeff.symm)
    (fun j => X.basicOpen (s j)) hs (fun j => (hh.preimage j).ge) (fun j => (hh'.preimage j).ge)
    fun j k => ?_
  have hu : IsUnit (X.presheaf.map (homOfLE le_top : X.basicOpen (s j) ⟶ ⊤).op (s j)) :=
    X.toRingedSpace.isUnit_res_basicOpen (s j)
  exact hu.mul_right_cancel ((hh.ratio j k).trans (hh'.ratio j k).symm)

/-- Homogeneous coordinates pull back along morphisms. -/
theorem IsBlockMap.comp {Y : Scheme.{u}} (hh : IsBlockMap c s h) (g : Y ⟶ X) :
    IsBlockMap (g.appTop.hom.comp c) (fun j => g.appTop (s j)) (g ≫ h) := by
  have hpre : ∀ j, (g ≫ h) ⁻¹ᵁ (𝔇 j) = Y.basicOpen (g.appTop (s j)) := fun j => by
    rw [Scheme.Hom.comp_preimage, hh.preimage, Scheme.preimage_basicOpen_top]
  refine ⟨?_, hpre, fun j k => ?_⟩
  · rw [Category.assoc, hh.coeff, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
    rfl
  · have e : Y.basicOpen (g.appTop (s j)) ≤ g ⁻¹ᵁ X.basicOpen (s j) :=
      (Scheme.preimage_basicOpen_top g (s j)).ge
    have res : ∀ x : Γ(X, ⊤),
        g.appLE (X.basicOpen (s j)) (Y.basicOpen (g.appTop (s j))) e
            (X.presheaf.map (homOfLE le_top).op x) =
          Y.presheaf.map (homOfLE le_top).op (g.appTop x) := fun x => by
      have h1 : X.presheaf.map (homOfLE (le_top : X.basicOpen (s j) ≤ ⊤)).op ≫
            g.appLE (X.basicOpen (s j)) (Y.basicOpen (g.appTop (s j))) e =
          g.appTop ≫ Y.presheaf.map (homOfLE le_top).op := by
        rw [Scheme.Hom.map_appLE]
        rfl
      exact ConcreteCategory.congr_hom h1 x
    have comp : (g ≫ h).appLE (𝔇 j) (Y.basicOpen (g.appTop (s j))) (hpre j).ge (𝔯 j k) =
        g.appLE (X.basicOpen (s j)) (Y.basicOpen (g.appTop (s j))) e
          (h.appLE (𝔇 j) (X.basicOpen (s j)) (hh.preimage j).ge (𝔯 j k)) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE g h (𝔇 j) (X.basicOpen (s j))
        (Y.basicOpen (g.appTop (s j))) (hh.preimage j).ge e) (𝔯 j k)).symm
    have key := congrArg (g.appLE (X.basicOpen (s j)) (Y.basicOpen (g.appTop (s j))) e)
      (hh.ratio j k)
    rw [map_mul, res, res, ← comp] at key
    exact key

/-- Rescaling the homogeneous coordinates by a unit does not change the morphism. -/
theorem IsBlockMap.smul (hh : IsBlockMap c s h) (l : Γ(X, ⊤)ˣ) :
    IsBlockMap c (fun j => l * s j) h := by
  have hD : ∀ j, X.basicOpen ((l : Γ(X, ⊤)) * s j) = X.basicOpen (s j) := fun j => by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ l.isUnit, top_inf_eq]
  refine ⟨hh.coeff, fun j => (hh.preimage j).trans (hD j).symm, fun j k => ?_⟩
  have key : ∀ (V : X.Opens) (_ : V = X.basicOpen (s j)) (hle : V ≤ h ⁻¹ᵁ (𝔇 j)),
      h.appLE (𝔇 j) V hle (𝔯 j k) * X.presheaf.map (homOfLE le_top).op ((l : Γ(X, ⊤)) * s j) =
        X.presheaf.map (homOfLE le_top).op ((l : Γ(X, ⊤)) * s k) := by
    intro V hV hle
    subst hV
    rw [map_mul, map_mul, mul_left_comm]
    exact congrArg _ (hh.ratio j k)
  exact key _ (hD j) _

/-- Two families of homogeneous coordinates for the same morphism differ by a unit. -/
theorem IsBlockMap.exists_unit (hs : ⨆ j, X.basicOpen (s j) = ⊤) (hh : IsBlockMap c s h)
    (hh' : IsBlockMap c s' h) : ∃ l : Γ(X, ⊤)ˣ, ∀ j, s' j = l * s j := by
  have hD : ∀ j, X.basicOpen (s j) = X.basicOpen (s' j) := fun j =>
    (hh.preimage j).symm.trans (hh'.preimage j)
  let res (V : X.Opens) : Γ(X, ⊤) →+* Γ(X, V) :=
    (X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom
  have hres : ∀ (U V : X.Opens) (e : V ≤ U) (x : Γ(X, ⊤)),
      X.presheaf.map (homOfLE e).op (res U x) = res V x := fun U V e x => by
    change (X.presheaf.map _ ≫ X.presheaf.map _) x = _
    rw [← X.presheaf.map_comp]
    rfl
  have hu : ∀ j, IsUnit (res (X.basicOpen (s j)) (s j)) := fun j =>
    X.toRingedSpace.isUnit_res_basicOpen (s j)
  have hu' : ∀ j, IsUnit (res (X.basicOpen (s j)) (s' j)) := fun j => by
    have h1 : IsUnit (res (X.basicOpen (s' j)) (s' j)) :=
      X.toRingedSpace.isUnit_res_basicOpen (s' j)
    have h2 := h1.map (X.presheaf.map (homOfLE (hD j).le).op).hom
    rwa [← hres (X.basicOpen (s' j)) (X.basicOpen (s j)) (hD j).le]
  have hrat : ∀ j k, ∃ r : Γ(X, X.basicOpen (s j)),
      r * res _ (s j) = res _ (s k) ∧ r * res _ (s' j) = res _ (s' k) := fun j k => by
    refine ⟨h.appLE (𝔇 j) (X.basicOpen (s j)) (hh.preimage j).ge (𝔯 j k), hh.ratio j k, ?_⟩
    have key : ∀ (V : X.Opens) (_ : V = X.basicOpen (s' j)) (hle : V ≤ h ⁻¹ᵁ (𝔇 j)),
        h.appLE (𝔇 j) V hle (𝔯 j k) * res V (s' j) = res V (s' k) := by
      intro V hV hle
      subst hV
      exact hh'.ratio j k
    exact key _ (hD j) _
  let lj (j : κ) : Γ(X, X.basicOpen (s j)) := res (X.basicOpen (s j)) (s' j) *
    (((hu j).unit⁻¹ : (Γ(X, X.basicOpen (s j)))ˣ) : Γ(X, X.basicOpen (s j)))
  have hlj : ∀ j, lj j * res _ (s j) = res _ (s' j) := fun j => by
    change (res (X.basicOpen (s j)) (s' j) *
      (((hu j).unit⁻¹ : (Γ(X, X.basicOpen (s j)))ˣ) : Γ(X, X.basicOpen (s j)))) *
        res (X.basicOpen (s j)) (s j) = res (X.basicOpen (s j)) (s' j)
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hlk : ∀ j k, lj j * res _ (s k) = res _ (s' k) := fun j k => by
    obtain ⟨r, h1, h2⟩ := hrat j k
    rw [← h1, ← h2, mul_left_comm, hlj]
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf (fun j => X.basicOpen (s j)) lj := by
    intro i j
    let V := X.basicOpen (s i) ⊓ X.basicOpen (s j)
    change X.presheaf.map (homOfLE (inf_le_left : V ≤ _)).op (lj i) =
      X.presheaf.map (homOfLE (inf_le_right : V ≤ _)).op (lj j)
    have hi : X.presheaf.map (homOfLE (inf_le_left : V ≤ _)).op (lj i) * res V (s j) =
        res V (s' j) := by
      have := congrArg (X.presheaf.map (homOfLE (inf_le_left : V ≤ _)).op) (hlk i j)
      rwa [map_mul, hres, hres] at this
    have hj : X.presheaf.map (homOfLE (inf_le_right : V ≤ _)).op (lj j) * res V (s j) =
        res V (s' j) := by
      have := congrArg (X.presheaf.map (homOfLE (inf_le_right : V ≤ _)).op) (hlj j)
      rwa [map_mul, hres, hres] at this
    have hV : IsUnit (res V (s j)) := by
      have := (hu j).map (X.presheaf.map (homOfLE (inf_le_right : V ≤ _)).op).hom
      exact (hres _ _ _ _) ▸ this
    exact hV.mul_right_cancel (hi.trans hj.symm)
  obtain ⟨l, hl, -⟩ := X.sheaf.existsUnique_gluing' (fun j => X.basicOpen (s j)) ⊤
    (fun j => homOfLE le_top) (le_of_eq hs.symm) lj hcompat
  replace hl : ∀ j, res (X.basicOpen (s j)) l = lj j := hl
  change Γ(X, ⊤) at l
  have hall : ∀ k, s' k = l * s k := fun k => by
    refine X.sheaf.eq_of_locally_eq' (fun j => X.basicOpen (s j)) ⊤
      (fun j => homOfLE le_top) (le_of_eq hs.symm) _ _ fun j => ?_
    change res _ (s' k) = res _ (l * s k)
    rw [map_mul, hl, hlk]
  have hlu : IsUnit l := by
    refine X.toRingedSpace.isUnit_of_isUnit_germ ⊤ l fun x _ => ?_
    have hx : x ∈ ⨆ j, X.basicOpen (s j) := by rw [hs]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have h1 : IsUnit (lj j) := by
      simp only [lj]
      exact (hu' j).mul (Units.isUnit _)
    rw [← hl] at h1
    have h2 := h1.map (X.presheaf.germ (X.basicOpen (s j)) x hj).hom
    exact (X.presheaf.germ_res_apply (homOfLE le_top) x hj l) ▸ h2
  exact ⟨hlu.unit, hall⟩

/-- A morphism landing in a coordinate chart has the pulled back coordinate ratios as
homogeneous coordinates. -/
theorem isBlockMap_of_preimage_eq_top (h : X ⟶ Proj 𝒜)
    (hc : h ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (j : κ) (hj : ⊤ ≤ h ⁻¹ᵁ (𝔇 j)) :
    IsBlockMap c (fun k => h.appLE (𝔇 j) ⊤ hj (𝔯 j k)) h := by
  classical
  set t : κ → Γ(X, ⊤) := fun k => h.appLE (𝔇 j) ⊤ hj (𝔯 j k) with ht
  have htj : t j = 1 := by
    simp only [ht, TauCeti.MvPolynomial.awayXRatio_self, map_one]
  have htop : X.basicOpen (t j) = ⊤ := by rw [htj, Scheme.basicOpen_of_isUnit _ isUnit_one]
  have hcover : ⨆ k, X.basicOpen (t k) = ⊤ :=
    eq_top_iff.mpr (htop.ge.trans (le_iSup (fun k => X.basicOpen (t k)) j))
  obtain ⟨h', hh'⟩ := exists_isBlockMap c t hcover
  suffices h = h' by rwa [this]
  let V : κ → X.Opens := fun k => if k = j then ⊤ else ⊥
  have hVj : V j = ⊤ := ite_eq_left rfl
  have hV : ⨆ k, V k = ⊤ := eq_top_iff.mpr (hVj.ge.trans (le_iSup V j))
  have h1 : ∀ k, V k ≤ h ⁻¹ᵁ (𝔇 k) := fun k => by
    by_cases hk : k = j
    · subst hk; exact le_top.trans hj
    · simp [V, hk]
  have h2 : ∀ k, V k ≤ h' ⁻¹ᵁ (𝔇 k) := fun k => by
    by_cases hk : k = j
    · subst hk; rw [hh'.preimage, htop]; exact le_top
    · simp [V, hk]
  refine h.ext_of_appLE_awayXRatio h' (hc.trans hh'.coeff.symm) V hV h1 h2 fun i k => ?_
  by_cases hi : i = j
  swap
  · have : V i = ⊥ := ite_eq_right hi
    have : Subsingleton Γ(X, V i) := by rw [this]; infer_instance
    exact Subsingleton.elim _ _
  subst hi
  have key : ∀ (W : X.Opens) (_ : W = X.basicOpen (t i)) (a : W ≤ h ⁻¹ᵁ (𝔇 i))
      (b : W ≤ h' ⁻¹ᵁ (𝔇 i)), h.appLE (𝔇 i) W a (𝔯 i k) = h'.appLE (𝔇 i) W b (𝔯 i k) := by
    intro W hW a b
    subst hW
    have h3 := hh'.ratio i k
    have hr : X.presheaf.map (homOfLE le_top : X.basicOpen (t i) ⟶ ⊤).op (t i) = 1 := by
      rw [htj, map_one]
    rw [hr, mul_one] at h3
    rw [h3]
    have h4 : h.appLE (𝔇 i) ⊤ hj ≫ X.presheaf.map (homOfLE le_top).op =
        h.appLE (𝔇 i) (X.basicOpen (t i)) a := Scheme.Hom.appLE_map _ _ _
    exact (ConcreteCategory.congr_hom h4 (𝔯 i k)).symm
  exact key (V i) (hVj.trans htop.symm) _ _

/-- The morphism of `Proj.fromOfGlobalSections` has the given coordinates. -/
theorem isBlockMap_fromOfGlobalSections (c : R →+* Γ(X, ⊤)) (s : κ → Γ(X, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (MvPolynomial.eval₂Hom c s) = ⊤) :
    IsBlockMap c s (Proj.fromOfGlobalSections 𝒜 (MvPolynomial.eval₂Hom c s) hf) := by
  have hX : ∀ j, MvPolynomial.eval₂Hom c s (MvPolynomial.X j) = s j := fun j =>
    MvPolynomial.eval₂Hom_X' c s j
  have hpre : ∀ j, (Proj.fromOfGlobalSections 𝒜 (MvPolynomial.eval₂Hom c s) hf) ⁻¹ᵁ (𝔇 j) =
      X.basicOpen (s j) := fun j => by
    rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      (MvPolynomial.X_mem_homogeneousSubmodule j), hX]
  refine ⟨?_, hpre, fun j k => ?_⟩
  · rw [Proj.fromOfGlobalSections_toSpecCoeff]
    congr 3
    exact RingHom.ext fun r => MvPolynomial.eval₂Hom_C c s r
  have key : ∀ (W : X.Opens) (_ : W = X.basicOpen (MvPolynomial.eval₂Hom c s (MvPolynomial.X j)))
      (a : W ≤ (Proj.fromOfGlobalSections 𝒜 (MvPolynomial.eval₂Hom c s) hf) ⁻¹ᵁ (𝔇 j)),
      (Proj.fromOfGlobalSections 𝒜 (MvPolynomial.eval₂Hom c s) hf).appLE (𝔇 j) W a (𝔯 j k) *
        X.presheaf.map (homOfLE le_top).op (s j) = X.presheaf.map (homOfLE le_top).op (s k) := by
    intro W hW a
    subst hW
    have h1 := ConcreteCategory.congr_hom
      (Stacks.LinearSystemScheme.awayToSection_comp_appLE_fromOfGlobalSections
        (MvPolynomial.eval₂Hom c s) hf one_pos
        (MvPolynomial.X_mem_homogeneousSubmodule (R := R) j)) (TauCeti.MvPolynomial.awayXRatio j k)
    have hunit : IsUnit (X.presheaf.map (homOfLE le_top :
        X.basicOpen (MvPolynomial.eval₂Hom c s (MvPolynomial.X j)) ⟶ ⊤).op
          (MvPolynomial.eval₂Hom c s (MvPolynomial.X j))) :=
      X.toRingedSpace.isUnit_res_basicOpen _
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    have h2 := Stacks.ProjGlobalSectionsAppTop.projAwayHom_apply_mk_of_mul_eq_one 𝒜
      (MvPolynomial.eval₂Hom c s) (MvPolynomial.X_mem_homogeneousSubmodule (R := R) j) 1
      (MvPolynomial.X k)
      (by simpa using MvPolynomial.X_mem_homogeneousSubmodule (R := R) k) hv
    rw [← TauCeti.MvPolynomial.awayXRatio_def] at h2
    erw [pow_one] at h2
    refine (congrArg (· * X.presheaf.map (homOfLE le_top).op (s j)) (h1.trans h2)).trans ?_
    rw [← hX k, ← hX j, mul_assoc, mul_comm v]
    exact (congrArg _ hv).trans (mul_one _)
  exact key _ (by rw [hX]) _

end HodgeAtoms.Stack
