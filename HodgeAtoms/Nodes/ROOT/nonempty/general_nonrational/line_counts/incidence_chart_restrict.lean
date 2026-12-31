module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_global_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_ideal_on_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.charts.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism of modules that is an isomorphism is bijective on sections over every open. -/
theorem incidence_bijective_app_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) :
    Function.Bijective (fun x => (ConcreteCategory.hom (Scheme.Modules.Hom.app e.hom U)) x) := by
  let hom := fun x => (ConcreteCategory.hom (Scheme.Modules.Hom.app e.hom U)) x
  let inv := fun y => (ConcreteCategory.hom (Scheme.Modules.Hom.app e.inv U)) y
  have h1 : ∀ x, inv (hom x) = x := by
    intro x
    have h := congrArg (fun φ : M ⟶ M => Scheme.Modules.Hom.app φ U) e.hom_inv_id
    have hx := congrArg (fun φ : Γ(M, U) ⟶ Γ(M, U) =>
      (ConcreteCategory.hom φ) x) h
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hx
  have h2 : ∀ y, hom (inv y) = y := by
    intro y
    have h := congrArg (fun φ : N ⟶ N => Scheme.Modules.Hom.app φ U) e.inv_hom_id
    have hy := congrArg (fun φ : Γ(N, U) ⟶ Γ(N, U) =>
      (ConcreteCategory.hom φ) y) h
    simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hy
  refine ⟨fun x y hxy => ?_, fun y => ⟨inv y, h2 y⟩⟩
  calc x = inv (hom x) := (h1 x).symm
    _ = inv (hom y) := congrArg inv hxy
    _ = y := h1 y

/-- Equality of scheme morphisms gives equality of `appLE` on sections. -/
theorem incidence_appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (r : Γ(Y, U)) :
    f.appLE U V hf r = g.appLE U V hg r := by
  subst h
  rfl

/-- The dehomogenization inverse sends `X_i / X_s` to the chart coordinate `chartCoord a s i`. -/
theorem incidence_dehom_symm_mkX (a : ℕ) (s i : Fin (a + 1)) :
    (Proj.dehom ℂ s (MvPolynomial.X s) rfl).symm
      (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) (Proj.X_mem_one ℂ s) 1
        (MvPolynomial.X i) (Proj.X_mem_one ℂ i))
      = chartCoord a s i := by
  apply (Proj.dehom ℂ s (MvPolynomial.X s) rfl).injective
  rw [AlgEquiv.apply_symm_apply]
  rw [Proj.dehom_apply]
  dsimp only [Proj.dehomAux]
  by_cases h : i = s
  · subst i
    rw [chartCoord_self, map_one]
    have hself := Proj.mkX_self ℂ s (MvPolynomial.X s) rfl
    rw [← hself]
    rfl
  · rw [chartCoord]
    simp only [dif_neg h]
    rw [MvPolynomial.aeval_X]
    rfl

/-- Pulling back a localized coordinate function along the projective chart evaluates it at the
chart coordinate. -/
theorem incidenceChartProj_appLE_awayToSection (a : ℕ) (s i : Fin (a + 1))
    (hpre : ⊤ ≤ (chartProj a s) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) (MvPolynomial.X s)) :
    (chartProj a s).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) (MvPolynomial.X s))
        ⊤ hpre
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ)
          (MvPolynomial.X s)
          (HomogeneousLocalization.Away.mk
            (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ) (Proj.X_mem_one ℂ s) 1
            (MvPolynomial.X i) (Proj.X_mem_one ℂ i)))
      = (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).inv.hom (chartCoord a s i) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ
  let g : Spec (CommRingCat.of (chartRing a s)) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X s))) :=
    Spec.map (CommRingCat.ofHom
      (Proj.dehom ℂ s (MvPolynomial.X s) rfl).symm.toRingHom)
  let fexp := g ≫ Proj.awayι 𝒜 (MvPolynomial.X s) (Proj.X_mem_one ℂ s) one_pos
  have hchars : chartProj a s = fexp := chartProj_eq a s
  have hpre_exp : ⊤ ≤ fexp ⁻¹ᵁ (Proj.basicOpen 𝒜 (MvPolynomial.X s)) := by
    rw [← hchars]
    exact hpre
  rw [incidence_appLE_congr hchars _ ⊤ hpre hpre_exp]
  have hcomp := Proj.comp_awayι_appLE_awayToSection
    (𝒜 := 𝒜) (t := MvPolynomial.X s) (d := 1) (Proj.X_mem_one ℂ s) one_pos
    (g := g) (h := hpre_exp)
    (a := HomogeneousLocalization.Away.mk 𝒜 (Proj.X_mem_one ℂ s) 1
      (MvPolynomial.X i) (Proj.X_mem_one ℂ i))
  change fexp.appLE (Proj.basicOpen 𝒜 (MvPolynomial.X s)) ⊤ hpre_exp
      (Proj.awayToSection 𝒜 (MvPolynomial.X s)
        (HomogeneousLocalization.Away.mk 𝒜 (Proj.X_mem_one ℂ s) 1
          (MvPolynomial.X i) (Proj.X_mem_one ℂ i))) = _
  rw [hcomp]
  apply (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).hom.hom _ =
    (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).hom.hom _
  simp only [Spec.map_appTop, g, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom, CategoryTheory.Iso.inv_hom_id_apply]
  exact incidence_dehom_symm_mkX a s i

/-- The chart morphism `chartProjO1` pulls the coordinate sections `X_i / 1` back to the chart
coordinate times the pulled-back `X_s / 1`. -/
theorem incidenceChartProj_pullbackSections (a : ℕ) (s i : Fin (a + 1)) :
    (chartProj a s).pullbackSections (Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)) ⊤
        (incidenceTwistSection a i) =
      (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).inv.hom (chartCoord a s i) •
        (chartProj a s).pullbackSections (Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)) ⊤
          (incidenceTwistSection a s) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (a + 1)) ℂ
  let U0 := Proj.basicOpen 𝒜 (MvPolynomial.X s)
  let cP := chartProj a s
  let La : (Proj (projGrading a)).Modules := Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)
  have hpre : ⊤ ≤ cP ⁻¹ᵁ U0 := by
    rw [show U0 = (chartProj a s).opensRange from (chartProj_opensRange' a s).symm]
    exact (Scheme.Hom.preimage_opensRange (chartProj a s)).ge
  have hbase :
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) U0
          ⟨MvPolynomial.X i, Proj.X_mem_one ℂ i⟩ =
        (Proj.awayToSection 𝒜 (MvPolynomial.X s)
          (HomogeneousLocalization.Away.mk 𝒜 (Proj.X_mem_one ℂ s) 1
            (MvPolynomial.X i) (Proj.X_mem_one ℂ i))) •
          Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) U0
            ⟨MvPolynomial.X s, Proj.X_mem_one ℂ s⟩ := by
    have h := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator
      (𝒜 := 𝒜) (n := 1) (r := ⟨MvPolynomial.X i, Proj.X_mem_one ℂ i⟩)
      (g := MvPolynomial.X s) (hg := Proj.X_mem_one ℂ s)
    rw [h]
    congr 1
    exact (Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one
      (𝒜 := 𝒜) (f := MvPolynomial.X s) (hf := Proj.X_mem_one ℂ s)
      (U := U0) (hU := le_rfl)).symm
  have hres := congrArg (cP.pullbackSectionsLE La U0 ⊤ hpre) hbase
  have hle_i : cP.pullbackSectionsLE La U0 ⊤ hpre
      (La.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op (incidenceTwistSection a i))
      = cP.pullbackSections La ⊤ (incidenceTwistSection a i) := by
    have hmap := Scheme.Hom.pullbackSectionsLE_map (g := cP) (M := La)
      (U := ⊤) (V := ⊤) (hV := cP.preimage_top.ge) (U' := U0)
      (i := homOfLE (le_top : U0 ≤ ⊤)) (hV' := hpre) (incidenceTwistSection a i)
    exact hmap.trans (Scheme.Hom.pullbackSectionsLE_top (g := cP) (M := La)
      (incidenceTwistSection a i))
  have hle_s : cP.pullbackSectionsLE La U0 ⊤ hpre
      (La.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op (incidenceTwistSection a s))
      = cP.pullbackSections La ⊤ (incidenceTwistSection a s) := by
    have hmap := Scheme.Hom.pullbackSectionsLE_map (g := cP) (M := La)
      (U := ⊤) (V := ⊤) (hV := cP.preimage_top.ge) (U' := U0)
      (i := homOfLE (le_top : U0 ≤ ⊤)) (hV' := hpre) (incidenceTwistSection a s)
    exact hmap.trans (Scheme.Hom.pullbackSectionsLE_top (g := cP) (M := La)
      (incidenceTwistSection a s))
  have hres' : cP.pullbackSectionsLE La U0 ⊤ hpre
      (La.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op (incidenceTwistSection a i)) =
      (cP.appLE U0 ⊤ hpre
        (Proj.awayToSection 𝒜 (MvPolynomial.X s)
          (HomogeneousLocalization.Away.mk 𝒜 (Proj.X_mem_one ℂ s) 1
            (MvPolynomial.X i) (Proj.X_mem_one ℂ i)))) •
        cP.pullbackSectionsLE La U0 ⊤ hpre
          (La.presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op (incidenceTwistSection a s)) := by
    dsimp only [La] at hres ⊢
    rw [incidenceTwistSection_def a i, incidenceTwistSection_def a s]
    simp only [Proj.res_toTwistingSheaf]
    have hsm := LinearMap.map_smulₛₗ (cP.pullbackSectionsLE La U0 ⊤ hpre)
      (Proj.awayToSection 𝒜 (MvPolynomial.X s)
        (HomogeneousLocalization.Away.mk 𝒜 (Proj.X_mem_one ℂ s) 1
          (MvPolynomial.X i) (Proj.X_mem_one ℂ i)))
      ((Proj.toTwistingSheaf (projGrading a) (rfl : ((1 : ℕ) : ℤ) = 1) U0)
        ⟨MvPolynomial.X s, Proj.X_mem_one ℂ s⟩)
    rw [hsm] at hres
    exact hres
  rw [← hle_i, ← hle_s]
  refine hres'.trans ?_
  rw [incidenceChartProj_appLE_awayToSection a s i hpre]
  rfl

/-- The coordinate section `X_s / 1` of `O(1)` on `P^a` is nonvanishing exactly on the chart
`D_+(X_s)`. -/
theorem incidenceTwistSection_nonvanishing (a : ℕ) (s : Fin (a + 1))
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (projGrading a)) (Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ))] :
    (Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)).nonvanishingLocus
        (incidenceTwistSection a s) =
      Proj.basicOpen (projGrading a) (MvPolynomial.X s) := by
  let 𝒜 := projGrading a
  let hcover : ⨆ i : Fin (a + 1), Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top 𝒜
      (fun i : Fin (a + 1) => (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℂ))
      (Proj.irrelevant_le_span_range_X (Fin (a + 1)) ℂ)
  have h := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (𝒜 := 𝒜)
    (f := fun i : Fin (a + 1) => (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℂ))
    (hf := fun i => Proj.X_mem_one ℂ i) hcover 1
    ⟨MvPolynomial.X s, Proj.X_mem_one ℂ s⟩
  rw [incidenceTwistSection_def]
  exact h

/-- The twisting sheaf `O(1)` on `P^a` is invertible. -/
instance incidenceTwistSheaf_isInvertible (a : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (projGrading a)) (Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)) := by
  let 𝒜 := projGrading a
  let hcover : ⨆ i : Fin (a + 1), Proj.basicOpen 𝒜 (MvPolynomial.X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top 𝒜
      (fun i : Fin (a + 1) => (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℂ))
      (Proj.irrelevant_le_span_range_X (Fin (a + 1)) ℂ)
  have h := Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : Fin (a + 1) => (MvPolynomial.X i : MvPolynomial (Fin (a + 1)) ℂ))
    (fun i => Proj.X_mem_one ℂ i) hcover 1
  simpa only [Nat.cast_one] using h

noncomputable instance incidenceL1_isInvertible (a b : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (projPair a b) (incidenceL1 a b) := by
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf (projPair a b) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
      (standardProjectiveO1 a).2
  have h : L.obj = incidenceL1 a b := by
    dsimp only [L, incidenceL1]
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj,
      standardProjectiveO1_snd_obj]
    congr 1
  exact h ▸ (inferInstance : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
    (projPair a b) L.obj)

noncomputable instance incidenceL2_isInvertible (a b : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (projPair a b) (incidenceL2 a b) := by
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf (projPair a b) :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)).obj
      (standardProjectiveO1 b).2
  have h : L.obj = incidenceL2 a b := by
    dsimp only [L, incidenceL2]
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj,
      standardProjectiveO1_snd_obj]
    congr 1
  exact h ▸ (inferInstance : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
    (projPair a b) L.obj)

/-- The affine chart open `U = pairChart '' ⊤` of `P^a × P^b`. -/
noncomputable abbrev incidenceChartOpen (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    (projPair a b).Opens :=
  (pairChart a b s t) ''ᵁ ⊤

theorem incidenceChartOpen_def (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    incidenceChartOpen a b s t = (pairChart a b s t) ''ᵁ ⊤ := rfl

theorem incidenceChartOpen_eq_opensRange (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    incidenceChartOpen a b s t = (pairChart a b s t).opensRange := by
  ext x
  simp [incidenceChartOpen]

theorem incidenceChartOpen_isAffineOpen (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    IsAffineOpen (incidenceChartOpen a b s t) := by
  rw [incidenceChartOpen_eq_opensRange]
  exact isAffineOpen_opensRange (pairChart a b s t)

/-- The restriction of the pulled-back coordinate `X_i / 1` to the product chart open. -/
noncomputable def incidenceChartXi (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : Fin (a + 1)) : Γ(incidenceL1 a b, incidenceChartOpen a b s t) :=
  (incidenceL1 a b).presheaf.map
    (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceXi a b i)

theorem incidenceChartXi_def (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : Fin (a + 1)) :
    incidenceChartXi a b s t i =
      (incidenceL1 a b).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceXi a b i) := by
  unfold incidenceChartXi
  rfl

/-- The restriction of the pulled-back coordinate `X_j / 1` to the product chart open. -/
noncomputable def incidenceChartEta (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (j : Fin (b + 1)) : Γ(incidenceL2 a b, incidenceChartOpen a b s t) :=
  (incidenceL2 a b).presheaf.map
    (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceEta a b j)

theorem incidenceChartEta_def (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (j : Fin (b + 1)) :
    incidenceChartEta a b s t j =
      (incidenceL2 a b).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceEta a b j) := by
  unfold incidenceChartEta
  rfl

/-- The ring map from the product chart ring to the sections over its chart open in
`P^a × P^b`. -/
noncomputable def incidenceChartRingHom (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    pairChartRing a b s t →+* Γ(projPair a b, incidenceChartOpen a b s t) :=
  ((pairChart a b s t).appIso ⊤).inv.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (pairChartRing a b s t))).inv.hom

theorem incidenceChartRingHom_def (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    incidenceChartRingHom a b s t =
      ((pairChart a b s t).appIso ⊤).inv.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of (pairChartRing a b s t))).inv.hom := by
  unfold incidenceChartRingHom
  rfl

theorem incidenceChartRingHom_appLE (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (hV : ⊤ ≤ (pairChart a b s t) ⁻¹ᵁ incidenceChartOpen a b s t)
    (u : pairChartRing a b s t) :
    ((pairChart a b s t).appLE (incidenceChartOpen a b s t) ⊤ hV).hom
        (incidenceChartRingHom a b s t u) =
      (Scheme.ΓSpecIso (CommRingCat.of (pairChartRing a b s t))).inv.hom u := by
  let j := pairChart a b s t
  let A := pairChartRing a b s t
  have hV' : j.appLE (incidenceChartOpen a b s t) ⊤ hV = (j.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom']
  rw [incidenceChartRingHom_def]
  change ((j.appLE (incidenceChartOpen a b s t) ⊤ hV).hom)
      ((j.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom u)) = _
  rw [hV']
  change (j.appIso ⊤).hom.hom ((j.appIso ⊤).inv.hom
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom u)) = _
  exact CategoryTheory.Iso.inv_hom_id_apply (j.appIso ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom u)

theorem incidenceChartRingHom_algebraMap (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (c : ℂ) :
    incidenceChartRingHom a b s t (algebraMap ℂ (pairChartRing a b s t) c) =
      incidenceBaseFun a b (incidenceChartOpen a b s t) c := by
  let j := pairChart a b s t
  let A := pairChartRing a b s t
  let U := incidenceChartOpen a b s t
  letI : (projPair a b).Over (Spec (.of ℂ)) := ⟨projPairToBase a b⟩
  letI : (Spec (CommRingCat.of A)).Over (Spec (.of ℂ)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ A))⟩
  have hV : ⊤ ≤ j ⁻¹ᵁ U := by
    dsimp only [U, j]
    rw [incidenceChartOpen_eq_opensRange]
    exact (Scheme.Hom.preimage_opensRange (pairChart a b s t)).ge
  have hisover : j.IsOver (Spec (.of ℂ)) := by
    rw [Scheme.Hom.isOver_iff]
    change pairChart a b s t ≫ projPairToBase a b =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
    exact pairChart_toBase a b s t
  have hinj : Function.Injective (j.appIso ⊤).hom.hom := by
    intro x y hxy
    have h := congrArg (j.appIso ⊤).inv.hom hxy
    simpa only [CategoryTheory.Iso.hom_inv_id_apply] using h
  apply hinj
  rw [incidenceChartRingHom_def]
  change (j.appIso ⊤).hom.hom
      ((j.appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
          (algebraMap ℂ A c))) =
    (j.appIso ⊤).hom.hom (incidenceBaseFun a b U c)
  rw [CategoryTheory.Iso.inv_hom_id_apply]
  dsimp only [U]
  rw [incidenceBaseFun_def]
  have happIso : (j.appIso ⊤).hom =
      j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge :=
    Scheme.Hom.appIso_hom' j ⊤
  rw [happIso]
  -- Evaluate `appLE` on the base-ring section using `app_baseRingToStructurePresheaf`.
  have hbaseU : j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
      (((projPair a b).baseRingToStructurePresheaf ℂ).app (op (j ''ᵁ ⊤)) c) =
      (Spec (CommRingCat.of A)).presheaf.map (homOfLE (j.preimage_image_eq ⊤).ge).op
        (j.app (j ''ᵁ ⊤)
          (((projPair a b).baseRingToStructurePresheaf ℂ).app (op (j ''ᵁ ⊤)) c)) := by
    rw [Scheme.Hom.appLE]
    rfl
  rw [hbaseU]
  have happly := Scheme.Modules.app_baseRingToStructurePresheaf (R := ℂ)
    (X := Spec (CommRingCat.of A)) (Y := projPair a b) j (U := j ''ᵁ ⊤) c
  rw [happly]
  have hres := incidence_baseRingToStructurePresheaf_res_gen
    (R := ℂ) (X := Spec (CommRingCat.of A)) (U := j ⁻¹ᵁ (j ''ᵁ ⊤)) (V := ⊤)
    (j.preimage_image_eq ⊤).ge c
  rw [hres]
  have hspec := TauCeti.AlgebraicGeometry.Scheme.baseRingToStructurePresheaf_Spec_app_apply
    (R := ℂ) (A := CommRingCat.of A) (U := op ⊤) (r := c)
  rw [hspec]
  rw [Scheme.ΓSpecIso_inv]
  rfl

/-- Restriction of a global section to a chart open, pulled back along the chart map, is the
pullback of the global section. -/
theorem incidence_pullbackSectionsLE_restrict {X Y : Scheme} (g : Y ⟶ X) [IsOpenImmersion g]
    (M : X.Modules) (U : X.Opens) (hpre : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(M, ⊤)) :
    g.pullbackSectionsLE M U ⊤ hpre (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
      g.pullbackSections M ⊤ s := by
  have hmap := Scheme.Hom.pullbackSectionsLE_map (g := g) (M := M)
    (U := ⊤) (V := ⊤) (hV := g.preimage_top.ge) (U' := U)
    (i := homOfLE (le_top : U ≤ ⊤)) (hV' := hpre) s
  simpa only [Scheme.Hom.pullbackSectionsLE_top] using hmap

/-- On the product chart `U`, the pulled-back coordinate `X_i / 1` is the chart coordinate
`u_i` times the pulled-back `X_s / 1`. -/
theorem incidenceXi_restrict_chart (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : Fin (a + 1)) :
    (incidenceL1 a b).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceXi a b i) =
      incidenceChartRingHom a b s t (pairChartInclLeft a b s t (chartCoord a s i)) •
        (incidenceL1 a b).presheaf.map
          (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceXi a b s) := by
  classical
  let A := pairChartRing a b s t
  let j := pairChart a b s t
  let U := incidenceChartOpen a b s t
  let M := incidenceL1 a b
  let La : (Proj (projGrading a)).Modules := Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)
  let fst := pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let cP := chartProj a s
  let gA := Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t))
  let u : chartRing a s := chartCoord a s i
  let chartScalar : Γ(Spec (CommRingCat.of (chartRing a s)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).inv.hom u
  let r : Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (pairChartInclLeft a b s t u)
  have hU : U ≤ j.opensRange := by
    dsimp only [U, j]
    rw [incidenceChartOpen_eq_opensRange]
  have hV : ⊤ ≤ j ⁻¹ᵁ U := by
    dsimp only [U, j]
    rw [incidenceChartOpen_def]
    exact (Scheme.Hom.preimage_image_eq (pairChart a b s t) ⊤).ge
  have hpre : j ⁻¹ᵁ U = ⊤ := by
    dsimp only [U, j]
    rw [incidenceChartOpen_def]
    exact Scheme.Hom.preimage_image_eq (pairChart a b s t) ⊤
  haveI : IsIso (homOfLE hV) := CategoryTheory.homOfLE_isIso_of_eq hV hpre.symm
  have hinjJ : Function.Injective (j.pullbackSectionsLE M U ⊤ hV) :=
    Scheme.Hom.pullbackSectionsLE_injective_of_isIso (g := j) (M := M) (U := U) (V := ⊤)
      (hV := hV) (Scheme.Hom.bijective_pullbackSections_of_le_opensRange j M U hU).injective
  apply hinjJ
  -- Rewrite the pullbacks of the restricted sections.
  rw [incidence_pullbackSectionsLE_restrict j M U hV (incidenceXi a b i)]
  have hlem := LinearMap.map_smulₛₗ (j.pullbackSectionsLE M U ⊤ hV)
    (incidenceChartRingHom a b s t (pairChartInclLeft a b s t u))
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (incidenceXi a b s))
  rw [hlem]
  rw [incidence_pullbackSectionsLE_restrict j M U hV (incidenceXi a b s)]
  have hscalarLE : (j.appLE U ⊤ hV).hom
      (incidenceChartRingHom a b s t (pairChartInclLeft a b s t u)) = r :=
    incidenceChartRingHom_appLE a b s t hV (pairChartInclLeft a b s t u)
  rw [hscalarLE]
  -- Compare in the common pullback along `gA ≫ cP`.
  let sq : CommSq j gA fst cP := ⟨by
    dsimp only [j, gA, fst, cP]
    simpa only [chartProjO1_eq_chartProj] using pairChart_fst a b s t⟩
  let e : (Scheme.Modules.pullback j).obj M ≅
      (Scheme.Modules.pullback gA).obj ((Scheme.Modules.pullback cP).obj La) :=
    (Scheme.Modules.pullbackCompIsoOfCommSq sq).app La
  have hleft_e : Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b i)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a i)) := by
    rw [incidenceXi_def]
    change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback fst).obj La) ⊤
        (Scheme.Hom.pullbackSections fst La ⊤ (incidenceTwistSection a i))) = _
    exact Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq La
      (incidenceTwistSection a i)
  have hright_e : Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) := by
    rw [incidenceXi_def]
    change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback fst).obj La) ⊤
        (Scheme.Hom.pullbackSections fst La ⊤ (incidenceTwistSection a s))) = _
    exact Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq La
      (incidenceTwistSection a s)
  have hscal : gA.appTop chartScalar = r := by
    dsimp only [gA, chartScalar, r, u]
    change (Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (chartRing a s))).inv.hom (chartCoord a s i)) = _
    rw [Spec.map_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      CategoryTheory.Iso.inv_hom_id_apply]
    rfl
  apply (incidence_bijective_app_of_iso e ⊤).injective
  change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b i)) =
    Scheme.Modules.Hom.app e.hom ⊤
      (r • Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s))
  have hsmul_app : Scheme.Modules.Hom.app e.hom ⊤
      (r • Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s)) =
      r • Scheme.Modules.Hom.app e.hom ⊤
        (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s)) :=
    Scheme.Modules.Hom.app_smul e.hom r
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s))
  have hproj : Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a i) =
      chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s) :=
    incidenceChartProj_pullbackSections a s i
  have hsmul_gA : Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
      (chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) =
      gA.appTop chartScalar •
        Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) :=
    LinearMap.map_smulₛₗ (Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤)
      chartScalar (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s))
  refine hleft_e.trans ?_
  have h2 : Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a i)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) := by
    rw [hproj]
  refine h2.trans ?_
  refine hsmul_gA.trans ?_
  have h4 : gA.appTop chartScalar •
        Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) =
      r • Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) := by
    rw [hscal]
  refine h4.trans ?_
  have h5 : r • Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection a s)) =
      r • Scheme.Modules.Hom.app e.hom ⊤
        (Scheme.Hom.pullbackSections j M ⊤ (incidenceXi a b s)) := by
    rw [hright_e]
    rfl
  refine h5.trans ?_
  exact hsmul_app.symm


/-- On the product chart `U`, the pulled-back coordinate `X_i / 1` is the chart coordinate
`v_i` times the pulled-back `X_t / 1`. -/
theorem incidenceEta_restrict_chart (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : Fin (b + 1)) :
    (incidenceL2 a b).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceEta a b i) =
      incidenceChartRingHom a b s t (pairChartInclRight a b s t (chartCoord b t i)) •
        (incidenceL2 a b).presheaf.map
          (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op (incidenceEta a b t) := by
  classical
  let A := pairChartRing a b s t
  let j := pairChart a b s t
  let U := incidenceChartOpen a b s t
  let M := incidenceL2 a b
  let La : (Proj (projGrading b)).Modules := Proj.twistingSheaf (projGrading b) ((1 : ℕ) : ℤ)
  let fst := pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let cP := chartProj b t
  let gA := Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t))
  let u : chartRing b t := chartCoord b t i
  let chartScalar : Γ(Spec (CommRingCat.of (chartRing b t)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (chartRing b t))).inv.hom u
  let r : Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (pairChartInclRight a b s t u)
  have hU : U ≤ j.opensRange := by
    dsimp only [U, j]
    rw [incidenceChartOpen_eq_opensRange]
  have hV : ⊤ ≤ j ⁻¹ᵁ U := by
    dsimp only [U, j]
    rw [incidenceChartOpen_def]
    exact (Scheme.Hom.preimage_image_eq (pairChart a b s t) ⊤).ge
  have hpre : j ⁻¹ᵁ U = ⊤ := by
    dsimp only [U, j]
    rw [incidenceChartOpen_def]
    exact Scheme.Hom.preimage_image_eq (pairChart a b s t) ⊤
  haveI : IsIso (homOfLE hV) := CategoryTheory.homOfLE_isIso_of_eq hV hpre.symm
  have hinjJ : Function.Injective (j.pullbackSectionsLE M U ⊤ hV) :=
    Scheme.Hom.pullbackSectionsLE_injective_of_isIso (g := j) (M := M) (U := U) (V := ⊤)
      (hV := hV) (Scheme.Hom.bijective_pullbackSections_of_le_opensRange j M U hU).injective
  apply hinjJ
  -- Rewrite the pullbacks of the restricted sections.
  rw [incidence_pullbackSectionsLE_restrict j M U hV (incidenceEta a b i)]
  have hlem := LinearMap.map_smulₛₗ (j.pullbackSectionsLE M U ⊤ hV)
    (incidenceChartRingHom a b s t (pairChartInclRight a b s t u))
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (incidenceEta a b t))
  rw [hlem]
  rw [incidence_pullbackSectionsLE_restrict j M U hV (incidenceEta a b t)]
  have hscalarLE : (j.appLE U ⊤ hV).hom
      (incidenceChartRingHom a b s t (pairChartInclRight a b s t u)) = r :=
    incidenceChartRingHom_appLE a b s t hV (pairChartInclRight a b s t u)
  rw [hscalarLE]
  -- Compare in the common pullback along `gA ≫ cP`.
  let sq : CommSq j gA fst cP := ⟨by
    dsimp only [j, gA, fst, cP]
    simpa only [chartProjO1_eq_chartProj] using pairChart_snd a b s t⟩
  let e : (Scheme.Modules.pullback j).obj M ≅
      (Scheme.Modules.pullback gA).obj ((Scheme.Modules.pullback cP).obj La) :=
    (Scheme.Modules.pullbackCompIsoOfCommSq sq).app La
  have hleft_e : Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b i)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b i)) := by
    rw [incidenceEta_def]
    change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback fst).obj La) ⊤
        (Scheme.Hom.pullbackSections fst La ⊤ (incidenceTwistSection b i))) = _
    exact Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq La
      (incidenceTwistSection b i)
  have hright_e : Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) := by
    rw [incidenceEta_def]
    change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j ((Scheme.Modules.pullback fst).obj La) ⊤
        (Scheme.Hom.pullbackSections fst La ⊤ (incidenceTwistSection b t))) = _
    exact Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq La
      (incidenceTwistSection b t)
  have hscal : gA.appTop chartScalar = r := by
    dsimp only [gA, chartScalar, r, u]
    change (Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (chartRing b t))).inv.hom (chartCoord b t i)) = _
    rw [Spec.map_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      CategoryTheory.Iso.inv_hom_id_apply]
    rfl
  apply (incidence_bijective_app_of_iso e ⊤).injective
  change Scheme.Modules.Hom.app e.hom ⊤
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b i)) =
    Scheme.Modules.Hom.app e.hom ⊤
      (r • Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t))
  have hsmul_app : Scheme.Modules.Hom.app e.hom ⊤
      (r • Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t)) =
      r • Scheme.Modules.Hom.app e.hom ⊤
        (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t)) :=
    Scheme.Modules.Hom.app_smul e.hom r
      (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t))
  have hproj : Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b i) =
      chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t) :=
    incidenceChartProj_pullbackSections b t i
  have hsmul_gA : Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
      (chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) =
      gA.appTop chartScalar •
        Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) :=
    LinearMap.map_smulₛₗ (Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤)
      chartScalar (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t))
  refine hleft_e.trans ?_
  have h2 : Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b i)) =
      Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
        (chartScalar • Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) := by
    rw [hproj]
  refine h2.trans ?_
  refine hsmul_gA.trans ?_
  have h4 : gA.appTop chartScalar •
        Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) =
      r • Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) := by
    rw [hscal]
  refine h4.trans ?_
  have h5 : r • Scheme.Hom.pullbackSections gA ((Scheme.Modules.pullback cP).obj La) ⊤
          (Scheme.Hom.pullbackSections cP La ⊤ (incidenceTwistSection b t)) =
      r • Scheme.Modules.Hom.app e.hom ⊤
        (Scheme.Hom.pullbackSections j M ⊤ (incidenceEta a b t)) := by
    rw [hright_e]
    rfl
  refine h5.trans ?_
  exact hsmul_app.symm


theorem incidenceChartXi_restrict_chart (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : Fin (a + 1)) :
    incidenceChartXi a b s t i =
      incidenceChartRingHom a b s t (pairChartInclLeft a b s t (chartCoord a s i)) •
        incidenceChartXi a b s t s :=
  incidenceXi_restrict_chart a b s t i

theorem incidenceChartEta_restrict_chart (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (j : Fin (b + 1)) :
    incidenceChartEta a b s t j =
      incidenceChartRingHom a b s t (pairChartInclRight a b s t (chartCoord b t j)) •
        incidenceChartEta a b s t t :=
  incidenceEta_restrict_chart a b s t j

/-- The pulled-back first coordinate `X_s / 1` is nonvanishing on the product chart. -/
theorem incidenceChartOpen_le_Xi_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) :
    incidenceChartOpen a b s t ≤
      (incidenceL1 a b).nonvanishingLocus (incidenceXi a b s) := by
  let j := pairChart a b s t
  let fst := pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let cP := chartProjO1 a s
  let gA := Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t))
  have hJF : j ≫ fst = gA ≫ cP := by
    dsimp only [j, fst, gA, cP]
    exact pairChart_fst a b s t
  have hloc : (incidenceL1 a b).nonvanishingLocus (incidenceXi a b s) =
      fst ⁻¹ᵁ Proj.basicOpen (projGrading a) (MvPolynomial.X s) := by
    rw [incidenceXi_def]
    exact (Scheme.Hom.nonvanishingLocus_pullbackSections
        (M := Proj.twistingSheaf (projGrading a) ((1 : ℕ) : ℤ)) fst (incidenceTwistSection a s)).trans
      (congrArg (fun U => fst ⁻¹ᵁ U) (incidenceTwistSection_nonvanishing a s))
  rw [hloc]
  intro x hx
  have hxU : x ∈ j.opensRange := by
    rw [← incidenceChartOpen_eq_opensRange]
    exact hx
  have hxr : x ∈ Set.range j := by
    simpa [Scheme.Hom.opensRange] using hxU
  obtain ⟨y, rfl⟩ := hxr
  change fst (j y) ∈ Proj.basicOpen (projGrading a) (MvPolynomial.X s)
  have hpt : fst (j y) = cP (gA y) := by
    calc fst (j y) = (j ≫ fst) y := (Scheme.Hom.comp_apply j fst y).symm
      _ = (gA ≫ cP) y := by rw [hJF]
      _ = cP (gA y) := Scheme.Hom.comp_apply gA cP y
  rw [hpt]
  change cP (gA y) ∈ Proj.basicOpen (projGrading a) (MvPolynomial.X s)
  dsimp only [cP]
  rw [← chartProjO1_opensRange a s]
  exact ⟨gA y, rfl⟩

/-- The pulled-back second coordinate `X_t / 1` is nonvanishing on the product chart. -/
theorem incidenceChartOpen_le_Eta_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) :
    incidenceChartOpen a b s t ≤
      (incidenceL2 a b).nonvanishingLocus (incidenceEta a b t) := by
  let j := pairChart a b s t
  let snd := pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let cP := chartProjO1 b t
  let gB := Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t))
  have hJF : j ≫ snd = gB ≫ cP := by
    dsimp only [j, snd, gB, cP]
    exact pairChart_snd a b s t
  have hloc : (incidenceL2 a b).nonvanishingLocus (incidenceEta a b t) =
      snd ⁻¹ᵁ Proj.basicOpen (projGrading b) (MvPolynomial.X t) := by
    rw [incidenceEta_def]
    exact (Scheme.Hom.nonvanishingLocus_pullbackSections
        (M := Proj.twistingSheaf (projGrading b) ((1 : ℕ) : ℤ)) snd (incidenceTwistSection b t)).trans
      (congrArg (fun U => snd ⁻¹ᵁ U) (incidenceTwistSection_nonvanishing b t))
  rw [hloc]
  intro x hx
  have hxU : x ∈ j.opensRange := by
    rw [← incidenceChartOpen_eq_opensRange]
    exact hx
  have hxr : x ∈ Set.range j := by
    simpa [Scheme.Hom.opensRange] using hxU
  obtain ⟨y, rfl⟩ := hxr
  change snd (j y) ∈ Proj.basicOpen (projGrading b) (MvPolynomial.X t)
  have hpt : snd (j y) = cP (gB y) := by
    calc snd (j y) = (j ≫ snd) y := (Scheme.Hom.comp_apply j snd y).symm
      _ = (gB ≫ cP) y := by rw [hJF]
      _ = cP (gB y) := Scheme.Hom.comp_apply gB cP y
  rw [hpt]
  change cP (gB y) ∈ Proj.basicOpen (projGrading b) (MvPolynomial.X t)
  dsimp only [cP]
  rw [← chartProjO1_opensRange b t]
  exact ⟨gB y, rfl⟩

theorem incidenceChartXi_le_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) :
    incidenceChartOpen a b s t ≤
      (incidenceL1 a b).nonvanishingLocus (incidenceChartXi a b s t s) := by
  rw [incidenceChartXi_def, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl (incidenceChartOpen_le_Xi_nonvanishing a b s t)

theorem incidenceChartEta_le_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) :
    incidenceChartOpen a b s t ≤
      (incidenceL2 a b).nonvanishingLocus (incidenceChartEta a b s t t) := by
  rw [incidenceChartEta_def, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl (incidenceChartOpen_le_Eta_nonvanishing a b s t)

/-- The section `X_s / 1` is a basis of the first pullback line bundle over the product
chart. -/
theorem incidenceChartXi_basis (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    ∀ (W : (projPair a b).Opens) (i : W ⟶ incidenceChartOpen a b s t),
      Function.Bijective fun r : Γ(projPair a b, W) ↦
        r • (incidenceL1 a b).presheaf.map i.op (incidenceChartXi a b s t s) := by
  intro W i
  have hiff := (Scheme.Modules.le_nonvanishingLocus_iff
    (incidenceChartXi a b s t s) (𝟙 (incidenceChartOpen a b s t))).mp
    (by simpa using incidenceChartXi_le_nonvanishing a b s t)
  simpa only [Category.comp_id] using hiff W i

/-- The section `X_t / 1` is a basis of the second pullback line bundle over the product
chart. -/
theorem incidenceChartEta_basis (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1)) :
    ∀ (W : (projPair a b).Opens) (i : W ⟶ incidenceChartOpen a b s t),
      Function.Bijective fun r : Γ(projPair a b, W) ↦
        r • (incidenceL2 a b).presheaf.map i.op (incidenceChartEta a b s t t) := by
  intro W i
  have hiff := (Scheme.Modules.le_nonvanishingLocus_iff
    (incidenceChartEta a b s t t) (𝟙 (incidenceChartOpen a b s t))).mp
    (by simpa using incidenceChartEta_le_nonvanishing a b s t)
  simpa only [Category.comp_id] using hiff W i


/-- A module isomorphism applied to the inverse image of a section recovers the section. -/
theorem incidence_iso_inv_apply {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) (s : Γ(N, U)) :
    Scheme.Modules.Hom.app e.hom U (Scheme.Modules.Hom.app e.inv U s) = s := by
  have h := congrArg (fun φ : N ⟶ N => Scheme.Modules.Hom.app φ U s) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- If a section is a basis over an open, so is any positive tensor power. -/
theorem tensorPowSection_basis {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (e : Γ(M, U))
    (he : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map i.op e)
    (n : ℕ) :
    ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦
        r • (TauCeti.tensorPow M n).presheaf.map i.op
          (Scheme.Modules.tensorPowSection e n) :=
  fun W i => Scheme.Modules.bijective_smul_tensorPowSection e he n W i

/-- The tensor product of two basis sections is a basis over the same open. -/
theorem tmulRight_basis {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    (eM : Γ(M, U))
    (hM : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map i.op eM)
    (eN : Γ(N, U))
    (hN : ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦ r • N.presheaf.map i.op eN) :
    ∀ (W : X.Opens) (i : W ⟶ U),
      Function.Bijective fun r : Γ(X, W) ↦
        r • (M ⊗ N).presheaf.map i.op (Scheme.Modules.tmulRight M eN eM) := by
  intro W i
  let eM' : Γ(M, W) := M.presheaf.map i.op eM
  let eN' : Γ(N, W) := N.presheaf.map i.op eN
  have hfun : (fun r : Γ(X, W) ↦
        r • (M ⊗ N).presheaf.map i.op (Scheme.Modules.tmulRight M eN eM)) =
      (Scheme.Modules.tmulRight M eN') ∘ (fun r : Γ(X, W) ↦ r • eM') := by
    funext r
    rw [Function.comp_apply, Scheme.Modules.map_tmulRight]
    exact (LinearMap.map_smul (Scheme.Modules.tmulRight M eN') r eM').symm
  rw [hfun]
  have h1 : Function.Bijective (fun r : Γ(X, W) ↦ r • eM') := hM W i
  have h2 : Function.Bijective (Scheme.Modules.tmulRight M eN') := by
    refine Scheme.Modules.bijective_tmulRight M eN' ?_
    intro W' j
    have hmap : N.presheaf.map j.op eN' = N.presheaf.map (j ≫ i).op eN := by
      dsimp only [eN']
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rw [hmap]
    exact hN W' (j ≫ i)
  exact h2.comp h1

/-- The tensor-power section associated to the chart coordinates `X_s`, `X_t`. -/
noncomputable def incidenceBidegreeTensorBasisSection (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    Γ(TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j, ⊤) :=
  Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
    (Scheme.Modules.tensorPowSection (incidenceEta a b t) j)
    (Scheme.Modules.tensorPowSection (incidenceXi a b s) i)

theorem incidenceBidegreeTensorBasisSection_def (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    incidenceBidegreeTensorBasisSection a b s t i j =
      Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
        (Scheme.Modules.tensorPowSection (incidenceEta a b t) j)
        (Scheme.Modules.tensorPowSection (incidenceXi a b s) i) := by
  unfold incidenceBidegreeTensorBasisSection
  rfl

/-- The basis section of `O(i,j)` over the product chart, obtained from the tensor powers of
the coordinate sections. -/
noncomputable def incidenceBidegreeBasisSection (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    Γ((incidenceBundle a b i j).obj, ⊤) :=
  (incidenceBidegreeIso a b i j).inv.app ⊤
    (incidenceBidegreeTensorBasisSection a b s t i j)

theorem incidenceBidegreeBasisSection_def (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    incidenceBidegreeBasisSection a b s t i j =
      (incidenceBidegreeIso a b i j).inv.app ⊤
        (incidenceBidegreeTensorBasisSection a b s t i j) := by
  unfold incidenceBidegreeBasisSection
  rfl

/-- The restriction of the basis section of `O(i,j)` to the product chart. -/
noncomputable def incidenceChartBasisSection (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    Γ((incidenceBundle a b i j).obj, incidenceChartOpen a b s t) :=
  ((incidenceBundle a b i j).obj).presheaf.map
    (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
    (incidenceBidegreeBasisSection a b s t i j)

theorem incidenceChartBasisSection_def (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    incidenceChartBasisSection a b s t i j =
      ((incidenceBundle a b i j).obj).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
        (incidenceBidegreeBasisSection a b s t i j) := by
  unfold incidenceChartBasisSection
  rfl

theorem incidenceChartOpen_le_tensorPow_Xi_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i : ℕ) :
    incidenceChartOpen a b s t ≤
      (TauCeti.tensorPow (incidenceL1 a b) i).nonvanishingLocus
        (Scheme.Modules.tensorPowSection (incidenceXi a b s) i) := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst i
    have hzero : (TauCeti.tensorPow (incidenceL1 a b) 0).nonvanishingLocus
        (Scheme.Modules.tensorPowSection (incidenceXi a b s) 0) = ⊤ := by
      rw [Scheme.Modules.tensorPowSection_zero]
      change (Scheme.Modules.unit (projPair a b)).nonvanishingLocus
        (show Γ(Scheme.Modules.unit (projPair a b), ⊤) from
          (1 : Γ(projPair a b, ⊤))) = ⊤
      rw [Scheme.Modules.nonvanishingLocus_unit]
      exact Scheme.basicOpen_one (X := projPair a b) (U := ⊤)
    rw [hzero]
    exact le_top
  · rw [Scheme.Modules.nonvanishingLocus_tensorPowSection (M := incidenceL1 a b)
      (incidenceXi a b s) (hk := hi)]
    exact incidenceChartOpen_le_Xi_nonvanishing a b s t

theorem incidenceChartOpen_le_tensorPow_Eta_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (j : ℕ) :
    incidenceChartOpen a b s t ≤
      (TauCeti.tensorPow (incidenceL2 a b) j).nonvanishingLocus
        (Scheme.Modules.tensorPowSection (incidenceEta a b t) j) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst j
    have hzero : (TauCeti.tensorPow (incidenceL2 a b) 0).nonvanishingLocus
        (Scheme.Modules.tensorPowSection (incidenceEta a b t) 0) = ⊤ := by
      rw [Scheme.Modules.tensorPowSection_zero]
      change (Scheme.Modules.unit (projPair a b)).nonvanishingLocus
        (show Γ(Scheme.Modules.unit (projPair a b), ⊤) from
          (1 : Γ(projPair a b, ⊤))) = ⊤
      rw [Scheme.Modules.nonvanishingLocus_unit]
      exact Scheme.basicOpen_one (X := projPair a b) (U := ⊤)
    rw [hzero]
    exact le_top
  · rw [Scheme.Modules.nonvanishingLocus_tensorPowSection (M := incidenceL2 a b)
      (incidenceEta a b t) (hk := hj)]
    exact incidenceChartOpen_le_Eta_nonvanishing a b s t

theorem incidenceChartOpen_le_bidegreeBasisSection_nonvanishing (a b : ℕ)
    (s : Fin (a + 1)) (t : Fin (b + 1)) (i j : ℕ) :
    incidenceChartOpen a b s t ≤
      (incidenceBundle a b i j).obj.nonvanishingLocus
        (incidenceBidegreeBasisSection a b s t i j) := by
  have hTensor : incidenceChartOpen a b s t ≤
      (TauCeti.tensorPow (incidenceL1 a b) i ⊗
        TauCeti.tensorPow (incidenceL2 a b) j).nonvanishingLocus
        (incidenceBidegreeTensorBasisSection a b s t i j) := by
    rw [incidenceBidegreeTensorBasisSection_def]
    rw [Scheme.Modules.nonvanishingLocus_tmulRight]
    exact le_inf (incidenceChartOpen_le_tensorPow_Xi_nonvanishing a b s t i)
      (incidenceChartOpen_le_tensorPow_Eta_nonvanishing a b s t j)
  have hiso := Scheme.Modules.nonvanishingLocus_hom_app
    (incidenceBidegreeIso a b i j) (incidenceBidegreeBasisSection a b s t i j)
  have hhom : (incidenceBidegreeIso a b i j).hom.app ⊤
      (incidenceBidegreeBasisSection a b s t i j) =
      incidenceBidegreeTensorBasisSection a b s t i j :=
    incidence_iso_inv_apply (incidenceBidegreeIso a b i j) ⊤
      (incidenceBidegreeTensorBasisSection a b s t i j)
  rw [← hiso, hhom]
  exact hTensor

theorem incidenceChartBasisSection_nonvanishing (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    incidenceChartOpen a b s t ≤
      (incidenceBundle a b i j).obj.nonvanishingLocus
        (incidenceChartBasisSection a b s t i j) := by
  rw [incidenceChartBasisSection_def, Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl (incidenceChartOpen_le_bidegreeBasisSection_nonvanishing a b s t i j)

theorem incidenceChartBasisSection_basis (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    ∀ (W : (projPair a b).Opens) (k : W ⟶ incidenceChartOpen a b s t),
      Function.Bijective fun r : Γ(projPair a b, W) ↦
        r • (incidenceBundle a b i j).obj.presheaf.map k.op
          (incidenceChartBasisSection a b s t i j) := by
  intro W k
  have hiff := (Scheme.Modules.le_nonvanishingLocus_iff
    (incidenceChartBasisSection a b s t i j) (𝟙 (incidenceChartOpen a b s t))).mp
    (by simpa using incidenceChartBasisSection_nonvanishing a b s t i j)
  simpa only [Category.comp_id] using hiff W k


theorem incidenceChartRingHom_prod_left (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : ℕ) (α : Fin i → Fin (a + 1)) :
    (∏ r : Fin i,
        incidenceChartRingHom a b s t
          (pairChartInclLeft a b s t (chartCoord a s (α r)))) =
      incidenceChartRingHom a b s t
        (∏ r : Fin i, pairChartInclLeft a b s t (chartCoord a s (α r))) := by
  rw [map_prod]

theorem incidenceChartRingHom_prod_right (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (j : ℕ) (β : Fin j → Fin (b + 1)) :
    (∏ r : Fin j,
        incidenceChartRingHom a b s t
          (pairChartInclRight a b s t (chartCoord b t (β r)))) =
      incidenceChartRingHom a b s t
        (∏ r : Fin j, pairChartInclRight a b s t (chartCoord b t (β r))) := by
  rw [map_prod]

theorem tensorPowTuple_chartXi (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (i : ℕ) (α : Fin i → Fin (a + 1)) :
    tensorPowTuple (incidenceL1 a b) i
        (fun r => incidenceChartXi a b s t (α r)) =
      (∏ r : Fin i,
          incidenceChartRingHom a b s t
            (pairChartInclLeft a b s t (chartCoord a s (α r)))) •
        Scheme.Modules.tensorPowSection (incidenceChartXi a b s t s) i := by
  have hfun : (fun r : Fin i => incidenceChartXi a b s t (α r)) =
      fun r : Fin i =>
        incidenceChartRingHom a b s t
          (pairChartInclLeft a b s t (chartCoord a s (α r))) •
          incidenceChartXi a b s t s := by
    funext r
    exact incidenceChartXi_restrict_chart a b s t (α r)
  rw [hfun]
  exact tensorPowTuple_smul (incidenceL1 a b) i
    (fun r : Fin i =>
      incidenceChartRingHom a b s t
        (pairChartInclLeft a b s t (chartCoord a s (α r))))
    (incidenceChartXi a b s t s)

theorem tensorPowTuple_chartEta (a b : ℕ) (s : Fin (a + 1)) (t : Fin (b + 1))
    (j : ℕ) (β : Fin j → Fin (b + 1)) :
    tensorPowTuple (incidenceL2 a b) j
        (fun r => incidenceChartEta a b s t (β r)) =
      (∏ r : Fin j,
          incidenceChartRingHom a b s t
            (pairChartInclRight a b s t (chartCoord b t (β r)))) •
        Scheme.Modules.tensorPowSection (incidenceChartEta a b s t t) j := by
  have hfun : (fun r : Fin j => incidenceChartEta a b s t (β r)) =
      fun r : Fin j =>
        incidenceChartRingHom a b s t
          (pairChartInclRight a b s t (chartCoord b t (β r))) •
          incidenceChartEta a b s t t := by
    funext r
    exact incidenceChartEta_restrict_chart a b s t (β r)
  rw [hfun]
  exact tensorPowTuple_smul (incidenceL2 a b) j
    (fun r : Fin j =>
      incidenceChartRingHom a b s t
        (pairChartInclRight a b s t (chartCoord b t (β r))))
    (incidenceChartEta a b s t t)

theorem incidenceBidegreeTensorBasisSection_restrict_chart (a b : ℕ) (s : Fin (a + 1))
    (t : Fin (b + 1)) (i j : ℕ) :
    (TauCeti.tensorPow (incidenceL1 a b) i ⊗
        TauCeti.tensorPow (incidenceL2 a b) j).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
        (incidenceBidegreeTensorBasisSection a b s t i j) =
      Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
        (Scheme.Modules.tensorPowSection (incidenceChartEta a b s t t) j)
        (Scheme.Modules.tensorPowSection (incidenceChartXi a b s t s) i) := by
  rw [incidenceBidegreeTensorBasisSection_def, Scheme.Modules.map_tmulRight]
  rw [Scheme.Modules.map_tensorPowSection, Scheme.Modules.map_tensorPowSection]
  rfl

theorem incidenceBidegreeSectionMono_restrict_chart (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (s : Fin (a + 1)) (t : Fin (b + 1)) (i j : ℕ) (hij : i + j = 3) :
    (TauCeti.tensorPow (incidenceL1 a b) i ⊗
        TauCeti.tensorPow (incidenceL2 a b) j).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
        (incidenceBidegreeSectionMono a b F hhom M N i j hij) =
      ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
        incidenceChartRingHom a b s t
          (algebraMap ℂ (pairChartRing a b s t)
              (incidenceCoeff a b F hhom M N i j hij α β) *
            ((∏ r : Fin i, pairChartInclLeft a b s t (chartCoord a s (α r))) *
              ∏ r : Fin j, pairChartInclRight a b s t (chartCoord b t (β r)))) •
          Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
            (Scheme.Modules.tensorPowSection (incidenceChartEta a b s t t) j)
            (Scheme.Modules.tensorPowSection (incidenceChartXi a b s t s) i) := by
  classical
  rw [incidenceBidegreeSectionMono_def]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [incidenceBaseFun_smul_res a b
    (TauCeti.tensorPow (incidenceL1 a b) i ⊗ TauCeti.tensorPow (incidenceL2 a b) j)
    (le_top : incidenceChartOpen a b s t ≤ ⊤)
    (incidenceCoeff a b F hhom M N i j hij α β)]
  rw [Scheme.Modules.map_tmulRight]
  have hxi : (TauCeti.tensorPow (incidenceL1 a b) i).presheaf.map
      (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
      (tensorPowTuple (incidenceL1 a b) i (fun r => incidenceXi a b (α r))) =
      tensorPowTuple (incidenceL1 a b) i
        (fun r => incidenceChartXi a b s t (α r)) := by
    rw [tensorPowTuple_map]
    rfl
  have heta : (TauCeti.tensorPow (incidenceL2 a b) j).presheaf.map
      (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
      (tensorPowTuple (incidenceL2 a b) j (fun r => incidenceEta a b (β r))) =
      tensorPowTuple (incidenceL2 a b) j
        (fun r => incidenceChartEta a b s t (β r)) := by
    rw [tensorPowTuple_map]
    rfl
  rw [hxi, heta]
  rw [tensorPowTuple_chartEta a b s t j β, tensorPowTuple_chartXi a b s t i α]
  rw [Scheme.Modules.tmulRight_smul, LinearMap.map_smul, smul_smul]
  rw [incidenceChartRingHom_prod_left a b s t i α,
    incidenceChartRingHom_prod_right a b s t j β]
  rw [← incidenceChartRingHom_algebraMap a b s t
    (incidenceCoeff a b F hhom M N i j hij α β)]
  rw [smul_smul]
  rw [← map_mul, ← map_mul]
  congr 1
  ring


/-- The restriction of the bidegree section to the product chart, expanded in the chart basis
section. -/
theorem incidenceBidegreeSection_restrict_chart (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (s : Fin (a + 1)) (t : Fin (b + 1)) (i j : ℕ) (hij : i + j = 3) :
    ((incidenceBundle a b i j).obj).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
        (incidenceBidegreeSection a b F hhom M N i j hij) =
      ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
        incidenceChartRingHom a b s t
          (algebraMap ℂ (pairChartRing a b s t)
              (incidenceCoeff a b F hhom M N i j hij α β) *
            ((∏ r : Fin i, pairChartInclLeft a b s t (chartCoord a s (α r))) *
              ∏ r : Fin j, pairChartInclRight a b s t (chartCoord b t (β r)))) •
          incidenceChartBasisSection a b s t i j := by
  classical
  let U := incidenceChartOpen a b s t
  let e := incidenceBidegreeIso a b i j
  let mono := incidenceBidegreeSectionMono a b F hhom M N i j hij
  let hL : U ⟶ ⊤ := homOfLE (le_top : U ≤ ⊤)
  let RHS : Γ((incidenceBundle a b i j).obj, U) :=
    ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
      incidenceChartRingHom a b s t
        (algebraMap ℂ (pairChartRing a b s t)
            (incidenceCoeff a b F hhom M N i j hij α β) *
          ((∏ r : Fin i, pairChartInclLeft a b s t (chartCoord a s (α r))) *
            ∏ r : Fin j, pairChartInclRight a b s t (chartCoord b t (β r)))) •
        incidenceChartBasisSection a b s t i j
  let basisTensorChart :
      Γ(TauCeti.tensorPow (incidenceL1 a b) i ⊗
          TauCeti.tensorPow (incidenceL2 a b) j, U) :=
    Scheme.Modules.tmulRight (TauCeti.tensorPow (incidenceL1 a b) i)
      (Scheme.Modules.tensorPowSection (incidenceChartEta a b s t t) j)
      (Scheme.Modules.tensorPowSection (incidenceChartXi a b s t s) i)
  change ((incidenceBundle a b i j).obj).presheaf.map hL.op
      (incidenceBidegreeSection a b F hhom M N i j hij) = RHS
  have hbasis_iso : Scheme.Modules.Hom.app e.hom U
      (incidenceChartBasisSection a b s t i j) = basisTensorChart := by
    rw [incidenceChartBasisSection_def]
    rw [Scheme.Modules.Hom.naturality_apply]
    rw [incidenceBidegreeBasisSection_def]
    rw [incidence_iso_inv_apply e ⊤
      (incidenceBidegreeTensorBasisSection a b s t i j)]
    exact incidenceBidegreeTensorBasisSection_restrict_chart a b s t i j
  have hRHS : Scheme.Modules.Hom.app e.hom U RHS =
      (TauCeti.tensorPow (incidenceL1 a b) i ⊗
        TauCeti.tensorPow (incidenceL2 a b) j).presheaf.map hL.op mono := by
    dsimp only [RHS, mono]
    simp only [map_sum, Scheme.Modules.Hom.app_smul, hbasis_iso]
    rw [incidenceBidegreeSectionMono_restrict_chart a b F hhom M N s t i j hij]
  apply (incidence_bijective_app_of_iso e U).injective
  change Scheme.Modules.Hom.app e.hom U
      (((incidenceBundle a b i j).obj).presheaf.map hL.op
        (incidenceBidegreeSection a b F hhom M N i j hij)) =
    Scheme.Modules.Hom.app e.hom U RHS
  rw [Scheme.Modules.Hom.naturality_apply, incidenceBidegreeSection_hom]
  exact hRHS.symm


/-- The chart expansion of the bidegree section as a single multiple of the chart basis
section, with the scalar the pulled-back binary-form coefficient. -/
theorem incidenceBidegreeSection_restrict_chart_coeff (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (s : Fin (a + 1)) (t : Fin (b + 1)) (i j : ℕ) (hij : i + j = 3) :
    ((incidenceBundle a b i j).obj).presheaf.map
        (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
        (incidenceBidegreeSection a b F hhom M N i j hij) =
      incidenceChartRingHom a b s t
        (binCoeff a b F (pairChartRing a b s t)
          (fun ι => algebraMap ℂ (pairChartRing a b s t)
            (incidenceX0 a b M N ι))
          (fun p => pairChartInclLeft a b s t (chartCoord a s p))
          (fun q => pairChartInclRight a b s t (chartCoord b t q)) j) •
        incidenceChartBasisSection a b s t i j := by
  classical
  rw [incidenceBidegreeSection_restrict_chart a b F hhom M N s t i j hij]
  simp only [← Finset.sum_smul]
  rw [incidenceCoeff_spec a b F hhom M N i j hij (pairChartRing a b s t)
    (fun p => pairChartInclLeft a b s t (chartCoord a s p))
    (fun q => pairChartInclRight a b s t (chartCoord b t q))]
  simp only [map_sum]

end HodgeAtoms
