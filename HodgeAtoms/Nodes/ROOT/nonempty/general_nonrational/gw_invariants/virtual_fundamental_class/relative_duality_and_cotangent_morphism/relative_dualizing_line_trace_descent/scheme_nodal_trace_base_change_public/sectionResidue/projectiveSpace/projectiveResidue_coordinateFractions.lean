module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- For the full standard chart with coordinate ratio equations cutting out the section, the other opens miss the section, the ratios are units on the indicated pairwise intersections and the differential wedge in the canonical twist equals the coordinate product times the reciprocal cochain with chart sign on the full intersection. -/
theorem projectiveResidue_coordinateFractions {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)))
    (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
    (hk : IsIso k)
    (hcoord : 
        let H := homogeneousSubmodule R M
        let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up i))
        let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
        let y (i : Fin n) := (Proj.awayToSection H (x j.down))
          (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _))
        a ''ᵁ ⊤ = Proj.basicOpen H (x j.down) ∧ ∀ i, HEq (affineChartSection a (g i)) (y i)) :
    let A := homogeneousSubmodule R M
    let U (i : ULift.{u} (Fin (n + 1))) := Proj.basicOpen A (SymmetricAlgebra.ι R M (b i))
    let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let K := (strictMonoCechComplexFunctor U).obj P
    ∀ (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n),
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        ∀ x : (∏ᶜ fun j ↦ U (a.val j) : (Proj A).Opens),
        ∀ hx : (∏ i, SymmetricAlgebra.ι R M (b i)) ∈ pc[x.1],
        ((show Γ(F, ∏ᶜ fun j ↦ U (a.val j)) from
            (strictMonoCechComplexπ U P a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
          Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) →
      let V := a ''ᵁ ⊤
      let y := fun i => affineChartSection a (g i)
      let t := ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g))
      V = U j ∧
      (∀ l, l ≠ j → σ ⁻¹ᵁ U l = ⊥) ∧
      (∀ (i : Fin n) (W : (Proj A).Opens) (h : W ≤ V), W ≤ U (ULift.up (j.down.succAbove i)) →
        IsUnit ((Proj A).presheaf.map (homOfLE h).op (y i))) ∧
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        let W := ∏ᶜ fun l ↦ U (a.val l)
        ∀ h : W ≤ V, F.presheaf.map (homOfLE h).op t =
          ((-1 : ℤ) ^ j.down.val) • ((∏ i, (Proj A).presheaf.map (homOfLE h).op (y i)) •
            (show Γ(F, W) from (strictMonoCechComplexπ U P a) (z (ULift.up 1))))) := by
  intro H U F P K z hz V y t
  let x (i : Fin (n + 1)) : _root_.SymmetricAlgebra R M := SymmetricAlgebra.ι R M (b (ULift.up i))
  have hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
  let y₀ (i : Fin n) : Γ(Proj H, U j) :=
    (Proj.awayToSection H (x j.down))
      (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _))
  have hV : V = U j := hcoord.1
  have hy_heq : ∀ i : Fin n, HEq (y i) (y₀ i) := hcoord.2
  have hres_y : ∀ (i : Fin n) (W : (Proj H).Opens) (h : W ≤ V),
      (Proj H).presheaf.map (homOfLE h).op (y i) =
        (Proj H).presheaf.map (homOfLE (h.trans hV.le)).op (y₀ i) := by
    intro i W h
    have haux : ∀ {U₁ U₂ : (Proj H).Opens} (hU : U₁ = U₂)
        (s₁ : Γ(Proj H, U₁)) (s₂ : Γ(Proj H, U₂)) (_ : HEq s₁ s₂)
        (h₁ : W ≤ U₁) (h₂ : W ≤ U₂),
        (Proj H).presheaf.map (homOfLE h₁).op s₁ = (Proj H).presheaf.map (homOfLE h₂).op s₂ := by
      rintro U₁ _ rfl s₁ _ hs h₁ h₂
      cases hs
      rfl
    exact haux hV (y i) (y₀ i) (hy_heq i) h (h.trans hV.le)
  have hunit : ∀ (i : Fin n) (W : (Proj H).Opens) (h : W ≤ V),
      W ≤ U (ULift.up (j.down.succAbove i)) →
      IsUnit ((Proj H).presheaf.map (homOfLE h).op (y i)) := by
    intro i W h hWl
    rw [hres_y i W h]
    let l := j.down.succAbove i
    let z₀ : Γ(Proj H, U (ULift.up l)) :=
      (Proj.awayToSection H (x l))
        (HomogeneousLocalization.Away.mk H (hx l) 1 (x j.down) (by simpa using hx _))
    refine isUnit_iff_exists_inv.2 ⟨(Proj H).presheaf.map (homOfLE hWl).op z₀, ?_⟩
    apply Proj.ext
    funext pt
    apply HomogeneousLocalization.val_injective
    change (((Proj H).presheaf.map (homOfLE (h.trans hV.le)).op (y₀ i)).val pt *
        ((Proj H).presheaf.map (homOfLE hWl).op z₀).val pt).val =
      (1 : HomogeneousLocalization H pc[pt.1]).val
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
    change ((y₀ i).val ⟨pt.1, (h.trans hV.le) pt.2⟩).val *
        (z₀.val ⟨pt.1, hWl pt.2⟩).val = 1
    have h1 : ((y₀ i).val ⟨pt.1, (h.trans hV.le) pt.2⟩).val =
        Localization.mk (x l) ⟨x j.down ^ 1, by rw [pow_one]; exact (h.trans hV.le) pt.2⟩ :=
      Proj.val_awayToSection_mk_apply (hx j.down) 1 (x l) (by simpa using hx _)
        ⟨pt.1, (h.trans hV.le) pt.2⟩
    have h2 : (z₀.val ⟨pt.1, hWl pt.2⟩).val =
        Localization.mk (x j.down) ⟨x l ^ 1, by rw [pow_one]; exact hWl pt.2⟩ :=
      Proj.val_awayToSection_mk_apply (hx l) 1 (x j.down) (by simpa using hx _)
        ⟨pt.1, hWl pt.2⟩
    rw [h1, h2, Localization.mk_mul, ← Localization.mk_one]
    refine Localization.mk_eq_mk_iff.2 (Localization.r_of_eq ?_)
    change (1 : _root_.SymmetricAlgebra R M) * (x l * x j.down) = (x j.down ^ 1 * x l ^ 1) * 1
    ring
  have hmiss : ∀ l, l ≠ j → σ ⁻¹ᵁ U l = ⊥ := by
    intro l hl
    rw [eq_bot_iff]
    intro p hp
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := l.down) (y := j.down)
      (fun h => hl (ULift.down_injective h))
    have hUl : U l = U (ULift.up (j.down.succAbove i)) := by
      congr 1
      exact ULift.down_injective hi.symm
    let q : V[A, g] := inv k p
    have hkq : k q = p := by
      change (inv k ≫ k) p = p
      rw [IsIso.inv_hom_id]
      rfl
    have hσp : (quot[A, g] ≫ a) q = σ p := by
      rw [← hkq]
      exact (congrFun (congrArg (fun f : V[A, g] ⟶ Proj H => (f : V[A, g] → Proj H)) sq.w) q).symm
    let W : (Proj H).Opens := V ⊓ U l
    have hqW : (quot[A, g] ≫ a) q ∈ W := by
      rw [hσp]
      exact ⟨hV.symm ▸ hj p, hp⟩
    let W' : (V[A, g]).Opens := (quot[A, g] ≫ a) ⁻¹ᵁ W
    have hqW' : q ∈ W' := hqW
    have hu : IsUnit ((Proj H).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op (y i)) :=
      hunit i W inf_le_left (hUl ▸ inf_le_right)
    have hu' : IsUnit ((quot[A, g] ≫ a).app W
        ((Proj H).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op (y i))) :=
      hu.map ((quot[A, g] ≫ a).app W).hom
    have hle_a : (⊤ : (Spec A).Opens) ≤ a ⁻¹ᵁ V := (a.preimage_image_eq ⊤).ge
    have hle_q : (⊤ : (V[A, g]).Opens) ≤ quot[A, g] ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hle_top : (⊤ : (V[A, g]).Opens) ≤ (quot[A, g] ≫ a) ⁻¹ᵁ V := fun _ _ => hle_a trivial
    have hzero_top : (quot[A, g] ≫ a).appLE V ⊤ hle_top (y i) = 0 := by
      rw [← Scheme.Hom.appLE_comp_appLE quot[A, g] a V ⊤ ⊤ hle_a hle_q,
        ConcreteCategory.comp_apply]
      have ha_yi : a.appLE V ⊤ hle_a (y i) = (Scheme.ΓSpecIso A).inv (g i) := by
        dsimp only [y, V]
        rw [affineChartSection_eq, Iso.trans_inv, ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply, Scheme.Hom.appIso_inv_appLE]
        change (Spec A).presheaf.map (𝟙 (op ⊤)) ((Scheme.ΓSpecIso A).inv (g i)) = _
        rw [CategoryTheory.Functor.map_id]
        rfl
      rw [ha_yi]
      have happTop : quot[A, g].appLE ⊤ ⊤ hle_q = quot[A, g].appTop := by
        change quot[A, g].app ⊤ ≫ (V[A, g]).presheaf.map (𝟙 (op (quot[A, g] ⁻¹ᵁ ⊤))) =
          quot[A, g].app ⊤
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [happTop]
      let I := Ideal.span (Set.range (dotProductEquiv A (Fin n) g))
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I)))
        ((Scheme.ΓSpecIso A).inv (g i))
      simp only [ConcreteCategory.comp_apply] at hnat
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of ↑A)).hom ((Scheme.ΓSpecIso A).inv (g i)) = g i :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).inv_hom_id (g i)
      rw [hinv] at hnat
      have hgi : (Ideal.Quotient.mk I) (g i) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Ideal.subset_span ⟨Pi.single i 1, ?_⟩
        simp [dotProductEquiv_apply_apply]
      have hnat' : (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).hom
          (quot[A, g].appTop ((Scheme.ΓSpecIso A).inv (g i))) = 0 := by
        simpa [I, hgi] using hnat
      have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).inv hnat'
      have h3 := (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ I))).hom_inv_id
        (quot[A, g].appTop ((Scheme.ΓSpecIso A).inv (g i)))).symm
      simpa [ConcreteCategory.comp_apply] using h3.trans h2
    have hzero : (quot[A, g] ≫ a).app W
        ((Proj H).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op (y i)) = 0 := by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
      have hstep : (quot[A, g] ≫ a).appLE V W' (le_top.trans hle_top) =
          (quot[A, g] ≫ a).appLE V ⊤ hle_top ≫ (V[A, g]).presheaf.map (homOfLE le_top).op :=
        (Scheme.Hom.appLE_map (quot[A, g] ≫ a) hle_top (homOfLE (le_top : W' ≤ ⊤)).op).symm
      rw [hstep, ConcreteCategory.comp_apply, hzero_top, map_zero]
    rw [hzero] at hu'
    have h0 : IsUnit (((V[A, g]).presheaf.germ W' q hqW').hom 0) :=
      hu'.map ((V[A, g]).presheaf.germ W' q hqW').hom
    rw [map_zero] at h0
    exact not_isUnit_zero h0
  refine ⟨hV, hmiss, hunit, ?_⟩
  intro a' W h
  let e := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  have he := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose_spec j.down
  dsimp only at he
  let p := projToSpec R M
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj (Spec (CommRingCat.of R)).sheaf ⟶
      (Proj H).sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Spec (CommRingCat.of R)).sheaf (Proj H).sheaf).symm ⟨p.c⟩
  let ω := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
  let sheafify := PresheafOfModules.sheafificationAdjunction (𝟙 (Proj H).ringCatSheaf.obj)
  let Ω := (PresheafOfModules.sheafification (𝟙 (Proj H).ringCatSheaf.obj)).obj ω
  let d := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
    (sheafify.unit.app ω)
  have hwedge_transport : ∀ {U₁ U₂ : (Proj H).Opens} (hU : U₁ = U₂)
      (s₁ : Fin n → Γ(Proj H, U₁)) (s₂ : Fin n → Γ(Proj H, U₂))
      (_ : ∀ i, HEq (s₁ i) (s₂ i))
      (h₁ : W ≤ U₁) (h₂ : W ≤ U₂),
      F.presheaf.map (homOfLE h₁).op
        (e.hom.val.app (op U₁) (SheafOfModules.exteriorPowerMk (R := (Proj H).sheaf)
          Ω (op U₁) (fun i => d.d (X := op U₁) (s₁ i)))) =
      F.presheaf.map (homOfLE h₂).op
        (e.hom.val.app (op U₂) (SheafOfModules.exteriorPowerMk (R := (Proj H).sheaf)
          Ω (op U₂) (fun i => d.d (X := op U₂) (s₂ i)))) := by
    rintro U₁ _ rfl s₁ s₂ hs h₁ h₂
    have hs' : s₁ = s₂ := funext fun i => eq_of_heq (hs i)
    subst hs'
    rfl
  have ht_eq : F.presheaf.map (homOfLE h).op t =
      ((-1 : ℤ) ^ j.down.val) • F.presheaf.map (homOfLE (h.trans hV.le)).op
        (Proj.twistingSheaf.const (𝒜 := H) (n := -(n + 1 : ℤ))
          (i := n + 1) (j := 0) (by push_cast; omega) 1 (x j.down ^ (n + 1))
          SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) (hx j.down))
          (U j) (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])) := by
    have h1 := hwedge_transport hV y y₀ hy_heq h (h.trans hV.le)
    have h2 : SheafOfModules.exteriorPowerMk (R := (Proj H).sheaf) Ω (op (U j))
        (fun i => d.d (X := op (U j)) (y₀ i)) =
        (SheafOfModules.exteriorPowerIso n Ω).inv.val.app (op (U j))
          (((PresheafOfModules.sheafificationAdjunction (𝟙 (Proj H).ringCatSheaf.obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower n).obj Ω.val)).app (op (U j))
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := (Proj H).presheaf) Ω.val (op (U j)))
                (fun i => d.d (X := op (U j)) (y₀ i)))) :=
      SheafOfModules.exteriorPowerMk_def (R := (Proj H).sheaf) Ω (op (U j)) _
    change F.presheaf.map (homOfLE h).op
        (e.hom.val.app (op V) (affineChartWedge (projToSpec R M) a g)) = _
    simp_rw [affineChartWedge_eq, affineChartDifferential_eq]
    refine h1.trans ?_
    rw [h2, he, map_zsmul]
  rw [ht_eq]
  congr 1
  apply Proj.twistingSheaf.ext
  intro pt
  rw [Proj.twistingSheaf.res_apply, Proj.twistingSheaf.const_apply, Proj.twistingSheaf.smul_apply]
  have ha' : Function.Surjective a'.val := by
    have hsurj := Finite.surjective_of_injective (f := fun l ↦ (a'.val l).down)
      (ULift.down_injective.comp a'.property.injective)
    intro i
    obtain ⟨l, hl⟩ := hsurj i.down
    exact ⟨l, ULift.down_injective hl⟩
  have hpt_mem (i : ULift.{u} (Fin (n + 1))) : SymmetricAlgebra.ι R M (b i) ∈ pc[pt.1] := by
    obtain ⟨l, rfl⟩ := ha' i
    exact (Limits.Pi.π (fun l ↦ U (a'.val l)) l).le pt.2
  have hx_prod : (∏ i, SymmetricAlgebra.ι R M (b i)) ∈ pc[pt.1] :=
    Submonoid.prod_mem _ fun i _ => hpt_mem i
  rw [hz a' pt hx_prod]
  have hval_prod : ∀ (s : Finset (Fin n)) (f : Fin n → Γ(Proj H, W)),
      ((∏ i ∈ s, f i).val pt).val = ∏ i ∈ s, ((f i).val pt).val := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      change (1 : HomogeneousLocalization H pc[pt.1]).val = 1
      exact HomogeneousLocalization.val_one
    | insert a₀ s ha₀ ih =>
      rw [Finset.prod_insert ha₀, Finset.prod_insert ha₀]
      change ((f a₀).val pt * (∏ x ∈ s, f x).val pt).val = _
      rw [HomogeneousLocalization.val_mul, ih]
  have hval_yi (i : Fin n) :
      (((Proj H).presheaf.map (homOfLE h).op (y i)).val pt).val =
        Localization.mk (x (j.down.succAbove i))
          (⟨x j.down ^ 1, by rw [pow_one]; exact hpt_mem j⟩ : pc[pt.1]) := by
    rw [hres_y i W h]
    exact Proj.val_awayToSection_mk_apply (hx j.down) 1 (x (j.down.succAbove i))
      (by simpa using hx _) ⟨pt.1, (h.trans hV.le) pt.2⟩
  rw [hval_prod, Finset.prod_congr rfl fun i _ => hval_yi i, Localization.mk_prod,
    Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.2 (Localization.r_of_eq ?_)
  dsimp only
  rw [Submonoid.coe_mul, Submonoid.coe_finsetProd]
  dsimp only
  have hprod_ulift : (∏ i : ULift.{u} (Fin (n + 1)), SymmetricAlgebra.ι R M (b i)) =
      ∏ l : Fin (n + 1), x l :=
    Fintype.prod_equiv Equiv.ulift _ _ fun _ => rfl
  rw [hprod_ulift, Fin.prod_univ_succAbove x j.down]
  simp only [pow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ]
  ring

end HodgeAtoms
