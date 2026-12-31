module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Descent.InvariantOpenAlongFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.DescentFullyFaithful
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveChart
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleSectionComplement
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale chart at a smooth point where the section `δ` meets a marking `μ` in the same
fibre of the family: an affine étale neighbourhood `Spec A` of the base point `s` and an
étale `A[x]`-chart `U` of the curve in which `δ` is the section `x = a` and the marking `μ` is
the section `x = 0`. -/
theorem exists_etale_markedChart_section {C S : Scheme.{u}} {f : C ⟶ S}
    [TauCeti.AlgebraicGeometry.PrestableFamily f]
    {δ μ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (hμ : μ ≫ f = 𝟙 S)
    (hδ_closed : IsClosedImmersion δ) (hμ_closed : IsClosedImmersion μ)
    (s : S) (hmeet : δ s = μ s) (hsm : δ s ∈ f.smoothLocus) :
    ∃ (A : Type u) (_ : CommRing A) (base : Spec (.of A) ⟶ S)
      (_ : Etale base) (a : A),
      s ∈ Set.range base.base ∧
      ∃ (U : Scheme.{u}) (toSource : U ⟶ C)
        (toChart : U ⟶ 𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of A)))
        (lift liftMark : Spec (.of A) ⟶ U),
        Etale toSource ∧ Etale toChart ∧
        toSource ≫ f =
          toChart ≫ (𝔸(ULift.{u} (Fin (0 + 1)); Spec (.of A)) ↘ Spec (.of A)) ≫ base ∧
        δ s ∈ Set.range toSource.base ∧
        lift ≫ toSource = base ≫ δ ∧
        liftMark ≫ toSource = base ≫ μ ∧
        IsPullback lift base toSource δ ∧
        IsPullback liftMark base toSource μ ∧
        IsPullback lift (𝟙 (Spec (.of A))) toChart
          (AffineSpace.homOfVector (𝟙 (Spec (.of A)))
            (fun _ ↦ (Scheme.ΓSpecIso (.of A)).inv a)) ∧
        IsPullback liftMark (𝟙 (Spec (.of A))) toChart
          (AffineSpace.homOfVector (𝟙 (Spec (.of A))) (fun _ ↦ 0)) := by
  classical
  -- The smooth locus of the family, as a scheme over `S`.
  let Cs : C.Opens := f.smoothLocus
  let g : Cs.toScheme ⟶ S := Cs.ι ≫ f
  haveI : SmoothOfRelativeDimension 1 g := by
    dsimp only [g, Cs]
    infer_instance
  -- The marked divisor, as a closed subscheme of the smooth locus.
  let i : (μ ⁻¹ᵁ Cs).toScheme ⟶ Cs.toScheme := μ ∣_ Cs
  haveI : IsClosedImmersion i := inferInstance
  have hi_g : i ≫ g = (μ ⁻¹ᵁ Cs).ι := by
    change (μ ∣_ Cs) ≫ (Cs.ι ≫ f) = (μ ⁻¹ᵁ Cs).ι
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hμ, Category.comp_id]
  haveI : Etale (i ≫ g) := by
    rw [hi_g]
    infer_instance
  -- A point of the marked divisor over `s`.
  have hsm' : μ s ∈ Cs := hmeet ▸ hsm
  let z : (μ ⁻¹ᵁ Cs).toScheme := ⟨s, hsm'⟩
  -- The étale chart along the marked divisor.
  obtain ⟨V, hv, π, q, hπet, hππ, hPU⟩ :=
    Stacks.EtaleCohomology.Purity.exists_etale_affineLine_chart g i z
  -- The chart maps to the curve.
  let sourceV : V.toScheme ⟶ C := V.ι ≫ Cs.ι
  haveI : Etale sourceV := by
    dsimp only [sourceV]
    infer_instance
  have hSourceV_f : sourceV ≫ f = V.ι ≫ g := by
    change (V.ι ≫ Cs.ι) ≫ f = V.ι ≫ (Cs.ι ≫ f)
    rw [Category.assoc]
  haveI : Etale (V.ι ≫ Cs.ι) := by
    infer_instance
  -- For a point of the marked divisor, the chart point maps into `μ`.
  have hI : i ≫ Cs.ι = (μ ⁻¹ᵁ Cs).ι ≫ μ := morphismRestrict_ι μ Cs
  have hzC : ∀ y : (μ ⁻¹ᵁ Cs).toScheme, Cs.ι (i.base y) = μ y.val := by
    intro y
    have hcomp : (i ≫ Cs.ι) y = Cs.ι (i.base y) := Scheme.Hom.comp_apply i Cs.ι y
    rw [hI, Scheme.Hom.comp_apply] at hcomp
    exact hcomp.symm
  -- The marked point of the chart, lying over `δ s`.
  have hvsrc : sourceV ⟨i.base z, hv⟩ = μ s := by
    have h : sourceV ⟨i.base z, hv⟩ = Cs.ι (i.base z) := by
      show Cs.ι (V.ι ⟨i.base z, hv⟩) = Cs.ι (i.base z)
      rw [show V.ι ⟨i.base z, hv⟩ = i.base z from rfl]
    rw [h, hzC]
  have hv0 : sourceV ⟨i.base z, hv⟩ = δ s := by
    rw [hvsrc, hmeet]
  obtain ⟨pt, hpt⟩ := Scheme.Pullback.exists_preimage_pullback (f := sourceV) (g := δ)
    ⟨i.base z, hv⟩ s hv0
  -- Work inside the preimage of the smooth marked locus.
  -- The image of the marked chart is an open of `C` containing the marked point; shrinking
  -- into it lets the marked section of the base lift through the chart.
  let O : S.Opens := δ ⁻¹ᵁ Cs ⊓ μ ⁻¹ᵁ Cs ⊓ μ ⁻¹ᵁ sourceV.opensRange
  have hmuVi : μ s ∈ sourceV.opensRange := ⟨⟨i.base z, hv⟩, hvsrc⟩
  have hsO : s ∈ O := by
    refine ⟨⟨hsm, ?_⟩, hmuVi⟩
    show μ s ∈ Cs
    rw [← hmeet]
    exact hsm
  -- The preimage of the section in the marked chart, as a scheme étale over `S`.
  let W : Scheme.{u} := pullback sourceV δ
  let wFst : W ⟶ V.toScheme := pullback.fst sourceV δ
  let wSnd : W ⟶ S := pullback.snd sourceV δ
  have hWcomm : wFst ≫ sourceV = wSnd ≫ δ := pullback.condition
  haveI : Etale wSnd := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback sourceV δ) (inferInstance : Etale sourceV)
  -- An affine open of the marked preimage mapping into `O`.
  obtain ⟨_, ⟨T, hTaff, rfl⟩, hwTpt, hwT⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open
      (show pt ∈ (wSnd ⁻¹ᵁ O : Set W) from by
        have hq : wSnd pt ∈ O := by
          rw [hpt.2]
          exact hsO
        exact hq)
      (wSnd ⁻¹ᵁ O).isOpen
  let Tsch : Scheme.{u} := AlgebraicGeometry.Scheme.Opens.toScheme T
  haveI : IsAffine Tsch := hTaff
  let iT : Tsch ⟶ W := AlgebraicGeometry.Scheme.Opens.ι T
  haveI : Etale iT := inferInstance
  let TtoS : Tsch ⟶ S := iT ≫ wSnd
  haveI : Etale TtoS := by
    dsimp only [TtoS]
    infer_instance
  let TtoV : Tsch ⟶ V.toScheme := iT ≫ wFst
  let A : Type u := ToType (Γ(Tsch, ⊤))
  let eT : Tsch ≅ Spec (.of A) := Scheme.isoSpec Tsch
  let Tbase : Spec (.of A) ⟶ S := eT.inv ≫ TtoS
  haveI : Etale Tbase := by
    dsimp only [Tbase]
    infer_instance
  have hs_mem : s ∈ Set.range Tbase.base := by
    refine ⟨eT.hom ⟨pt, hwTpt⟩, ?_⟩
    change TtoS (eT.inv (eT.hom ⟨pt, hwTpt⟩)) = s
    have hinv : eT.inv (eT.hom ⟨pt, hwTpt⟩) = ⟨pt, hwTpt⟩ := by
      have h : (eT.hom ≫ eT.inv) ⟨pt, hwTpt⟩ = ⟨pt, hwTpt⟩ := by
        rw [eT.hom_inv_id]
        rfl
      exact (Scheme.Hom.comp_apply eT.hom eT.inv ⟨pt, hwTpt⟩).symm.trans h
    rw [hinv]
    change wSnd (iT ⟨pt, hwTpt⟩) = s
    rw [show iT ⟨pt, hwTpt⟩ = pt from rfl]
    exact hpt.2
  have hRangeO : Set.range Tbase.base ⊆ (O : Set S) := by
    rintro x ⟨t, rfl⟩
    have h1 : wSnd (eT.inv t).1 ∈ O := hwT (eT.inv t).2
    show wSnd (eT.inv t).1 ∈ (O : Set S)
    exact h1
  -- The one-dimensional affine space over `Spec A`, and the étale map it induces over the chart.
  let n : Type u := ULift.{u} (Fin (0 + 1))
  let uB : 𝔸(n; Spec (.of A)) ⟶ 𝔸(n; S) := AffineSpace.map n Tbase
  haveI : Etale uB := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (AffineSpace.isPullback_map (n := n) Tbase).flip inferInstance
  -- The base change of the chart along the étale map `uB`.
  let Ufin : Scheme.{u} := pullback π uB
  let ufFst : Ufin ⟶ V.toScheme := pullback.fst π uB
  let ufSnd : Ufin ⟶ 𝔸(n; Spec (.of A)) := pullback.snd π uB
  have hufComm : ufFst ≫ π = ufSnd ≫ uB := pullback.condition
  haveI : Etale ufFst := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback π uB).flip inferInstance
  haveI : Etale ufSnd := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback π uB) inferInstance
  -- The chart maps to the curve.
  let toSourceF : Ufin ⟶ C := ufFst ≫ sourceV
  haveI : Etale toSourceF := by
    dsimp only [toSourceF]
    infer_instance
  have huB_over :
      uB ≫ (𝔸(n; S) ↘ S) = (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase :=
    AffineSpace.map_over Tbase
  have hUfin_comm : toSourceF ≫ f =
      ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase := by
    have h : ufFst ≫ (sourceV ≫ f) = ufSnd ≫ (uB ≫ (𝔸(n; S) ↘ S)) := by
      calc
        ufFst ≫ (sourceV ≫ f) = ufFst ≫ (V.ι ≫ g) := by rw [hSourceV_f]
        _ = ufFst ≫ (π ≫ (𝔸(n; S) ↘ S)) := by
          rw [show V.ι ≫ g = π ≫ (𝔸(n; S) ↘ S) from hππ.symm]
        _ = (ufFst ≫ π) ≫ (𝔸(n; S) ↘ S) := rfl
        _ = (ufSnd ≫ uB) ≫ (𝔸(n; S) ↘ S) := by rw [hufComm]
        _ = ufSnd ≫ (uB ≫ (𝔸(n; S) ↘ S)) := rfl
    calc toSourceF ≫ f
        = ufFst ≫ (sourceV ≫ f) := rfl
      _ = ufSnd ≫ (uB ≫ (𝔸(n; S) ↘ S)) := h
      _ = ufSnd ≫ ((𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase) := by
        rw [huB_over]
      _ = ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase := rfl
  -- The universal coordinate index and the coordinate of the chart-section lift.
  let i0 : n := ULift.up ⟨0, Nat.lt_succ_self 0⟩
  let bγ : Γ(Tsch, ⊤) := (TtoV ≫ π).appTop (AffineSpace.coord S i0)
  let c : Γ(Spec (.of A), ⊤) := eT.inv.appTop bγ
  let a : A := (Scheme.ΓSpecIso (.of A)).hom c
  have hc : (Scheme.ΓSpecIso (.of A)).inv a = c := by
    show (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom c) = c
    exact CategoryTheory.Iso.hom_inv_id_apply _ c
  -- The two sections of the chart over `Spec A`.
  let σa : Spec (.of A) ⟶ 𝔸(n; Spec (.of A)) :=
    AffineSpace.homOfVector (𝟙 (Spec (.of A))) (fun _ ↦ eT.inv.appTop bγ)
  let σ0 : Spec (.of A) ⟶ 𝔸(n; Spec (.of A)) :=
    AffineSpace.homOfVector (𝟙 (Spec (.of A))) (fun _ ↦ 0)
  have hσa_app (j : n) : σa.appTop (AffineSpace.coord (Spec (.of A)) j) = c :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hσ0_app (j : n) : σ0.appTop (AffineSpace.coord (Spec (.of A)) j) = 0 :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hsigc : σa ≫ uB = AffineSpace.homOfVector Tbase (fun _ ↦ c) := by
    show AffineSpace.homOfVector (𝟙 (Spec (.of A))) (fun _ ↦ eT.inv.appTop bγ) ≫
        AffineSpace.map n Tbase = _
    rw [AffineSpace.map, AffineSpace.comp_homOfVector,
      show σa ≫ ((𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase)
        = (σa ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) ≫ Tbase from rfl,
      AffineSpace.homOfVector_over, Category.id_comp]
    congr 1
    funext j
    rw [Function.comp_apply, hσa_app]
  have hsig0 : σ0 ≫ uB = AffineSpace.homOfVector Tbase (fun _ ↦ 0) := by
    show AffineSpace.homOfVector (𝟙 (Spec (.of A))) (fun _ ↦ 0) ≫
        AffineSpace.map n Tbase = _
    rw [AffineSpace.map, AffineSpace.comp_homOfVector,
      show σ0 ≫ ((𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase)
        = (σ0 ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) ≫ Tbase from rfl,
      AffineSpace.homOfVector_over, Category.id_comp]
    congr 1
    funext j
    rw [Function.comp_apply, hσ0_app]
  -- The lift of the étale neighbourhood of the section into the changed chart.
  have hliftUCond : (eT.inv ≫ TtoV) ≫ π = σa ≫ uB := by
    apply AffineSpace.hom_ext
    · have hb : ((eT.inv ≫ TtoV) ≫ π) ≫ (𝔸(n; S) ↘ S) = Tbase := by
        calc
          ((eT.inv ≫ TtoV) ≫ π) ≫ (𝔸(n; S) ↘ S)
              = (eT.inv ≫ TtoV) ≫ (sourceV ≫ f) := by
            rw [show ((eT.inv ≫ TtoV) ≫ π) ≫ (𝔸(n; S) ↘ S)
                = (eT.inv ≫ TtoV) ≫ (π ≫ (𝔸(n; S) ↘ S)) from rfl,
              show π ≫ (𝔸(n; S) ↘ S) = V.ι ≫ g from hππ, hSourceV_f]
          _ = ((eT.inv ≫ TtoV) ≫ sourceV) ≫ f := rfl
          _ = (eT.inv ≫ iT ≫ (wFst ≫ sourceV)) ≫ f := rfl
          _ = (eT.inv ≫ iT ≫ (wSnd ≫ δ)) ≫ f := by rw [hWcomm]
          _ = ((eT.inv ≫ iT ≫ wSnd) ≫ δ) ≫ f := rfl
          _ = (eT.inv ≫ iT ≫ wSnd) ≫ (δ ≫ f) := rfl
          _ = eT.inv ≫ iT ≫ wSnd := by rw [hδ, Category.comp_id]
          _ = Tbase := rfl
      rw [hb, show (σa ≫ uB) ≫ (𝔸(n; S) ↘ S) = Tbase from by
        rw [Category.assoc, huB_over, ← Category.assoc,
          AffineSpace.homOfVector_over, Category.id_comp]]
    · intro j
      obtain ⟨⟨j, hj⟩⟩ := j
      have hj0 : j = 0 := by omega
      subst hj0
      have hcoord : AffineSpace.coord S (ULift.up ⟨0, hj⟩) =
          AffineSpace.coord S i0 := by
        congr 1
      rw [hcoord]
      have hL : ((eT.inv ≫ TtoV) ≫ π).appTop (AffineSpace.coord S i0)
          = eT.inv.appTop bγ := by
        dsimp only [bγ]
        simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      rw [hL, show (σa ≫ uB).appTop (AffineSpace.coord S i0) = c from by
        rw [hsigc, AffineSpace.homOfVector_appTop_coord]]
  let liftU : Spec (.of A) ⟶ Ufin := pullback.lift (eT.inv ≫ TtoV) σa hliftUCond
  have hliftU_fst : liftU ≫ ufFst = eT.inv ≫ TtoV := pullback.lift_fst _ _ _
  have hliftU_snd : liftU ≫ ufSnd = σa := pullback.lift_snd _ _ _
  have hliftU_source : liftU ≫ toSourceF = Tbase ≫ δ := by
    calc
      liftU ≫ toSourceF = (liftU ≫ ufFst) ≫ sourceV := rfl
      _ = (eT.inv ≫ TtoV) ≫ sourceV := by rw [hliftU_fst]
      _ = (eT.inv ≫ iT) ≫ (wFst ≫ sourceV) := rfl
      _ = (eT.inv ≫ iT) ≫ (wSnd ≫ δ) := by rw [hWcomm]
      _ = (eT.inv ≫ (iT ≫ wSnd)) ≫ δ := rfl
      _ = Tbase ≫ δ := rfl
  -- The sections `σ0` and `σa` are sections of the affine projection.
  have hσ0_over : σ0 ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) = 𝟙 (Spec (.of A)) := by
    dsimp only [σ0]
    exact AffineSpace.homOfVector_over _ _
  have hσa_over : σa ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) = 𝟙 (Spec (.of A)) := by
    dsimp only [σa]
    exact AffineSpace.homOfVector_over _ _
  have hσ0_over_pt (x : Spec (.of A)) :
      (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) (σ0 x) = x := by
    have h := congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) => f x) hσ0_over
    have h' : (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) (σ0 x) =
        (𝟙 (Spec (.of A))) x := by
      simpa only [Scheme.Hom.comp_apply] using h
    simpa using h'
  have hσa_over_pt (x : Spec (.of A)) :
      (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) (σa x) = x := by
    have h := congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) => f x) hσa_over
    have h' : (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) (σa x) =
        (𝟙 (Spec (.of A))) x := by
      simpa only [Scheme.Hom.comp_apply] using h
    simpa using h'
  have hσa_target :
      σa = AffineSpace.homOfVector (𝟙 (Spec (.of A)))
        (fun _ ↦ (Scheme.ΓSpecIso (.of A)).inv a) := by
    dsimp only [σa]
    congr 1
    funext j
    exact hc.symm
  -- The lift of `μ` into `V` through the open immersion `sourceV`.
  have hRangeMuCs : Set.range Tbase.base ⊆ Set.range ((μ ⁻¹ᵁ Cs).ι).base := by
    rintro x ⟨t, rfl⟩
    have hx : Tbase t ∈ O := hRangeO ⟨t, rfl⟩
    exact ⟨⟨Tbase t, hx.1.2⟩, rfl⟩
  let TbaseOn : Spec (.of A) ⟶ (μ ⁻¹ᵁ Cs).toScheme :=
    IsOpenImmersion.lift (μ ⁻¹ᵁ Cs).ι Tbase hRangeMuCs
  have hTbaseOn : TbaseOn ≫ (μ ⁻¹ᵁ Cs).ι = Tbase :=
    IsOpenImmersion.lift_fac (μ ⁻¹ᵁ Cs).ι Tbase hRangeMuCs
  haveI : IsOpenImmersion sourceV := by
    dsimp only [sourceV]
    infer_instance
  have hRangeSourceV : Set.range (Tbase ≫ μ).base ⊆ Set.range sourceV.base := by
    rintro x ⟨t, rfl⟩
    have hx : Tbase t ∈ O := hRangeO ⟨t, rfl⟩
    have hmem : μ (Tbase t) ∈ (sourceV.opensRange : Set C) := hx.2
    rw [← Scheme.Hom.coe_opensRange sourceV]
    simpa only [Scheme.Hom.comp_apply] using hmem
  let m : Spec (.of A) ⟶ V.toScheme :=
    IsOpenImmersion.lift sourceV (Tbase ≫ μ) hRangeSourceV
  have hm_source : m ≫ sourceV = Tbase ≫ μ :=
    IsOpenImmersion.lift_fac sourceV (Tbase ≫ μ) hRangeSourceV
  -- The chart marking `i ∣_ V` and the map from its source to `S`.
  let iV : (i ⁻¹ᵁ V).toScheme ⟶ V.toScheme := i ∣_ V
  let markedToS : (i ⁻¹ᵁ V).toScheme ⟶ S := (i ⁻¹ᵁ V).ι ≫ (μ ⁻¹ᵁ Cs).ι
  have hpbV : IsPullback iV ((i ⁻¹ᵁ V).ι) V.ι i :=
    isPullback_morphismRestrict i V
  have hm_Vι : m ≫ V.ι = TbaseOn ≫ i := by
    apply (cancel_mono Cs.ι).mp
    calc
      (m ≫ V.ι) ≫ Cs.ι = m ≫ (V.ι ≫ Cs.ι) := by rw [Category.assoc]
      _ = m ≫ sourceV := rfl
      _ = Tbase ≫ μ := hm_source
      _ = (TbaseOn ≫ (μ ⁻¹ᵁ Cs).ι) ≫ μ := by rw [hTbaseOn]
      _ = TbaseOn ≫ ((μ ⁻¹ᵁ Cs).ι ≫ μ) := by rw [Category.assoc]
      _ = TbaseOn ≫ (i ≫ Cs.ι) := by rw [← hI]
      _ = (TbaseOn ≫ i) ≫ Cs.ι := by rw [Category.assoc]
  let m0 : Spec (.of A) ⟶ (i ⁻¹ᵁ V).toScheme :=
    hpbV.lift m TbaseOn hm_Vι
  have hm0_fst : m0 ≫ (i ∣_ V) = m := hpbV.lift_fst _ _ _
  have hm0_snd : m0 ≫ (i ⁻¹ᵁ V).ι = TbaseOn := hpbV.lift_snd _ _ _
  have hmarked_source : iV ≫ sourceV = markedToS ≫ μ := by
    calc
      iV ≫ sourceV = (iV ≫ V.ι) ≫ Cs.ι := by
        dsimp only [sourceV]
        rw [Category.assoc]
      _ = ((i ⁻¹ᵁ V).ι ≫ i) ≫ Cs.ι := by
        dsimp only [iV]
        rw [morphismRestrict_ι i V]
      _ = (i ⁻¹ᵁ V).ι ≫ (i ≫ Cs.ι) := by rw [Category.assoc]
      _ = (i ⁻¹ᵁ V).ι ≫ ((μ ⁻¹ᵁ Cs).ι ≫ μ) := by rw [hI]
      _ = ((i ⁻¹ᵁ V).ι ≫ (μ ⁻¹ᵁ Cs).ι) ≫ μ := by rw [Category.assoc]
      _ = markedToS ≫ μ := rfl
  have h_i_g : i ≫ g = (μ ⁻¹ᵁ Cs).ι := by
    calc
      i ≫ g = i ≫ (Cs.ι ≫ f) := rfl
      _ = (i ≫ Cs.ι) ≫ f := by rw [Category.assoc]
      _ = (((μ ⁻¹ᵁ Cs).ι ≫ μ) ≫ f) := by rw [hI]
      _ = (μ ⁻¹ᵁ Cs).ι ≫ (μ ≫ f) := by rw [Category.assoc]
      _ = (μ ⁻¹ᵁ Cs).ι := by rw [hμ, Category.comp_id]
  have hχ0_over :
      Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1 ≫
          (𝔸(n; S) ↘ S) = (𝔸(ULift.{u} (Fin 0); S) ↘ S) := by
    unfold Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
    exact AffineSpace.homOfVector_over _ _
  have hq_e0 : q ≫ (𝔸(ULift.{u} (Fin 0); S) ↘ S) = markedToS := by
    calc
      q ≫ (𝔸(ULift.{u} (Fin 0); S) ↘ S)
          = q ≫ (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1 ≫
              (𝔸(n; S) ↘ S)) := by rw [← hχ0_over]
      _ = (q ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫
            (𝔸(n; S) ↘ S) := by rw [Category.assoc]
      _ = ((i ∣_ V) ≫ π) ≫ (𝔸(n; S) ↘ S) := by rw [← hPU.w]
      _ = (i ∣_ V) ≫ (π ≫ (𝔸(n; S) ↘ S)) := by rw [Category.assoc]
      _ = (i ∣_ V) ≫ (V.ι ≫ g) := by rw [hππ]
      _ = ((i ∣_ V) ≫ V.ι) ≫ g := by rw [Category.assoc]
      _ = ((i ⁻¹ᵁ V).ι ≫ i) ≫ g := by rw [morphismRestrict_ι i V]
      _ = (i ⁻¹ᵁ V).ι ≫ (i ≫ g) := by rw [Category.assoc]
      _ = (i ⁻¹ᵁ V).ι ≫ (μ ⁻¹ᵁ Cs).ι := by rw [h_i_g]
      _ = markedToS := rfl
  haveI : IsEmpty (ULift.{u} (Fin 0)) := ⟨fun x => Fin.elim0 x.down⟩
  haveI : IsIso (𝔸(ULift.{u} (Fin 0); S) ↘ S) := inferInstance
  haveI : IsOpenImmersion (𝔸(ULift.{u} (Fin 0); S) ↘ S) :=
    AlgebraicGeometry.IsOpenImmersion.of_isIso (𝔸(ULift.{u} (Fin 0); S) ↘ S)
  haveI : IsOpenImmersion markedToS := by
    dsimp only [markedToS]
    infer_instance
  haveI : IsOpenImmersion (q ≫ (𝔸(ULift.{u} (Fin 0); S) ↘ S)) := by
    rw [hq_e0]
    infer_instance
  haveI : IsOpenImmersion q :=
    AlgebraicGeometry.IsOpenImmersion.of_comp q (𝔸(ULift.{u} (Fin 0); S) ↘ S)
  haveI : Mono q := inferInstance
  have hcoord0 :
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1).appTop
        (AffineSpace.coord S i0) = 0 := by
    unfold Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
    rw [AffineSpace.homOfVector_appTop_coord]
    simp [i0, Fin.addCases]
  have hπcoord :
      (i ∣_ V).appTop (π.appTop (AffineSpace.coord S i0)) = 0 := by
    have h := congrArg (fun f : (i ⁻¹ᵁ V).toScheme ⟶ 𝔸(n; S) =>
      f.appTop (AffineSpace.coord S i0)) hPU.w
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hcoord0, map_zero] using h
  have hcoord_m : (m ≫ π).appTop (AffineSpace.coord S i0) = 0 := by
    calc
      (m ≫ π).appTop (AffineSpace.coord S i0)
          = m.appTop (π.appTop (AffineSpace.coord S i0)) := by
            rw [Scheme.Hom.comp_appTop]
            rfl
      _ = (m0 ≫ iV).appTop (π.appTop (AffineSpace.coord S i0)) := by
            rw [← hm0_fst]
      _ = m0.appTop (iV.appTop (π.appTop (AffineSpace.coord S i0))) := by
            rw [Scheme.Hom.comp_appTop]
            rfl
      _ = 0 := by
            dsimp only [iV]
            rw [hπcoord]
            simp
  have hbase_mπ :
      (m ≫ π) ≫ (𝔸(n; S) ↘ S) = (σ0 ≫ uB) ≫ (𝔸(n; S) ↘ S) := by
    calc
      (m ≫ π) ≫ (𝔸(n; S) ↘ S)
          = m ≫ (π ≫ (𝔸(n; S) ↘ S)) := by rw [Category.assoc]
      _ = m ≫ (V.ι ≫ g) := by rw [hππ]
      _ = (m ≫ sourceV) ≫ f := by
            dsimp only [sourceV, g]
            simp only [Category.assoc]
      _ = (Tbase ≫ μ) ≫ f := by rw [hm_source]
      _ = Tbase := by rw [Category.assoc, hμ, Category.comp_id]
      _ = (σ0 ≫ uB) ≫ (𝔸(n; S) ↘ S) := by
            rw [Category.assoc, huB_over, ← Category.assoc, hσ0_over, Category.id_comp]
  have hcoord_eq (j : n) :
      (m ≫ π).appTop (AffineSpace.coord S j)
        = (σ0 ≫ uB).appTop (AffineSpace.coord S j) := by
    obtain ⟨⟨j, hj⟩⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    have hcoord : AffineSpace.coord S (ULift.up ⟨0, hj⟩) =
        AffineSpace.coord S i0 := by
      congr 1
    rw [hcoord, hcoord_m]
    rw [hsig0, AffineSpace.homOfVector_appTop_coord]
  have hm_pi : m ≫ π = σ0 ≫ uB := by
    apply AffineSpace.hom_ext hbase_mπ
    exact hcoord_eq
  let liftMark : Spec (.of A) ⟶ Ufin := pullback.lift m σ0 hm_pi
  have hliftMark_fst : liftMark ≫ ufFst = m := pullback.lift_fst _ _ _
  have hliftMark_snd : liftMark ≫ ufSnd = σ0 := pullback.lift_snd _ _ _
  have hliftMark_source : liftMark ≫ toSourceF = Tbase ≫ μ := by
    calc
      liftMark ≫ toSourceF = (liftMark ≫ ufFst) ≫ sourceV := rfl
      _ = m ≫ sourceV := by rw [hliftMark_fst]
      _ = Tbase ≫ μ := hm_source
  -- The pullback square for the marked chart section, valid on all of `Ufin`.
  let c0 : Spec (.of A) ⟶ 𝔸(ULift.{u} (Fin 0); S) := m0 ≫ q
  have hS0 : IsPullback m0 (𝟙 (Spec (.of A))) q c0 :=
    IsPullback.of_vert_isIso_mono (sq := ⟨by simp [c0]⟩)
  have hPpaste :
      IsPullback (m0 ≫ (i ∣_ V)) (𝟙 (Spec (.of A))) π
        (c0 ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) :=
    hS0.paste_horiz hPU
  have hc0coord :
      c0 ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1 = σ0 ≫ uB := by
    calc
      c0 ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1
          = m0 ≫ (q ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) := by
            dsimp only [c0]
            rw [Category.assoc]
      _ = m0 ≫ ((i ∣_ V) ≫ π) := by rw [← hPU.w]
      _ = (m0 ≫ (i ∣_ V)) ≫ π := by rw [Category.assoc]
      _ = m ≫ π := by rw [hm0_fst]
      _ = σ0 ≫ uB := hm_pi
  have hS' : IsPullback m (𝟙 (Spec (.of A))) π (σ0 ≫ uB) := by
    simpa only [hm0_fst, hc0coord] using hPpaste
  have hU : IsPullback ufFst ufSnd π uB := IsPullback.of_hasPullback π uB
  have hsqS0 : IsPullback liftMark (𝟙 (Spec (.of A))) ufSnd σ0 := by
    apply (IsPullback.paste_horiz_iff hU ?_).mp
    · simpa only [hliftMark_fst] using hS'
    · simpa only [Category.id_comp] using hliftMark_snd
  -- `Ufin` over `V` is the base change of `Tbase` along `V -> S`.
  have htoSource_f : toSourceF ≫ f = ufFst ≫ (V.ι ≫ g) := by
    calc
      toSourceF ≫ f = (ufFst ≫ sourceV) ≫ f := rfl
      _ = ufFst ≫ (sourceV ≫ f) := by rw [Category.assoc]
      _ = ufFst ≫ (V.ι ≫ g) := by
            simp only [sourceV, g, Category.assoc]
  have hV :
      IsPullback ufFst (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
        (V.ι ≫ g) Tbase := by
    have hmap : IsPullback uB (𝔸(n; Spec (.of A)) ↘ Spec (.of A))
        (𝔸(n; S) ↘ S) Tbase :=
      AffineSpace.isPullback_map (n := n) Tbase
    have hpaste := hU.paste_vert hmap
    have hππ' : π ≫ (𝔸(n; S) ↘ S) = V.ι ≫ g := hππ
    simpa only [hππ'] using hpaste
  have hliftMark_uBase :
      liftMark ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) = 𝟙 (Spec (.of A)) := by
    calc
      liftMark ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
          = (liftMark ≫ ufSnd) ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) := by
            rw [Category.assoc]
      _ = σ0 ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) := by rw [hliftMark_snd]
      _ = 𝟙 (Spec (.of A)) := hσ0_over
  have hM : IsPullback liftMark Tbase toSourceF μ := by
    refine IsPullback.mk' hliftMark_source ?_ ?_
    · intro W φ φ' hφfst hφsnd
      calc
        φ = φ ≫ (liftMark ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
              rw [hliftMark_uBase, Category.comp_id]
        _ = (φ ≫ liftMark) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := by
              rw [Category.assoc]
        _ = (φ' ≫ liftMark) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := by
              rw [hφfst]
        _ = φ' ≫ (liftMark ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
              rw [Category.assoc]
        _ = φ' := by rw [hliftMark_uBase, Category.comp_id]
    · intro W a b hab
      let c : W ⟶ Spec (.of A) :=
        a ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
      have hc_base : c ≫ Tbase = b := by
        calc
          c ≫ Tbase =
              a ≫ ((ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) ≫ Tbase) := by
            dsimp only [c]
            rw [Category.assoc]
          _ = a ≫ (ufFst ≫ (V.ι ≫ g)) := by rw [← hV.w]
          _ = a ≫ (toSourceF ≫ f) := by rw [← htoSource_f]
          _ = (a ≫ toSourceF) ≫ f := by simp only [toSourceF, Category.assoc]
          _ = (b ≫ μ) ≫ f := by rw [hab]
          _ = b ≫ (μ ≫ f) := by rw [Category.assoc]
          _ = b := by rw [hμ, Category.comp_id]
      refine ⟨c, ?_, hc_base⟩
      apply hV.hom_ext
      · apply (cancel_mono sourceV).mp
        calc
          ((c ≫ liftMark) ≫ ufFst) ≫ sourceV
              = (c ≫ liftMark) ≫ toSourceF := by
                dsimp only [toSourceF]
                rw [Category.assoc]
          _ = c ≫ (liftMark ≫ toSourceF) := by rw [Category.assoc]
          _ = c ≫ (Tbase ≫ μ) := by rw [hliftMark_source]
          _ = (c ≫ Tbase) ≫ μ := by simp only [c, Category.assoc]
          _ = b ≫ μ := by rw [hc_base]
          _ = a ≫ toSourceF := hab.symm
          _ = (a ≫ ufFst) ≫ sourceV := by
                dsimp only [toSourceF]
                rw [Category.assoc]
      · calc
          (c ≫ liftMark) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
              = c ≫ (liftMark ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
                rw [Category.assoc]
          _ = c := by rw [hliftMark_uBase, Category.comp_id]
          _ = a ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := rfl
  have hTtoV_source : (eT.inv ≫ TtoV) ≫ sourceV = Tbase ≫ δ := by
    calc
      (eT.inv ≫ TtoV) ≫ sourceV = (liftU ≫ ufFst) ≫ sourceV := by rw [← hliftU_fst]
      _ = liftU ≫ toSourceF := by
            dsimp only [toSourceF]
            rw [Category.assoc]
      _ = Tbase ≫ δ := hliftU_source
  have hliftU_uBase :
      liftU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) = 𝟙 (Spec (.of A)) := by
    calc
      liftU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
          = (liftU ≫ ufSnd) ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) := by
            rw [Category.assoc]
      _ = σa ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) := by rw [hliftU_snd]
      _ = 𝟙 (Spec (.of A)) := hσa_over
  have hD : IsPullback liftU Tbase toSourceF δ := by
    refine IsPullback.mk' hliftU_source ?_ ?_
    · intro W φ φ' hφfst hφsnd
      calc
        φ = φ ≫ (liftU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
              rw [hliftU_uBase, Category.comp_id]
        _ = (φ ≫ liftU) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := by
              rw [Category.assoc]
        _ = (φ' ≫ liftU) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := by
              rw [hφfst]
        _ = φ' ≫ (liftU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
              rw [Category.assoc]
        _ = φ' := by rw [hliftU_uBase, Category.comp_id]
    · intro W a b hab
      let c : W ⟶ Spec (.of A) :=
        a ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
      have hc_base : c ≫ Tbase = b := by
        calc
          c ≫ Tbase =
              a ≫ ((ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) ≫ Tbase) := by
            dsimp only [c]
            rw [Category.assoc]
          _ = a ≫ (ufFst ≫ (V.ι ≫ g)) := by rw [← hV.w]
          _ = a ≫ (toSourceF ≫ f) := by rw [← htoSource_f]
          _ = (a ≫ toSourceF) ≫ f := by simp only [toSourceF, Category.assoc]
          _ = (b ≫ δ) ≫ f := by rw [hab]
          _ = b ≫ (δ ≫ f) := by rw [Category.assoc]
          _ = b := by rw [hδ, Category.comp_id]
      refine ⟨c, ?_, hc_base⟩
      apply hV.hom_ext
      · apply (cancel_mono sourceV).mp
        calc
          ((c ≫ liftU) ≫ ufFst) ≫ sourceV
              = (c ≫ liftU) ≫ toSourceF := by
                dsimp only [toSourceF]
                rw [Category.assoc]
          _ = c ≫ (liftU ≫ toSourceF) := by rw [Category.assoc]
          _ = c ≫ (Tbase ≫ δ) := by rw [hliftU_source]
          _ = (c ≫ Tbase) ≫ δ := by simp only [c, Category.assoc]
          _ = b ≫ δ := by rw [hc_base]
          _ = a ≫ toSourceF := hab.symm
          _ = (a ≫ ufFst) ≫ sourceV := by
                dsimp only [toSourceF]
                rw [Category.assoc]
      · calc
          (c ≫ liftU) ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))
              = c ≫ (liftU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)))) := by
                rw [Category.assoc]
          _ = c := by rw [hliftU_uBase, Category.comp_id]
          _ = a ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A))) := rfl
  -- The fourth square needs an open subscheme of `Ufin`.
  haveI : IsClosedImmersion σa :=
    Stacks.AlgebraicGeometry.isClosedImmersion_section
      (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) σa hσa_over
  let P : Scheme.{u} := pullback ufSnd σa
  let pFst : P ⟶ Ufin := pullback.fst ufSnd σa
  let pSnd : P ⟶ Spec (.of A) := pullback.snd ufSnd σa
  have hPcomm : pFst ≫ ufSnd = pSnd ≫ σa := pullback.condition
  have hP : IsPullback pFst pSnd ufSnd σa := IsPullback.of_hasPullback ufSnd σa
  haveI : Etale pSnd := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @Etale)
      (IsPullback.of_hasPullback ufSnd σa) (inferInstance : Etale ufSnd)
  haveI : IsClosedImmersion pFst := by
    exact CategoryTheory.MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback ufSnd σa).flip (inferInstance : IsClosedImmersion σa)
  let sU : Spec (.of A) ⟶ P :=
    pullback.lift liftU (𝟙 (Spec (.of A))) (by
      rw [hliftU_snd, Category.id_comp])
  have hsU_fst : sU ≫ pFst = liftU := pullback.lift_fst _ _ _
  have hsU_snd : sU ≫ pSnd = 𝟙 (Spec (.of A)) := pullback.lift_snd _ _ _
  haveI : IsOpenImmersion sU :=
    Stacks.AlgebraicGeometry.isOpenImmersion_of_section_of_etale pSnd sU hsU_snd
  have hrangeA : Set.range liftMark.base = ufSnd.base ⁻¹' Set.range σ0.base :=
    AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback hsqS0
  obtain ⟨O', hO'⟩ := exists_open_preimage_eq_of_isClosedImmersion pFst sU.opensRange
  have hclosedRange : IsClosed (Set.range pFst.base) :=
    (IsClosedImmersion.isClosedEmbedding pFst).isClosed_range
  let Uset : Set Ufin := (O' : Set Ufin) ∪ (Set.range pFst.base)ᶜ
  have hUset_open : IsOpen Uset := O'.isOpen.union hclosedRange.isOpen_compl
  let Uopen : Ufin.Opens := ⟨Uset, hUset_open⟩
  let U : Scheme.{u} := Uopen.toScheme
  let inclU : U ⟶ Ufin := Uopen.ι
  haveI : Etale inclU := inferInstance
  have hpreU : pFst ⁻¹ᵁ Uopen = sU.opensRange := by
    rw [← hO']
    ext x
    change pFst x ∈ Uset ↔ pFst x ∈ (O' : Set Ufin)
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx
      · exact absurd ⟨x, rfl⟩ hx
    · intro hx
      exact Or.inl hx
  obtain ⟨ρ, hρsq⟩ :=
    Stacks.AlgebraicGeometry.exists_isPullback_of_preimage_eq_opensRange pFst sU hpreU
  have hρ_liftU : ρ ≫ inclU = liftU := by
    calc
      ρ ≫ inclU = sU ≫ pFst := hρsq.w
      _ = liftU := hsU_fst
  have hliftU_mem : ∀ t : Spec (.of A), liftU t ∈ (O' : Set Ufin) := by
    intro t
    have hsUmem : sU t ∈ sU.opensRange := ⟨t, rfl⟩
    have hp : pFst (sU t) ∈ O' := by
      rw [← Scheme.Hom.mem_preimage, hO']
      exact hsUmem
    have hcomp : liftU t = pFst (sU t) := by
      have h := congrArg (fun f : Spec (.of A) ⟶ Ufin => f t) hsU_fst
      simpa only [Scheme.Hom.comp_apply] using h.symm
    rw [hcomp]
    exact hp
  have hliftMark_mem : ∀ t : Spec (.of A), liftMark t ∈ Uset := by
    intro t
    change liftMark t ∈ (O' : Set Ufin) ∪ (Set.range pFst.base)ᶜ
    by_cases ht : liftMark t ∈ Set.range pFst.base
    · obtain ⟨p, hp⟩ := ht
      have hσ0_eq : ufSnd (liftMark t) = σ0 t := by
        have h := congrArg (fun f : Spec (.of A) ⟶ 𝔸(n; Spec (.of A)) => f t)
          hliftMark_snd
        simpa only [Scheme.Hom.comp_apply] using h
      have hσ0_eqσa : σ0 t = σa (pSnd p) := by
        have hcomm := congrArg (fun f : P ⟶ 𝔸(n; Spec (.of A)) => f p) hPcomm
        have hcomm' : ufSnd (pFst p) = σa (pSnd p) := by
          simpa only [Scheme.Hom.comp_apply] using hcomm
        calc
          σ0 t = ufSnd (liftMark t) := hσ0_eq.symm
          _ = ufSnd (pFst p) := by rw [hp]
          _ = σa (pSnd p) := hcomm'
      have hpSnd_t : pSnd p = t := by
        have hpt := congrArg
          (fun x => (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) x) hσ0_eqσa
        rw [hσ0_over_pt t, hσa_over_pt (pSnd p)] at hpt
        exact hpt.symm
      have hσa_t : σa t = σ0 t := by
        rw [hpSnd_t] at hσ0_eqσa
        exact hσ0_eqσa.symm
      have hufSnd_liftU : ufSnd (liftU t) = σ0 t := by
        have h := congrArg (fun f : Spec (.of A) ⟶ 𝔸(n; Spec (.of A)) => f t)
          hliftU_snd
        have h' : ufSnd (liftU t) = σa t := by
          simpa only [Scheme.Hom.comp_apply] using h
        rw [h', hσa_t]
      have hmemRange : liftU t ∈ Set.range liftMark.base := by
        rw [hrangeA]
        exact ⟨t, hufSnd_liftU.symm⟩
      obtain ⟨t', ht'⟩ := hmemRange
      have ht'_t : t' = t := by
        have h1 : ufSnd (liftMark t') = ufSnd (liftU t) := by rw [ht']
        have hL : ufSnd (liftMark t') = σ0 t' := by
          have h := congrArg (fun f : Spec (.of A) ⟶ 𝔸(n; Spec (.of A)) => f t')
            hliftMark_snd
          simpa only [Scheme.Hom.comp_apply] using h
        rw [hL, hufSnd_liftU] at h1
        have h3 := congrArg
          (fun x => (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) x) h1
        rw [hσ0_over_pt t', hσ0_over_pt t] at h3
        exact h3
      have hliftMark_eq_liftU : liftMark t = liftU t := by
        calc
          liftMark t = liftMark t' := by rw [ht'_t]
          _ = liftU t := ht'
      rw [hliftMark_eq_liftU]
      exact Or.inl (hliftU_mem t)
    · exact Or.inr ht
  have hRangeMark : Set.range liftMark.base ⊆ Set.range inclU.base := by
    rintro x ⟨t, rfl⟩
    exact ⟨⟨liftMark t, hliftMark_mem t⟩, rfl⟩
  let liftMark' : Spec (.of A) ⟶ U := IsOpenImmersion.lift inclU liftMark hRangeMark
  have hliftMark'_fac : liftMark' ≫ inclU = liftMark :=
    IsOpenImmersion.lift_fac inclU liftMark hRangeMark
  have hOpenU : IsPullback ρ (𝟙 (Spec (.of A))) inclU liftU := by
    have h : IsPullback ρ (𝟙 (Spec (.of A))) inclU (ρ ≫ inclU) :=
      IsPullback.of_vert_isIso_mono (sq := ⟨by simp⟩)
    simpa only [hρ_liftU] using h
  have hOpenM : IsPullback liftMark' (𝟙 (Spec (.of A))) inclU liftMark := by
    have h : IsPullback liftMark' (𝟙 (Spec (.of A))) inclU (liftMark' ≫ inclU) :=
      IsPullback.of_vert_isIso_mono (sq := ⟨by simp⟩)
    simpa only [hliftMark'_fac] using h
  have hsqD : IsPullback ρ Tbase (inclU ≫ toSourceF) δ := by
    have h := hOpenU.paste_vert hD
    simpa only [Category.id_comp] using h
  have hsqM : IsPullback liftMark' Tbase (inclU ≫ toSourceF) μ := by
    have h := hOpenM.paste_vert hM
    simpa only [Category.id_comp] using h
  have hsqS0' : IsPullback liftMark' (𝟙 (Spec (.of A))) (inclU ≫ ufSnd) σ0 := by
    have h := hOpenM.paste_vert hsqS0
    simpa only [Category.id_comp] using h
  have hsqAtarget :
      IsPullback ρ (𝟙 (Spec (.of A))) (inclU ≫ ufSnd)
        (AffineSpace.homOfVector (𝟙 (Spec (.of A)))
          (fun _ ↦ (Scheme.ΓSpecIso (.of A)).inv a)) := by
    rw [← hσa_target]
    have h := hρsq.paste_vert hP
    simpa only [hsU_snd] using h
  have hcommU : (inclU ≫ toSourceF) ≫ f =
      (inclU ≫ ufSnd) ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase := by
    calc
      (inclU ≫ toSourceF) ≫ f = inclU ≫ (toSourceF ≫ f) := by rw [Category.assoc]
      _ = inclU ≫ (ufSnd ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase) := by
            rw [hUfin_comm]
      _ = (inclU ≫ ufSnd) ≫ (𝔸(n; Spec (.of A)) ↘ Spec (.of A)) ≫ Tbase := by
            simp only [Category.assoc]
  have hlift_sourceU : ρ ≫ (inclU ≫ toSourceF) = Tbase ≫ δ := by
    calc
      ρ ≫ (inclU ≫ toSourceF) = (ρ ≫ inclU) ≫ toSourceF := by rw [Category.assoc]
      _ = liftU ≫ toSourceF := by rw [hρ_liftU]
      _ = Tbase ≫ δ := hliftU_source
  have hliftMark_sourceU : liftMark' ≫ (inclU ≫ toSourceF) = Tbase ≫ μ := by
    calc
      liftMark' ≫ (inclU ≫ toSourceF) = (liftMark' ≫ inclU) ≫ toSourceF := by
        rw [Category.assoc]
      _ = liftMark ≫ toSourceF := by rw [hliftMark'_fac]
      _ = Tbase ≫ μ := hliftMark_source
  have hδs_memU : δ s ∈ Set.range (inclU ≫ toSourceF).base := by
    obtain ⟨t, ht⟩ := hs_mem
    refine ⟨ρ t, ?_⟩
    have h := congrArg (fun f : Spec (.of A) ⟶ C => f t) hlift_sourceU
    calc
      (inclU ≫ toSourceF) (ρ t)
          = (ρ ≫ (inclU ≫ toSourceF)) t :=
              (Scheme.Hom.comp_apply ρ (inclU ≫ toSourceF) t).symm
      _ = (Tbase ≫ δ) t := h
      _ = δ (Tbase t) := Scheme.Hom.comp_apply Tbase δ t
      _ = δ s := by rw [ht]
  haveI : Etale (inclU ≫ toSourceF) := inferInstance
  haveI : Etale (inclU ≫ ufSnd) := inferInstance
  refine ⟨A, inferInstance, Tbase, inferInstance, a, hs_mem, U,
    inclU ≫ toSourceF, inclU ≫ ufSnd, ρ, liftMark', inferInstance, inferInstance,
    hcommU, hδs_memU, hlift_sourceU, hliftMark_sourceU, hsqD, hsqM, hsqAtarget,
    hsqS0'⟩
