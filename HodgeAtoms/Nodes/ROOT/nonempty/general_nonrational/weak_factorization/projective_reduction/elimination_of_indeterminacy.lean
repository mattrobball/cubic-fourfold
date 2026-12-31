module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.chain_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.marked_chow_domination
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction

/-- Elimination of indeterminacy by smooth-center blowups away from a prescribed open,
with the resulting proper morphism retaining exactly the prescribed isomorphism locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.elimination_of_indeterminacy"]
theorem elimination_of_indeterminacy
    (X Y : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : AlgebraicGeometry.IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hXsmooth : Smooth sX)
    (hXproper : IsProper sX)
    (hYintegral : AlgebraicGeometry.IsIntegral Y)
    (hYseparated : Scheme.IsSeparated Y)
    (hYfinite : FiniteType sY)
    (hYsmooth : Smooth sY)
    (hYproper : IsProper sY)
    (f : X.PartialIso Y)
    (hf : f.IsOver sX sY)
    (V : X.Opens)
    (hV : V ≤ f.source)
    (VY : Y.Opens)
    (hVY : VY = f.target.ι ''ᵁ f.iso.hom ''ᵁ f.source.ι ⁻¹ᵁ V) :
    ∃ (Xprime : Scheme)
      (sXprime : Xprime ⟶ Spec (CommRingCat.of ℂ))
      (hprimeIntegral : AlgebraicGeometry.IsIntegral Xprime)
      (hprimeSeparated : Scheme.IsSeparated Xprime)
      (hprimeFinite : FiniteType sXprime)
      (hprimeSmooth : Smooth sXprime)
      (e : Xprime ⟶ X) (he : sXprime = e ≫ sX)
      (a : Xprime ⟶ Y),
      IsProper sXprime ∧
      Nonempty (blowup_chain X Xprime sX sXprime
        hXintegral hXseparated hXfinite hXsmooth
        hprimeIntegral hprimeSeparated hprimeFinite hprimeSmooth e he V) ∧
      sXprime = a ≫ sY ∧
      IsProper a ∧
      ∃ hdominant : e.toRationalMap.IsDominant,
        @Scheme.RationalMap.comp Xprime X Y
          (@AlgebraicGeometry.irreducibleSpace_of_isIntegral Xprime
            hprimeIntegral).toPreirreducibleSpace
          hXintegral.nonempty e.toRationalMap hdominant f.toRationalMap =
            a.toRationalMap ∧
        ∃ F : Xprime.PartialIso Y,
          F.IsOver sXprime sY ∧
          F.toRationalMap = a.toRationalMap ∧
          VY ≤ F.target ∧
          ∃ hsource : e ⁻¹ᵁ V ≤ F.source,
            (e ⁻¹ᵁ V).ι ≫ a =
              Xprime.homOfLE hsource ≫ F.iso.hom ≫ F.target.ι ∧
            ∃ hpreimage : a ⁻¹ᵁ VY = e ⁻¹ᵁ V,
              IsIso (a.resLE VY (e ⁻¹ᵁ V) hpreimage.ge) ∧
              a.resLE VY (e ⁻¹ᵁ V) hpreimage.ge ≫ VY.ι =
                (e ∣_ V) ≫ X.homOfLE hV ≫ f.iso.hom ≫ f.target.ι := by
  classical
  let j : f.source.toScheme ⟶ Y := f.iso.hom ≫ f.target.ι
  have hj : j ≫ sY = f.source.ι ≫ sX := by
    simpa only [j, Scheme.PartialIso.IsOver, Category.assoc] using hf
  let G := TauCeti.AlgebraicGeometry.graphClosure sX sY f.source j hj
  let p : G ⟶ X := TauCeti.AlgebraicGeometry.graphClosureFst sX sY f.source j hj
  let b : G ⟶ Y := TauCeti.AlgebraicGeometry.graphClosureSnd sX sY f.source j hj
  have hpb : p ≫ sX = b ≫ sY :=
    TauCeti.AlgebraicGeometry.graphClosureFst_comp sX sY f.source j hj
  let : AlgebraicGeometry.IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType sX
  let : QuasiCompact f.source.ι := by infer_instance
  let : Nonempty f.source := f.dense_source.nonempty.to_subtype
  let : AlgebraicGeometry.IsIntegral f.source.toScheme := isIntegral_of_isOpenImmersion f.source.ι
  let : AlgebraicGeometry.IsIntegral G := by
    dsimp [G, TauCeti.AlgebraicGeometry.graphClosure]
    infer_instance
  let : IsProper p := by dsimp [p]; infer_instance
  let : G.IsSeparated := by
    constructor
    rw [Subsingleton.elim (Limits.terminal.from G) (p ≫ Limits.terminal.from X)]
    infer_instance
  let : IsIso (p ∣_ f.source) := by dsimp [p]; infer_instance
  have hpmod : TauCeti.AlgebraicGeometry.IsModification p :=
    TauCeti.AlgebraicGeometry.isModification_graphClosureFst f.dense_source
  obtain ⟨g, hg⟩ := TauCeti.AlgebraicGeometry.IsModification.birationalOver p
  have hg' : g.iso.hom ≫ g.target.ι = g.source.ι ≫ p := by
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hg
  have hgover : g.IsOver (p ≫ sX) sX := by
    simpa only [Scheme.PartialIso.IsOver, Scheme.PartialIso.toPartialMap_hom, Category.assoc]
      using congrArg (fun m => m ≫ sX) hg'
  have hgrat : g.toRationalMap = p.toRationalMap := by
    let : g.toPartialMap.IsOver (p ≫ sX) sX := ⟨by
      simpa only [Scheme.PartialIso.toPartialMap, Category.assoc, Scheme.PartialIso.IsOver]
        using hgover⟩
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    apply (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (p ≫ sX) sX rfl).mpr
    simpa only [Scheme.PartialIso.toPartialMap] using hg'
  obtain ⟨I, hI0, hIft, hIM, _, q, hq, _⟩ :=
    marked_chow_domination X G sX (p ≫ sX) hXintegral hXseparated hXfinite hXsmooth
      inferInstance inferInstance inferInstance p rfl inferInstance ⟨g, hgover, hgrat.symm⟩
      f.source inferInstance
  have hsup : f.source ≤ I.support.compl := by
    have hu := (I.comap_eq_top_iff f.source.ι).mp hIM
    intro x hx
    exact hu.ge (show (⟨x, hx⟩ : f.source.toScheme) ∈ (⊤ : f.source.toScheme.Opens) from trivial)
  have hunit (U : X.affineOpens) (hU : U.1 ≤ f.source.1) : I.ideal U = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    rw [← I.fromSpec_preimage_support U.2]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hAff : IsAffineOpen U.1 := U.2
    have hxU : hAff.fromSpec x ∈ (U.1 : Set X) :=
      hAff.range_fromSpec ▸ Set.mem_range_self x
    exact (hsup (hU hxU)) hx
  obtain ⟨σ, _⟩ := I.isFinitePresentation_toModules.1
  obtain ⟨X', s', e, he, h'int, h'sep, h'ft, h'sm, c, r, hr, _, _⟩ :=
    principalization_domination X sX hXintegral hXseparated hXfinite hXsmooth I hI0
      σ.isQuasicoherent hIft f.source hunit
  obtain ⟨h'proper, _, _, _, _, _, _, _, _, heM⟩ :=
    chain_geometry X X' sX s' hXintegral hXseparated hXfinite hXsmooth hXproper
      h'int h'sep h'ft h'sm e he f.source c
  let cV : blowup_chain X X' sX s' hXintegral hXseparated hXfinite hXsmooth
      h'int h'sep h'ft h'sm e he V :=
    { c with
      centers_avoid_open := fun i => (c.centers_avoid_open i).mono_right (Set.preimage_mono hV) }
  let k := r ≫ q
  let a := k ≫ b
  have hk : k ≫ p = e := by simp [k, hq, hr]
  have ha : a ≫ sY = s' := by
    change (k ≫ b) ≫ sY = s'
    rw [Category.assoc, ← hpb, ← Category.assoc, hk, he]
  let : IsProper (a ≫ sY) := ha.symm ▸ h'proper
  have hap : IsProper a := IsProper.of_comp a sY
  have hdom : IsDominant e := (isDominant_morphismRestrict_iff e f.dense_source).mp inferInstance
  have hDense := e.dense_preimage_of_isDominant f.dense_source.nonempty
  have hgraph : (p ∣_ f.source) ≫ j = (p ⁻¹ᵁ f.source).ι ≫ b :=
    TauCeti.AlgebraicGeometry.graphClosureFst_restrict_comp
  have eval {D : Scheme} (u : D ⟶ X') (v : D ⟶ f.source) (w : u ≫ e = v ≫ f.source.ι) :
      u ≫ a = v ≫ j := by
    obtain ⟨t, ht₁, ht₂⟩ := (isPullback_morphismRestrict p f.source).exists_lift v
      (u ≫ k) (by rw [Category.assoc, hk, w])
    calc
      u ≫ a = (u ≫ k) ≫ b := (Category.assoc _ _ _).symm
      _ = t ≫ (p ⁻¹ᵁ f.source).ι ≫ b := by rw [← ht₂, Category.assoc]
      _ = v ≫ j := by rw [← hgraph, ← Category.assoc, ht₁]
  have hM := eval (e ⁻¹ᵁ f.source).ι (e ∣_ f.source) (morphismRestrict_ι e f.source).symm
  let F : X'.PartialIso Y :=
    ⟨e ⁻¹ᵁ f.source, hDense, f.target, f.dense_target, asIso (e ∣_ f.source) ≪≫ f.iso⟩
  have hF : F.toPartialMap.hom = F.source.ι ≫ a := by
    simpa [F, j, Scheme.PartialIso.toPartialMap] using hM.symm
  have hFover : F.IsOver s' sY := by
    have hchart : F.iso.hom ≫ F.target.ι = F.source.ι ≫ a := by
      simpa only [Scheme.PartialIso.toPartialMap] using hF
    simpa only [Scheme.PartialIso.IsOver, Category.assoc, ha]
      using congrArg (fun m => m ≫ sY) hchart
  have hFrat : F.toRationalMap = a.toRationalMap := by
    let : F.toPartialMap.IsOver s' sY := ⟨by
      simpa only [Scheme.PartialIso.toPartialMap, Category.assoc, Scheme.PartialIso.IsOver]
        using hFover⟩
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated s' sY ha).mpr hF
  have hcomp : e.toRationalMap.comp f.toRationalMap = a.toRationalMap := by
    change e.toPartialMap.toRationalMap.comp f.toPartialMap.toRationalMap = _
    rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
    let : (e.toPartialMap.comp f.toPartialMap).IsOver (Limits.terminal.from X')
        (Limits.terminal.from Y) := ⟨Limits.terminal.hom_ext _ _⟩
    apply (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (Limits.terminal.from X')
      (Limits.terminal.from Y) (Limits.terminal.hom_ext _ _)).mpr
    rw [← Scheme.PartialMap.compDomainRestrict_hom]
    apply (eval _ _ ?_).symm
    change _ = e.toPartialMap.compDomainRestrict f.toPartialMap ≫ f.toPartialMap.domain.ι
    rw [Scheme.PartialMap.compDomainRestrict_ι]
    simp only [Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom]
    exact (Scheme.homOfLE_ι_assoc _ _ _).symm
  have hsource : e ⁻¹ᵁ V ≤ F.source := e.preimage_mono hV
  have htarget : VY ≤ f.target := hVY ▸ f.target.ι_image_le _
  have hMpoint (x : (e ⁻¹ᵁ f.source).toScheme) :
      a x.1 = f.target.ι (f.iso.hom ((e ∣_ f.source) x)) :=
    congrArg (fun h : (e ⁻¹ᵁ f.source).toScheme ⟶ Y => h x) hM
  have hin : e ⁻¹ᵁ f.source ≤ a ⁻¹ᵁ f.target := by
    intro x hx
    rw [Scheme.Hom.mem_preimage, hMpoint ⟨x, hx⟩]
    exact Subtype.property _
  have hrestrict : X'.homOfLE hin ≫ (a ∣_ f.target) = (e ∣_ f.source) ≫ f.iso.hom := by
    rw [← cancel_mono f.target.ι]
    simpa only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc] using hM
  -- Separatedness extends the inverse on the chart and rules out further points above its image.
  have hinv : (a ⁻¹ᵁ f.target).ι ≫ e = (a ∣_ f.target) ≫ f.iso.inv ≫ f.source.ι := by
    have := AlgebraicGeometry.Opens.isDominant_homOfLE hDense hin
    apply ext_of_isDominant (X'.homOfLE hin)
    rw [Scheme.homOfLE_ι_assoc, ← morphismRestrict_ι, ← Category.assoc, hrestrict]
    simp
  have hout : a ⁻¹ᵁ f.target ≤ e ⁻¹ᵁ f.source := by
    intro x hx
    have eqx := congrArg (fun h : (a ⁻¹ᵁ f.target).toScheme ⟶ X => h ⟨x, hx⟩) hinv
    change e x = f.source.ι _ at eqx
    rw [Scheme.Hom.mem_preimage, eqx]
    exact Subtype.property _
  have mark (x : (e ⁻¹ᵁ f.source).toScheme) : a x.1 ∈ VY ↔ e x.1 ∈ V := by
    rw [hMpoint x, hVY, Scheme.Hom.apply_mem_image_iff, Scheme.Hom.apply_mem_image_iff,
      Scheme.Hom.mem_preimage]
    change ((e ∣_ f.source) x).1 ∈ V ↔ e x.1 ∈ V
    rw [morphismRestrict_base_coe]
  have hpre : a ⁻¹ᵁ VY = e ⁻¹ᵁ V := by
    ext x
    exact ⟨fun hx => (mark ⟨x, hout (htarget hx)⟩).mp hx,
      fun hx => (mark ⟨x, hV hx⟩).mpr hx⟩
  let jV := X.homOfLE hV ≫ f.iso.hom ≫ f.target.ι
  have haV : (e ⁻¹ᵁ V).ι ≫ a = (e ∣_ V) ≫ jV := by
    simpa [jV, j, Scheme.PartialIso.toPartialMap] using
      (eval (e ⁻¹ᵁ V).ι ((e ∣_ V) ≫ X.homOfLE hV) (by simp))
  have hjV : jV.opensRange = VY := by
    simp [jV, ← Category.assoc, Scheme.Hom.opensRange_comp, hVY]
  let : IsIso (e ∣_ V) := IsZariskiLocalAtTarget.restrict_of_le
    (MorphismProperty.isomorphisms Scheme) heM hV
  have hiso : a.resLE VY (e ⁻¹ᵁ V) hpre.ge =
      (e ∣_ V) ≫ jV.isoOpensRange.hom ≫ (Y.isoOfEq hjV).hom := by
    rw [← cancel_mono VY.ι]
    simp [haV]
  refine ⟨X', s', h'int, h'sep, h'ft, h'sm, e, he, a, h'proper, ⟨cV⟩, ha.symm, hap,
    inferInstance, hcomp, F, hFover, hFrat, htarget, hsource, ?_, hpre, ?_, ?_⟩
  · change _ = X'.homOfLE hsource ≫ F.toPartialMap.hom
    rw [hF, Scheme.homOfLE_ι_assoc]
  · rw [hiso]
    infer_instance
  · simpa [jV] using (Scheme.Hom.resLE_comp_ι a hpre.ge).trans haV

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction
