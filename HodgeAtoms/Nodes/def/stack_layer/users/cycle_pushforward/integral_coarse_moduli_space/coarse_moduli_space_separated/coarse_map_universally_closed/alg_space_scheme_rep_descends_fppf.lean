module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

import StacksFrontier.AlgebraicGeometry.Descent.AffineFppfFamilyEffective
import StacksFrontier.AlgebraicGeometry.Descent.Scheme.DescendedScheme
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.PuncturedSpectrumDescent.Cocycle
import TauCeti.AlgebraicGeometry.Descent.Fppf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Effective descent for a finite scheme representation of an algebraic space: let
`p : V ⟶ T` be flat, locally of finite presentation and surjective, let `F` be an
algebraic space on all schemes (hence an fppf sheaf) with a morphism
`q : F ⟶ h_T`, and suppose the pullback of `q` along `p` is represented by a scheme
`ZV` finite, flat, locally of finite presentation and surjective over `V`. Then `F`
itself is represented by a scheme `Z` finite, flat, locally of finite presentation
and surjective over `T`, compatibly with `q`: the descent datum on `ZV` relative to
the fppf cover `p` is effective because `ZV ⟶ V` is affine, and finiteness, flatness,
local finite presentation and surjectivity descend along `p` (Stacks Project,
Descent Lemmas 35.35.13 and 35.36.2; Tag 0DUE, middle part of the proof). -/
@[blueprint "alg_space_scheme_rep_descends_fppf"]
theorem algSpace_schemeRep_descends_fppf {T V : Scheme.{u}} (p : V ⟶ T)
    (hpflat : Flat p) (hplfp : LocallyOfFinitePresentation p) (hpsurj : Surjective p)
    {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj T)
    (hrep : ∃ (ZV : Scheme.{u})
      (eV : yoneda.obj ZV ≅ Limits.pullback (yoneda.map p) q) (pV : ZV ⟶ V),
      eV.hom ≫ Limits.pullback.fst (yoneda.map p) q = yoneda.map pV ∧
      IsFinite pV ∧ Flat pV ∧ LocallyOfFinitePresentation pV ∧ Surjective pV) :
    ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (pT : Z ⟶ T),
      e.hom ≫ q = yoneda.map pT ∧
      IsFinite pT ∧ Flat pT ∧ LocallyOfFinitePresentation pT ∧ Surjective pT := by
  obtain ⟨ZV, eV, pV, hcompatV, hfinV, hflatV, hlfpV, hsurjV⟩ := hrep
  classical
  letI : Flat p := hpflat
  letI : LocallyOfFinitePresentation p := hplfp
  letI : Surjective p := hpsurj
  letI : IsFinite pV := hfinV
  letI : Flat pV := hflatV
  letI : LocallyOfFinitePresentation pV := hlfpV
  -- The map from the representing scheme to `F`.
  set θ : yoneda.obj ZV ⟶ F :=
    eV.hom ≫ Limits.pullback.snd (yoneda.map p) q with hθdef
  have hθq : θ ≫ q = yoneda.map (pV ≫ p) := by
    rw [hθdef, Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hcompatV,
      ← Functor.map_comp]
  -- Maps to `ZV` are determined by their projection to `V` and their image in `F`.
  have extZV : ∀ {Y : Scheme.{u}} (a b : Y ⟶ ZV), a ≫ pV = b ≫ pV →
      yoneda.map a ≫ θ = yoneda.map b ≫ θ → a = b := by
    intro Y a b ha hb
    apply yoneda.map_injective
    have h : yoneda.map a ≫ eV.hom = yoneda.map b ≫ eV.hom := by
      apply Limits.pullback.hom_ext
      · simp only [Category.assoc, hcompatV, ← Functor.map_comp]
        rw [ha]
      · rw [Category.assoc, ← hθdef]
        exact hb
    calc yoneda.map a = yoneda.map a ≫ eV.hom ≫ eV.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = yoneda.map b ≫ eV.hom ≫ eV.inv := by rw [← Category.assoc, ← Category.assoc, h]
      _ = yoneda.map b := by rw [Iso.hom_inv_id, Category.comp_id]
  -- The two ways of moving a point of `ZV` to another point of `V`.
  obtain ⟨b1, hb1V, hb1θ⟩ : ∃ b1 : Limits.pullback (pV ≫ p) p ⟶ ZV,
      b1 ≫ pV = Limits.pullback.snd (pV ≫ p) p ∧
        yoneda.map b1 ≫ θ =
          yoneda.map (Limits.pullback.fst (pV ≫ p) p) ≫ θ := by
    set β : yoneda.obj (Limits.pullback (pV ≫ p) p) ⟶
        Limits.pullback (yoneda.map p) q :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.snd (pV ≫ p) p))
        (yoneda.map (Limits.pullback.fst (pV ≫ p) p) ≫ θ)
        (by rw [Category.assoc, hθq, ← Functor.map_comp, ← Functor.map_comp,
          Limits.pullback.condition]) with hβ
    refine ⟨Yoneda.fullyFaithful.preimage (β ≫ eV.inv), ?_, ?_⟩
    · apply yoneda.map_injective
      rw [Functor.map_comp, Yoneda.fullyFaithful.map_preimage]
      calc (β ≫ eV.inv) ≫ yoneda.map pV
          = β ≫ Limits.pullback.fst (yoneda.map p) q := by
            simp [← hcompatV, Category.assoc]
        _ = yoneda.map (Limits.pullback.snd (pV ≫ p) p) := by
            rw [hβ, Limits.pullback.lift_fst]
    · rw [Yoneda.fullyFaithful.map_preimage]
      calc (β ≫ eV.inv) ≫ θ
          = β ≫ Limits.pullback.snd (yoneda.map p) q := by
            simp [hθdef, Category.assoc]
        _ = yoneda.map (Limits.pullback.fst (pV ≫ p) p) ≫ θ := by
            rw [hβ, Limits.pullback.lift_snd]
  obtain ⟨b2, hb2V, hb2θ⟩ : ∃ b2 : Limits.pullback p (pV ≫ p) ⟶ ZV,
      b2 ≫ pV = Limits.pullback.fst p (pV ≫ p) ∧
        yoneda.map b2 ≫ θ =
          yoneda.map (Limits.pullback.snd p (pV ≫ p)) ≫ θ := by
    set β : yoneda.obj (Limits.pullback p (pV ≫ p)) ⟶
        Limits.pullback (yoneda.map p) q :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.fst p (pV ≫ p)))
        (yoneda.map (Limits.pullback.snd p (pV ≫ p)) ≫ θ)
        (by rw [Category.assoc, hθq, ← Functor.map_comp, ← Functor.map_comp,
          Limits.pullback.condition]) with hβ
    refine ⟨Yoneda.fullyFaithful.preimage (β ≫ eV.inv), ?_, ?_⟩
    · apply yoneda.map_injective
      rw [Functor.map_comp, Yoneda.fullyFaithful.map_preimage]
      calc (β ≫ eV.inv) ≫ yoneda.map pV
          = β ≫ Limits.pullback.fst (yoneda.map p) q := by
            simp [← hcompatV, Category.assoc]
        _ = yoneda.map (Limits.pullback.fst p (pV ≫ p)) := by
            rw [hβ, Limits.pullback.lift_fst]
    · rw [Yoneda.fullyFaithful.map_preimage]
      calc (β ≫ eV.inv) ≫ θ
          = β ≫ Limits.pullback.snd (yoneda.map p) q := by
            simp [hθdef, Category.assoc]
        _ = yoneda.map (Limits.pullback.snd p (pV ≫ p)) ≫ θ := by
            rw [hβ, Limits.pullback.lift_snd]
  -- The gluing isomorphism of fibre products.
  obtain ⟨iiso, hi1, hisnd, hi2⟩ :
      ∃ i : Limits.pullback (pV ≫ p) p ≅ Limits.pullback p (pV ≫ p),
        i.hom ≫ Limits.pullback.fst p (pV ≫ p) =
            Limits.pullback.fst (pV ≫ p) p ≫ pV ∧
          i.hom ≫ Limits.pullback.snd p (pV ≫ p) = b1 ∧
          i.hom ≫ Limits.pullback.snd p (pV ≫ p) ≫ pV =
            Limits.pullback.snd (pV ≫ p) p := by
    have h1 : (Limits.pullback.fst (pV ≫ p) p ≫ pV) ≫ p = b1 ≫ (pV ≫ p) := by
      rw [← Category.assoc, hb1V, Category.assoc]
      exact Limits.pullback.condition
    have h2 : b2 ≫ (pV ≫ p) = (Limits.pullback.snd p (pV ≫ p) ≫ pV) ≫ p := by
      rw [← Category.assoc, hb2V, Category.assoc]
      exact Limits.pullback.condition
    set ihom : Limits.pullback (pV ≫ p) p ⟶ Limits.pullback p (pV ≫ p) :=
      Limits.pullback.lift (Limits.pullback.fst (pV ≫ p) p ≫ pV) b1 h1 with hihomdef
    set iinv : Limits.pullback p (pV ≫ p) ⟶ Limits.pullback (pV ≫ p) p :=
      Limits.pullback.lift b2 (Limits.pullback.snd p (pV ≫ p) ≫ pV) h2 with hiinvdef
    have hihom_fst : ihom ≫ Limits.pullback.fst p (pV ≫ p) =
        Limits.pullback.fst (pV ≫ p) p ≫ pV := Limits.pullback.lift_fst _ _ _
    have hihom_snd : ihom ≫ Limits.pullback.snd p (pV ≫ p) = b1 :=
      Limits.pullback.lift_snd _ _ _
    have hihom_sndV : ihom ≫ Limits.pullback.snd p (pV ≫ p) ≫ pV =
        Limits.pullback.snd (pV ≫ p) p := by rw [← Category.assoc, hihom_snd, hb1V]
    refine ⟨{ hom := ihom
              inv := iinv
              hom_inv_id := ?_
              inv_hom_id := ?_ }, hihom_fst, hihom_snd, hihom_sndV⟩
    · apply Limits.pullback.hom_ext
      · show (Limits.pullback.lift (Limits.pullback.fst (pV ≫ p) p ≫ pV) b1 h1 ≫
            Limits.pullback.lift b2 (Limits.pullback.snd p (pV ≫ p) ≫ pV) h2) ≫
          Limits.pullback.fst (pV ≫ p) p = _
        rw [Category.assoc, Limits.pullback.lift_fst]
        apply extZV
        · rw [Category.assoc, hb2V, Limits.pullback.lift_fst, Category.id_comp]
        · rw [Functor.map_comp, Category.assoc, hb2θ, ← Category.assoc,
            ← Functor.map_comp, Limits.pullback.lift_snd, hb1θ, Category.id_comp]
      · show (Limits.pullback.lift (Limits.pullback.fst (pV ≫ p) p ≫ pV) b1 h1 ≫
            Limits.pullback.lift b2 (Limits.pullback.snd p (pV ≫ p) ≫ pV) h2) ≫
          Limits.pullback.snd (pV ≫ p) p = _
        rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc,
          Limits.pullback.lift_snd, hb1V, Category.id_comp]
    · apply Limits.pullback.hom_ext
      · show (Limits.pullback.lift b2 (Limits.pullback.snd p (pV ≫ p) ≫ pV) h2 ≫
            Limits.pullback.lift (Limits.pullback.fst (pV ≫ p) p ≫ pV) b1 h1) ≫
          Limits.pullback.fst p (pV ≫ p) = _
        rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc,
          Limits.pullback.lift_fst, hb2V, Category.id_comp]
      · show (Limits.pullback.lift b2 (Limits.pullback.snd p (pV ≫ p) ≫ pV) h2 ≫
            Limits.pullback.lift (Limits.pullback.fst (pV ≫ p) p ≫ pV) b1 h1) ≫
          Limits.pullback.snd p (pV ≫ p) = _
        rw [Category.assoc, Limits.pullback.lift_snd]
        apply extZV
        · rw [Category.assoc, hb1V, Limits.pullback.lift_snd, Category.id_comp]
        · rw [Functor.map_comp, Category.assoc, hb1θ, ← Category.assoc,
            ← Functor.map_comp, Limits.pullback.lift_fst, hb2θ, Category.id_comp]
  -- The action on generalised points preserves the map to `F`.
  have hactθ : ∀ {Y : Scheme.{u}} (v : Y ⟶ ZV) (x : Y ⟶ V) (h : v ≫ pV ≫ p = x ≫ p),
      yoneda.map (Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom v x h) ≫ θ =
        yoneda.map v ≫ θ := by
    intro Y v x h
    rw [Stacks.AlgebraicGeometry.DescentDatum.actPullback]
    simp only [Over.mk_hom]
    rw [hisnd, Functor.map_comp, Category.assoc, hb1θ, ← Category.assoc,
      ← Functor.map_comp, Limits.pullback.lift_fst]
  have hactV : ∀ {Y : Scheme.{u}} (v : Y ⟶ ZV) (x : Y ⟶ V) (h : v ≫ pV ≫ p = x ≫ p),
      Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom v x h ≫ pV = x := by
    intro Y v x h
    rw [Stacks.AlgebraicGeometry.DescentDatum.actPullback]
    simp only [Over.mk_hom]
    rw [Category.assoc, Category.assoc, hi2, Limits.pullback.lift_snd]
  have hcoc : Stacks.AlgebraicGeometry.DescentDatum.ActPullbackLaw (Over.mk pV) iiso.hom := by
    intro Z v x y hv hw hvx
    apply extZV
    · rw [hactV, hactV]
    · rw [hactθ, hactθ, hactθ]
  -- The descent datum and its descended scheme.
  set Dd : Stacks.AlgebraicGeometry.DescentDatum p :=
    Stacks.AlgebraicGeometry.DescentDatum.ofPullbackIso (Over.mk pV) iiso hi1 hi2 hcoc with hDddef
  have hDover : Dd.over = Over.mk pV :=
    Stacks.AlgebraicGeometry.DescentDatum.ofPullbackIso_over _ _ _ _ _
  have haff : IsAffineHom Dd.over.hom := by
    rw [hDover]
    exact @IsFinite.toIsAffineHom ZV V pV hfinV
  have hEff : Dd.IsEffective :=
    Dd.isEffective_of_isAffineHom_of_locallyOfFinitePresentation haff
  obtain ⟨Q⟩ := Dd.nonempty_descended_of_isEffective hEff
  set Z : Scheme.{u} := Q.base.left with hZdef
  set pT : Z ⟶ T := Q.base.hom with hpTdef
  set proj : ZV ⟶ Z := Q.proj with hprojdef
  have hQpb : IsPullback pV proj p pT := Q.isPullback
  have hQw : pV ≫ p = proj ≫ pT := hQpb.w
  -- The descended pullback is identified with `ZV` over `V`.
  set Φ : Limits.pullback pT p ⟶ ZV :=
    hQpb.lift (Limits.pullback.snd pT p) (Limits.pullback.fst pT p)
      Limits.pullback.condition.symm with hΦdef
  have hΦV : Φ ≫ pV = Limits.pullback.snd pT p := hQpb.lift_fst _ _ _
  have hΦproj : Φ ≫ proj = Limits.pullback.fst pT p := hQpb.lift_snd _ _ _
  set Ψ : ZV ⟶ Limits.pullback pT p :=
    Limits.pullback.lift proj pV hQw.symm with hΨdef
  have hΨfst : Ψ ≫ Limits.pullback.fst pT p = proj := Limits.pullback.lift_fst _ _ _
  have hΨsnd : Ψ ≫ Limits.pullback.snd pT p = pV := Limits.pullback.lift_snd _ _ _
  have hΦΨ : Φ ≫ Ψ = 𝟙 (Limits.pullback pT p) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hΨfst, hΦproj, Category.id_comp]
    · rw [Category.assoc, hΨsnd, hΦV, Category.id_comp]
  have hΨΦ : Ψ ≫ Φ = 𝟙 ZV := by
    apply hQpb.hom_ext
    · rw [Category.assoc, hΦV, hΨsnd, Category.id_comp]
    · rw [Category.assoc, hΦproj, hΨfst, Category.id_comp]
  -- Invariance of the projection under the gluing.
  have htrans : iiso.hom ≫ Limits.pullback.snd p (pV ≫ p) ≫ proj =
      Limits.pullback.fst (pV ≫ p) p ≫ proj := by
    have h := Q.proj_invariant
    have hglu : Dd.transitionPullbackIso.hom = iiso.hom :=
      Stacks.AlgebraicGeometry.DescentDatum.ofPullbackIso_gluingPullbackIso_hom (Over.mk pV) iiso hi1 hi2 hcoc
    rw [hglu] at h
    exact h
  have hactproj : ∀ {Y : Scheme.{u}} (v : Y ⟶ ZV) (x : Y ⟶ V) (h : v ≫ pV ≫ p = x ≫ p),
      Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom v x h ≫ proj = v ≫ proj := by
    intro Y v x h
    rw [Stacks.AlgebraicGeometry.DescentDatum.actPullback]
    simp only [Over.mk_hom]
    rw [Category.assoc, Category.assoc, htrans, ← Category.assoc,
      Limits.pullback.lift_fst]
  -- `Φ` carries a point of the pullback to the visible point moved by the gluing.
  have hΦact : ∀ {Y : Scheme.{u}} (l1 l2 : Y ⟶ Limits.pullback pT p),
      l1 ≫ Limits.pullback.fst pT p = l2 ≫ Limits.pullback.fst pT p →
      ∀ h : (l1 ≫ Φ) ≫ pV ≫ p = (l2 ≫ Limits.pullback.snd pT p) ≫ p,
        l2 ≫ Φ = Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom (l1 ≫ Φ)
          (l2 ≫ Limits.pullback.snd pT p) h := by
    intro Y l1 l2 hz h
    apply hQpb.hom_ext
    · rw [Category.assoc, hΦV, hactV]
    · rw [Category.assoc, hΦproj, hactproj, Category.assoc, hΦproj, hz]
  set Φiso : Limits.pullback pT p ≅ ZV :=
    { hom := Φ, inv := Ψ, hom_inv_id := hΦΨ, inv_hom_id := hΨΦ } with hΦisodef
  haveI : IsIso Φ := ⟨⟨Ψ, hΦΨ, hΨΦ⟩⟩
  have hsurjT : Surjective pT := by
    refine ⟨fun t => ?_⟩
    obtain ⟨v, hv⟩ := hpsurj.surj t
    obtain ⟨z, hz⟩ := hsurjV.surj v
    refine ⟨Limits.pullback.fst pT p (Ψ z), ?_⟩
    have hsndΨ : Limits.pullback.snd pT p (Ψ z) = v := by
      have h := congrFun (congrArg (fun f : ZV ⟶ V => (f : ZV → V)) hΨsnd) z
      exact h.trans hz
    calc pT (Limits.pullback.fst pT p (Ψ z))
        = p (Limits.pullback.snd pT p (Ψ z)) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
            Limits.pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      _ = p v := by rw [hsndΨ]
      _ = t := hv
  have hprops : IsFinite pT ∧ Flat pT ∧ LocallyOfFinitePresentation pT ∧
      Surjective pT := by
    set Φ'iso : Limits.pullback p pT ≅ ZV :=
      (Limits.pullbackSymmetry pT p).symm ≪≫ Φiso with hΦ'isodef
    set Φ' : Limits.pullback p pT ⟶ ZV := Φ'iso.hom with hΦ'def
    haveI : IsIso Φ' := inferInstanceAs (IsIso Φ'iso.hom)
    have hΦ'V : Φ' ≫ pV = Limits.pullback.fst p pT := by
      have h1 : Φ' = (Limits.pullbackSymmetry pT p).inv ≫ Φ := rfl
      rw [h1, Category.assoc, hΦV, ← Limits.pullbackSymmetry_hom_comp_fst,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hfinfst : IsFinite (Limits.pullback.fst p pT) := by
      rw [← hΦ'V]; infer_instance
    have hflatfst : Flat (Limits.pullback.fst p pT) := by
      rw [← hΦ'V]; infer_instance
    have hlfpfst : LocallyOfFinitePresentation (Limits.pullback.fst p pT) := by
      rw [← hΦ'V]; infer_instance
    have hdesc := MorphismProperty.DescendsAlong.of_isPullback
      (P := (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation))
      (Q := (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation))
      (IsPullback.of_hasPullback p pT) ⟨⟨hpsurj, hpflat⟩, hplfp⟩
      ⟨⟨hfinfst, hflatfst⟩, hlfpfst⟩
    exact ⟨hdesc.1.1, hdesc.1.2, hdesc.2, hsurjT⟩
  -- Singleton fppf descent for sections of a sheaf.
  have hamal : ∀ (Ppres : SchemePresheaf.{u})
      (hP : Presheaf.IsSheaf Scheme.fppfTopology Ppres)
      {X T : Scheme.{u}} (π : X ⟶ T) [Flat π] [Surjective π]
      [LocallyOfFinitePresentation π] (a : Ppres.obj (op X))
      (h : ∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ X), p₁ ≫ π = p₂ ≫ π →
        Ppres.map p₁.op a = Ppres.map p₂.op a),
      ∃ b, Ppres.map π.op b = a := by
    intro Ppres hP X T π _ _ _ a h
    have hP' : Presieve.IsSheaf Scheme.fppfTopology Ppres :=
      (isSheaf_iff_isSheaf_of_type _ Ppres).1 hP
    have hr : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage
    have hfor : Presieve.IsSheafFor Ppres (Presieve.singleton π) :=
      hP'.isSheafFor _ hr
    have hfor' := (Presieve.isSheafFor_singleton.mp hfor) a (fun {Y} p₁ p₂ h' => h p₁ p₂ h')
    exact ⟨hfor'.choose, hfor'.choose_spec.1⟩
  have hsep : ∀ (Ppres : SchemePresheaf.{u})
      (hP : Presheaf.IsSheaf Scheme.fppfTopology Ppres)
      {X T : Scheme.{u}} (π : X ⟶ T) [Flat π] [Surjective π]
      [LocallyOfFinitePresentation π] {a b : Ppres.obj (op T)},
      Ppres.map π.op a = Ppres.map π.op b → a = b := by
    intro Ppres hP X T π _ _ _ a b hab
    have hP' : Presieve.IsSheaf Scheme.fppfTopology Ppres :=
      (isSheaf_iff_isSheaf_of_type _ Ppres).1 hP
    have hr : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage
    have hsep' : Presieve.IsSeparatedFor Ppres (Sieve.generate (Presieve.singleton π)).arrows :=
      hP'.isSeparated _ hr
    have hsep'' : Presieve.IsSeparatedFor Ppres (Presieve.singleton π) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep'
    exact Presieve.isSeparatedFor_singleton.mp hsep'' hab
  have happ : ∀ {A B : Type u} {α β : A ⟶ B} (h : α = β) (x : A), α x = β x := by
    intro A B α β h x
    rw [h]
  have hθapp_inj : ∀ {Y : Scheme.{u}} {w1 w2 : Y ⟶ ZV},
      θ.app (op Y) w1 = θ.app (op Y) w2 → yoneda.map w1 ≫ θ = yoneda.map w2 ≫ θ := by
    intro Y w1 w2 h
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_apply, NatTrans.comp_app, comp_apply, yoneda_map_app, TypeCat.ofHom_apply,
      Category.id_comp]
    exact h
  have hactθapp : ∀ {Y : Scheme.{u}} (v : Y ⟶ ZV) (x : Y ⟶ V) (h : v ≫ pV ≫ p = x ≫ p),
      θ.app (op Y) (Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom v x h) =
        θ.app (op Y) v := by
    intro Y v x h
    have h2 := happ (congrArg (fun α : yoneda.obj Y ⟶ F => α.app (op Y)) (hactθ v x h)) (𝟙 Y)
    simpa using h2
  have hexists : ∃ e : yoneda.obj Z ≅ F, e.hom ≫ q = yoneda.map pT ∧
      yoneda.map (Limits.pullback.fst pT p) ≫ e.hom = yoneda.map Φ ≫ θ := by
    -- The section of `F` over the pullback, and its descent to `Z`.
    set sP : F.obj (op (Limits.pullback pT p)) :=
      θ.app (op (Limits.pullback pT p)) Φ with hsPdef
    have hθnat : ∀ {Y : Scheme.{u}} (a : Y ⟶ Limits.pullback pT p),
        F.map a.op sP = θ.app (op Y) (a ≫ Φ) := by
      intro Y a
      have h := happ (θ.naturality a.op) Φ
      simpa [hsPdef] using h.symm
    have hsPcompat : ∀ {Y : Scheme.{u}} (a1 a2 : Y ⟶ Limits.pullback pT p),
        a1 ≫ Limits.pullback.fst pT p = a2 ≫ Limits.pullback.fst pT p →
        F.map a1.op sP = F.map a2.op sP := by
      intro Y a1 a2 ha
      have hproof : (a1 ≫ Φ) ≫ pV ≫ p = (a2 ≫ Limits.pullback.snd pT p) ≫ p := by
        have e1 : (a1 ≫ Φ) ≫ pV = a1 ≫ Limits.pullback.snd pT p := by
          rw [Category.assoc, hΦV]
        have e2 : (a1 ≫ Limits.pullback.snd pT p) ≫ p =
            (a2 ≫ Limits.pullback.snd pT p) ≫ p := by
          simp only [Category.assoc, ← Limits.pullback.condition]
          rw [← Category.assoc, ← Category.assoc, ha]
        calc (a1 ≫ Φ) ≫ pV ≫ p = (a1 ≫ Limits.pullback.snd pT p) ≫ p := by
              rw [← Category.assoc, e1]
          _ = (a2 ≫ Limits.pullback.snd pT p) ≫ p := e2
      rw [hθnat a1, hθnat a2, hΦact a1 a2 ha hproof]
      exact (hactθapp (a1 ≫ Φ) (a2 ≫ Limits.pullback.snd pT p) hproof).symm
    obtain ⟨sZ, hsZ⟩ := hamal F hF.isSheaf (Limits.pullback.fst pT p) sP hsPcompat
    set eta : yoneda.obj Z ⟶ F := yonedaEquiv.symm sZ with hetadef
    have heta_id : eta.app (op Z) (𝟙 Z) = sZ := by simp [hetadef]
    have heta_app : ∀ {Y : Scheme.{u}} (z : Y ⟶ Z),
        eta.app (op Y) z = F.map z.op sZ := by
      intro Y z
      rw [← map_yonedaEquiv eta z]
      simp [hetadef]
    have hetaP : yoneda.map (Limits.pullback.fst pT p) ≫ eta =
        yoneda.map Φ ≫ θ := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_apply, NatTrans.comp_app, comp_apply, yoneda_map_app, TypeCat.ofHom_apply,
        Category.id_comp, heta_app, hsZ, ← hsPdef]
    have hq_app_sP : q.app (op (Limits.pullback pT p)) sP =
        Limits.pullback.snd pT p ≫ p := by
      have h := happ (congrArg (fun α : yoneda.obj ZV ⟶ yoneda.obj T => α.app (op (Limits.pullback pT p))) hθq) Φ
      simp only [NatTrans.comp_app, comp_apply, hsPdef] at h
      have h2 : q.app (op (Limits.pullback pT p)) sP = Φ ≫ pV ≫ p := h
      rw [← Category.assoc, hΦV] at h2
      exact h2
    have hetaq : eta ≫ q = yoneda.map pT := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_apply, NatTrans.comp_app, comp_apply, heta_id,
        yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp]
      have hsh : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
        (isSheaf_iff_isSheaf_of_type _ (yoneda.obj T)).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
      apply hsep (yoneda.obj T) hsh (Limits.pullback.fst pT p)
      show Limits.pullback.fst pT p ≫ q.app (op Z) sZ =
        Limits.pullback.fst pT p ≫ pT
      have hnat : q.app (op (Limits.pullback pT p)) (F.map (Limits.pullback.fst pT p).op sZ) =
          Limits.pullback.fst pT p ≫ q.app (op Z) sZ := by
        have h := happ (q.naturality (Limits.pullback.fst pT p).op) sZ
        simpa using h
      rw [← hnat, hsZ, hq_app_sP]
      exact Limits.pullback.condition.symm
    have heta_lift : ∀ {Y : Scheme.{u}} (l : Y ⟶ Limits.pullback pT p),
        eta.app (op Y) (l ≫ Limits.pullback.fst pT p) = θ.app (op Y) (l ≫ Φ) := by
      intro Y l
      have h := happ (congrArg (fun α : yoneda.obj (Limits.pullback pT p) ⟶ F => α.app (op Y)) hetaP) l
      simpa using h
    have hRinj : ∀ {Y : Scheme.{u}} (g : Y ⟶ V) {z1 z2 : Y ⟶ Z},
        z1 ≫ pT = g ≫ p → z2 ≫ pT = g ≫ p →
        eta.app (op Y) z1 = eta.app (op Y) z2 → z1 = z2 := by
      intro Y g z1 z2 hz1 hz2 heta
      set l1 : Y ⟶ Limits.pullback pT p := Limits.pullback.lift z1 g hz1 with hl1def
      set l2 : Y ⟶ Limits.pullback pT p := Limits.pullback.lift z2 g hz2 with hl2def
      have hl1fst : l1 ≫ Limits.pullback.fst pT p = z1 := Limits.pullback.lift_fst _ _ _
      have hl2fst : l2 ≫ Limits.pullback.fst pT p = z2 := Limits.pullback.lift_fst _ _ _
      have hl : l1 = l2 := by
        apply (cancel_mono Φ).mp
        apply extZV
        · rw [Category.assoc, Category.assoc, hΦV,
            Limits.pullback.lift_snd, Limits.pullback.lift_snd]
        · apply hθapp_inj
          rw [← heta_lift l1, ← heta_lift l2, hl1fst, hl2fst]
          exact heta
      calc z1 = l1 ≫ Limits.pullback.fst pT p := hl1fst.symm
        _ = l2 ≫ Limits.pullback.fst pT p := by rw [hl]
        _ = z2 := hl2fst
    have hRsuj : ∀ {Y : Scheme.{u}} (g : Y ⟶ V) (f : F.obj (op Y)),
        q.app (op Y) f = g ≫ p →
        ∃ z : Y ⟶ Z, z ≫ pT = g ≫ p ∧ eta.app (op Y) z = f := by
      intro Y g f hf
      set α : yoneda.obj Y ⟶ yoneda.obj ZV :=
        Limits.pullback.lift (yoneda.map g) (yonedaEquiv.symm f) (by
          apply yonedaEquiv.injective
          simp only [yonedaEquiv_apply, NatTrans.comp_app, comp_apply, yoneda_map_app, TypeCat.ofHom_apply,
            Category.id_comp]
          simp [hf]) ≫ eV.inv with hαdef
      set w : Y ⟶ ZV := Yoneda.fullyFaithful.preimage α with hwdef
      have hwα : yoneda.map w = α := Yoneda.fullyFaithful.map_preimage _
      have hwV : w ≫ pV = g := by
        apply yoneda.map_injective
        rw [Functor.map_comp, hwα]
        simp [hαdef, ← hcompatV, Category.assoc]
      have hwθ : θ.app (op Y) w = f := by
        have h1 : yoneda.map w ≫ θ = yonedaEquiv.symm f := by
          rw [hwα]
          calc α ≫ θ = Limits.pullback.lift (yoneda.map g) (yonedaEquiv.symm f)
                (by
                  apply yonedaEquiv.injective
                  simp only [yonedaEquiv_apply, NatTrans.comp_app, comp_apply,
                    yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp]
                  simp [hf]) ≫ Limits.pullback.snd (yoneda.map p) q := by
                simp [hαdef, hθdef, Category.assoc]
            _ = yonedaEquiv.symm f := Limits.pullback.lift_snd _ _ _
        have h2 := happ (congrArg (fun α' : yoneda.obj Y ⟶ F => α'.app (op Y)) h1) (𝟙 Y)
        simpa using h2
      set l : Y ⟶ Limits.pullback pT p := w ≫ Ψ with hldef
      have hlΦ : l ≫ Φ = w := by rw [hldef, Category.assoc, hΨΦ, Category.comp_id]
      have hlsnd : l ≫ Limits.pullback.snd pT p = g := by
        calc l ≫ Limits.pullback.snd pT p = w ≫ pV := by
              rw [hldef, Category.assoc, hΨsnd]
          _ = g := hwV
      refine ⟨l ≫ Limits.pullback.fst pT p, ?_, ?_⟩
      · calc (l ≫ Limits.pullback.fst pT p) ≫ pT
            = l ≫ (Limits.pullback.snd pT p ≫ p) := by
              rw [Category.assoc, Limits.pullback.condition]
          _ = g ≫ p := by rw [← Category.assoc, hlsnd]
      · rw [heta_lift l, hlΦ]
        exact hwθ
    have heta_iso : IsIso eta := by
      have hbij : ∀ Xop : Schemeᵒᵖ, IsIso (eta.app Xop) := by
        intro Xop
        rw [isIso_iff_bijective]
        obtain ⟨X⟩ := Xop
        refine ⟨?_, ?_⟩
        · intro z1 z2 hz
          have hqapp : ∀ z : X ⟶ Z, q.app (op X) (eta.app (op X) z) = z ≫ pT := by
            intro z
            have h := happ (congrArg (fun α : yoneda.obj Z ⟶ yoneda.obj T => α.app (op X)) hetaq) z
            simpa using h
          have ht : z1 ≫ pT = z2 ≫ pT := by
            rw [← hqapp z1, ← hqapp z2, hz]
          have hπz : Limits.pullback.fst (z1 ≫ pT) p ≫ z1 =
              Limits.pullback.fst (z1 ≫ pT) p ≫ z2 := by
            apply hRinj (Limits.pullback.snd (z1 ≫ pT) p)
            · rw [Category.assoc, Limits.pullback.condition]
            · rw [Category.assoc, ← ht, Limits.pullback.condition]
            · have e1 : eta.app (op (Limits.pullback (z1 ≫ pT) p))
                  (Limits.pullback.fst (z1 ≫ pT) p ≫ z1) =
                  F.map (Limits.pullback.fst (z1 ≫ pT) p).op (eta.app (op X) z1) := by
                have h := happ (eta.naturality (Limits.pullback.fst (z1 ≫ pT) p).op) z1
                simpa using h
              have e2 : eta.app (op (Limits.pullback (z1 ≫ pT) p))
                  (Limits.pullback.fst (z1 ≫ pT) p ≫ z2) =
                  F.map (Limits.pullback.fst (z1 ≫ pT) p).op (eta.app (op X) z2) := by
                have h := happ (eta.naturality (Limits.pullback.fst (z1 ≫ pT) p).op) z2
                simpa using h
              rw [e1, e2, hz]
          have hsh : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj Z) :=
            (isSheaf_iff_isSheaf_of_type _ (yoneda.obj Z)).2
              (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
          exact hsep (yoneda.obj Z) hsh (Limits.pullback.fst (z1 ≫ pT) p) hπz
        · intro f
          set t : X ⟶ T := q.app (op X) f with htdef
          set π : Limits.pullback t p ⟶ X := Limits.pullback.fst t p with hπdef
          set g : Limits.pullback t p ⟶ V := Limits.pullback.snd t p with hgdef
          have hfV : q.app (op (Limits.pullback t p)) (F.map π.op f) = g ≫ p := by
            have hnat : q.app (op (Limits.pullback t p)) (F.map π.op f) = π ≫ t := by
              have h := happ (q.naturality π.op) f
              simpa [htdef] using h
            rw [hnat]
            simp only [hπdef, hgdef]
            exact Limits.pullback.condition
          obtain ⟨zV, hzV1, hzV2⟩ := hRsuj g (F.map π.op f) hfV
          set Lx : Limits.pullback t p ⟶ Limits.pullback pT p :=
            Limits.pullback.lift zV g hzV1 with hLxdef
          have hLxfst : Lx ≫ Limits.pullback.fst pT p = zV := Limits.pullback.lift_fst _ _ _
          have hLxsnd : Lx ≫ Limits.pullback.snd pT p = g := Limits.pullback.lift_snd _ _ _
          have hcomp : ∀ {Y : Scheme.{u}} (a1 a2 : Y ⟶ Limits.pullback t p),
              a1 ≫ π = a2 ≫ π → a1 ≫ zV = a2 ≫ zV := by
            intro Y a1 a2 haπ
            set l1 : Y ⟶ Limits.pullback pT p := a1 ≫ Lx with hl1def
            set l2 : Y ⟶ Limits.pullback pT p := a2 ≫ Lx with hl2def
            have heta1 : eta.app (op Y) (a1 ≫ zV) = F.map (a1 ≫ π).op f := by
              have h1 : eta.app (op Y) (a1 ≫ zV) =
                  F.map a1.op (eta.app (op (Limits.pullback t p)) zV) := by
                have h := happ (eta.naturality a1.op) zV
                simpa using h
              rw [h1, hzV2]
              rw [op_comp, Functor.map_comp, comp_apply]
            have heta2 : eta.app (op Y) (a2 ≫ zV) = F.map (a2 ≫ π).op f := by
              have h1 : eta.app (op Y) (a2 ≫ zV) =
                  F.map a2.op (eta.app (op (Limits.pullback t p)) zV) := by
                have h := happ (eta.naturality a2.op) zV
                simpa using h
              rw [h1, hzV2]
              rw [op_comp, Functor.map_comp, comp_apply]
            have efst1 : l1 ≫ Limits.pullback.fst pT p = a1 ≫ zV := by
              rw [hl1def, Category.assoc, hLxfst]
            have efst2 : l2 ≫ Limits.pullback.fst pT p = a2 ≫ zV := by
              rw [hl2def, Category.assoc, hLxfst]
            have esnd1 : l1 ≫ Limits.pullback.snd pT p = a1 ≫ g := by
              rw [hl1def, Category.assoc, hLxsnd]
            have esnd2 : l2 ≫ Limits.pullback.snd pT p = a2 ≫ g := by
              rw [hl2def, Category.assoc, hLxsnd]
            have hθeq : θ.app (op Y) (l1 ≫ Φ) = θ.app (op Y) (l2 ≫ Φ) := by
              rw [← heta_lift l1, ← heta_lift l2, efst1, efst2, heta1, heta2, haπ]
            have hproof : (l1 ≫ Φ) ≫ pV ≫ p = (l2 ≫ Limits.pullback.snd pT p) ≫ p := by
              have e1 : (l1 ≫ Φ) ≫ pV = l1 ≫ Limits.pullback.snd pT p := by
                rw [Category.assoc, hΦV]
              calc (l1 ≫ Φ) ≫ pV ≫ p = (a1 ≫ π) ≫ t := by
                    rw [← Category.assoc, e1, esnd1, Category.assoc]
                    simp only [hgdef, hπdef, Category.assoc, ← Limits.pullback.condition]
                _ = (a2 ≫ π) ≫ t := by rw [haπ]
                _ = (l2 ≫ Limits.pullback.snd pT p) ≫ p := by
                    rw [esnd2, Category.assoc]
                    simp only [hgdef, hπdef, Category.assoc, ← Limits.pullback.condition]
            have hwact : l2 ≫ Φ = Stacks.AlgebraicGeometry.DescentDatum.actPullback (Over.mk pV) iiso.hom (l1 ≫ Φ)
                (l2 ≫ Limits.pullback.snd pT p) hproof := by
              apply extZV
              · rw [hactV, Category.assoc, hΦV]
              · rw [hactθ]
                exact hθapp_inj hθeq.symm
            have hz1eq : (l1 ≫ Limits.pullback.fst pT p) ≫ pT =
                (l2 ≫ Limits.pullback.snd pT p) ≫ p := by
              calc (l1 ≫ Limits.pullback.fst pT p) ≫ pT = (a1 ≫ π) ≫ t := by
                    rw [efst1, Category.assoc, hzV1, ← Category.assoc, Category.assoc]
                    simp only [hgdef, hπdef, Category.assoc, ← Limits.pullback.condition]
                _ = (a2 ≫ π) ≫ t := by rw [haπ]
                _ = (l2 ≫ Limits.pullback.snd pT p) ≫ p := by
                    rw [esnd2, Category.assoc]
                    simp only [hgdef, hπdef, Category.assoc, ← Limits.pullback.condition]
            set l2' : Y ⟶ Limits.pullback pT p :=
              Limits.pullback.lift (l1 ≫ Limits.pullback.fst pT p)
                (l2 ≫ Limits.pullback.snd pT p) hz1eq with hl2'def
            have hl2'fst : l2' ≫ Limits.pullback.fst pT p =
                l1 ≫ Limits.pullback.fst pT p := Limits.pullback.lift_fst _ _ _
            have hl2'snd : l2' ≫ Limits.pullback.snd pT p =
                l2 ≫ Limits.pullback.snd pT p := Limits.pullback.lift_snd _ _ _
            have hll : l2' = l2 := by
              apply (cancel_mono Φ).mp
              rw [hΦact l1 l2' (by rw [hl2'fst]) (hproof.trans (by rw [hl2'snd])), hwact]
              exact Stacks.AlgebraicGeometry.DescentDatum.actPullback_congr (Over.mk pV) iiso.hom rfl hl2'snd _ _
            calc a1 ≫ zV = l1 ≫ Limits.pullback.fst pT p := efst1.symm
              _ = l2' ≫ Limits.pullback.fst pT p := hl2'fst.symm
              _ = l2 ≫ Limits.pullback.fst pT p := by rw [hll]
              _ = a2 ≫ zV := efst2
          have hsh : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj Z) :=
            (isSheaf_iff_isSheaf_of_type _ (yoneda.obj Z)).2
              (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
          obtain ⟨z, hz⟩ := hamal (yoneda.obj Z) hsh π zV hcomp
          have hz' : π ≫ z = zV := hz
          refine ⟨z, ?_⟩
          apply hsep F hF.isSheaf π
          have e1 : F.map π.op (eta.app (op X) z) =
              eta.app (op (Limits.pullback t p)) (π ≫ z) := by
            have h := happ (eta.naturality π.op) z
            simpa using h.symm
          rw [e1, hz', hzV2]
      haveI : ∀ Xop : Schemeᵒᵖ, IsIso (eta.app Xop) := hbij
      exact NatIso.isIso_of_isIso_app eta
    exact ⟨asIso eta, hetaq, hetaP⟩
  obtain ⟨e, heq, _heΦ⟩ := hexists
  exact ⟨Z, e, pT, heq, hprops⟩

end HodgeAtoms.Stack
