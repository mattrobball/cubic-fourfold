module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.restrict_toric_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.centred_toroidal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex.api
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Over a neighbourhood of a closed point of the target, a toroidal morphism is the base change
of a toric morphism of toric varieties along an étale chart into an affine toric variety. -/
theorem exists_toroidal_morphism_chart {W Y : Over 𝐒}
    [IsIntegral W.left] [IsProper W.hom] [IsIntegral Y.left] [IsProper Y.hom]
    {U : W.left.Opens} {UY : Y.left.Opens} (g : W ⟶ Y)
    (h : IsToroidalMorphism U UY g) (q : Y.left) (hq : IsClosed ({q} : Set Y.left)) :
    ∃ (n : ℕ) (S : AddSubmonoid (Fin n → ℤ)) (V : Y.left.Opens) (hqV : q ∈ V)
      (X₀ X₁ : ToricVariety) (φ : X₀.X.left ≅ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (t : X₁.X ⟶ X₀.X)
      (b : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin X₀.rank))
      (κ : V.toScheme ⟶ X₀.X.left) (a : (g.left ⁻¹ᵁ V).toScheme ⟶ X₁.X.left),
      S.FG ∧
      (∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S) ∧
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) ∧
      φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = X₀.X.hom ∧
      (∀ p : X₀.X.left, p ∈ Set.range X₀.embedding.left ↔
        ∀ x : S, AddMonoidAlgebra.single x (1 : ℂ) ∉ (φ.hom p).asIdeal) ∧
      Etale κ ∧
      κ ≫ X₀.X.hom = V.ι ≫ Y.hom ∧
      a ≫ X₁.X.hom = (g.left ⁻¹ᵁ V).ι ≫ W.hom ∧
      X₁.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ X₀.embedding ∧
      IsPullback a (g.left ∣_ V) t.left κ ∧
      (∀ v : V.toScheme, v.1 ∈ UY ↔ κ v ∈ Set.range X₀.embedding.left) ∧
      (∀ w : (g.left ⁻¹ᵁ V).toScheme, w.1 ∈ U ↔ g.left w.1 ∈ UY) ∧
      (∀ x : S, AddMonoidAlgebra.single x (1 : ℂ) ∈ (φ.hom (κ ⟨q, hqV⟩)).asIdeal ↔
        -x.1 ∉ S) := by
  classical
  have hmor := h
  obtain ⟨-, -, -, ib, hib_over, hib_rat, hchart⟩ := hmor
  obtain ⟨p, hp, hpq⟩ := ChartLocalSubdivision.exists_closedPoint_fiber g h q hq
  obtain ⟨cq, cp, τ, fr, hV, hres, htor, hcomm, hpb⟩ := hchart q hq p hp hpq
  obtain ⟨S, V, hqV, hVle, Y2, j, hj, yq, hyq, φ2, incl, hincl, lift, hlift, e, he, he_def,
    hfg, hsat, hgen, hcentre, -, hφ2, htorus2, actionY, hmod⟩ :=
    exists_centred_toroidal_chart_action UY cq
  let Xo := cq.chart.X
  let Po := cp.chart.X
  let Xq : ToricVariety := Xo.toComplex
  let Xp : ToricVariety := Po.toComplex
  have := Xq.integral
  have := Xq.separated
  have := Xq.locallyOfFiniteType
  have := Xq.quasiCompact
  have := Xq.embedding_isOpenImmersion
  have := Xp.integral
  have := Xp.separated
  have := Xp.locallyOfFiniteType
  have := Xp.quasiCompact
  have := Xp.embedding_isOpenImmersion
  have : IsOpenImmersion Xo.embedding.left := Xo.embedding_isOpenImmersion
  have hnoeth : ∀ (Z : ToricVariety), IsNoetherian Z.X.left := by
    intro Z
    have := Z.locallyOfFiniteType
    have := Z.quasiCompact
    have : IsLocallyNoetherian Z.X.left := LocallyOfFiniteType.isLocallyNoetherian Z.X.hom
    have : CompactSpace Z.X.left := QuasiCompact.compactSpace_of_compactSpace Z.X.hom
    exact ⟨⟩
  have := hnoeth Xq
  have := hnoeth Xp
  have : @IsOpenImmersion Y2 Xq.X.left j := hj
  have : IsOpenImmersion j := hj
  have : IsIntegral Xo.X.left := Xq.integral
  have : IsOpenImmersion Xq.embedding.left := Xq.embedding_isOpenImmersion
  have : IsIntegral Y2 := by
    have : Nonempty Y2 := ⟨yq⟩
    exact isIntegral_of_isOpenImmersion j
  -- The torus lies in the invariant open, on both sides.
  have hrangeq : Set.range Xq.embedding.left = Set.range Xo.embedding.left :=
    Xo.range_toComplex_embedding
  have hrangep : Set.range Xp.embedding.left = Set.range Po.embedding.left :=
    Po.range_toComplex_embedding
  have hTq : Set.range Xq.embedding.left ⊆ Set.range j := by
    rw [hrangeq]
    exact ChartLocalSubdivision.range_embedding_subset_of_modHom Xo Y2 j ⟨yq⟩ actionY hmod
  -- The action on the invariant open of the target.
  obtain ⟨e0, he0emb, he0act⟩ := Xo.exists_toComplex_torusIso
  let J : Over.mk (j ≫ Xq.X.hom) ⟶ Xq.X := Over.homMk j rfl
  have : Mono J.left := inferInstanceAs (Mono j)
  have : Mono J := Over.mono_of_mono_left J
  let a0 : (TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank)).X ⊗ Over.mk (j ≫ Xq.X.hom) ⟶
      Over.mk (j ≫ Xq.X.hom) :=
    ((Grp.forget (Over 𝐒)).map e0.hom ▷ Over.mk (j ≫ Xq.X.hom)) ≫ actionY.smul
  have ha0 : a0 ≫ J = ((TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank)).X ◁ J) ≫
      Xq.action.smul := by
    let := actionY
    let : ModObj (splitTorusOver 𝐒 (ULift (Fin Xo.rank))).X Xo.X := Xo.action
    have hm : actionY.smul ≫ J =
        ((splitTorusOver 𝐒 (ULift (Fin Xo.rank))).X ◁ J) ≫ Xo.action.smul := hmod.smul_hom
    rw [he0act]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Xo.action.smul)
        (whisker_exchange _ J).symm).trans (Category.assoc _ _ _))))
  -- The torus homomorphism of the chart morphism is an isomorphism.
  obtain ⟨gg, hsq, hact⟩ := htor
  have : Nonempty cp.chart.V.toScheme := ⟨⟨p, cp.chart.p_mem_V⟩⟩
  have : Nonempty cq.chart.V.toScheme := ⟨⟨q, cq.chart.p_mem_V⟩⟩
  have := cp.chart.eta_etale
  have := cq.chart.eta_etale
  obtain ⟨gX, hgX, -⟩ := exists_torusIso_of_birational_toric_chart g ib hib_over hib_rat cp.chart.V
    cq.chart.V fr hres Po Xo τ cp.chart.eta cq.chart.eta hpb gg hsq hact
  have : IsIso gg := by
    obtain ⟨e1, he1emb, -⟩ := Po.exists_toComplex_torusIso
    have : Mono Xo.embedding.left := inferInstance
    have : Mono Xo.embedding := Over.mono_of_mono_left _
    have h1 : (Grp.forget (Over 𝐒)).map gg ≫ (Grp.forget (Over 𝐒)).map e0.hom =
        (Grp.forget (Over 𝐒)).map e1.hom ≫ gX.hom := by
      refine (cancel_mono Xo.embedding).mp ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) he0emb.symm).trans (hsq.symm.trans
          ((congrArg (· ≫ τ) he1emb).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hgX).trans (Category.assoc _ _ _).symm)))))
    have h3 : (Grp.forget (Over 𝐒)).map gg =
        ((((Grp.forget (Over 𝐒)).mapIso e1) ≪≫ gX) ≪≫
          ((Grp.forget (Over 𝐒)).mapIso e0).symm).hom :=
      (Iso.eq_comp_inv ((Grp.forget (Over 𝐒)).mapIso e0)).mpr h1
    have h4 : IsIso ((Grp.forget (Over 𝐒)).map gg) := by
      rw [h3]
      exact Iso.isIso_hom _
    have : IsIso ((Mon.forget (Over 𝐒)).map ((Grp.forget₂Mon (Over 𝐒)).map gg)) := h4
    have : IsIso ((Grp.forget₂Mon (Over 𝐒)).map gg) :=
      isIso_of_reflects_iso _ (Mon.forget (Over 𝐒))
    exact isIso_of_reflects_iso gg (Grp.forget₂Mon (Over 𝐒))
  obtain ⟨Z0, Z1, i0, i1, t, b, hZ0hom, hZ1hom, htw, htsq, hZ0range, htor_iff⟩ :=
    exists_toric_morphism_over_invariant_open Xp Xq τ gg hsq hact j hTq a0 ha0
  let O : Xp.X.left.Opens := τ.left ⁻¹ᵁ j.opensRange
  have hi0 : i0.inv ≫ Z0.X.hom = j ≫ Xo.X.hom :=
    (congrArg (i0.inv ≫ ·) hZ0hom).trans (i0.inv_hom_id_assoc _)
  have hi1 : i1.inv ≫ Z1.X.hom = O.ι ≫ Po.X.hom :=
    (congrArg (i1.inv ≫ ·) hZ1hom).trans (i1.inv_hom_id_assoc _)
  let τ0 : O.toScheme ⟶ Y2 := i1.inv ≫ t.left ≫ i0.hom
  have hτ0 : τ0 ≫ j = O.ι ≫ τ.left :=
    (Category.assoc _ _ _).trans ((congrArg (i1.inv ≫ ·) ((Category.assoc _ _ _).trans htw)).trans
      (i1.inv_hom_id_assoc _))
  -- The étale chart of the target.
  have hliftet : Etale lift := by
    have : lift = e ≫ φ2.inv := by rw [he_def, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]
    infer_instance
  let κ : V.toScheme ⟶ Z0.X.left := lift ≫ i0.inv
  have hκ : Etale κ := inferInstanceAs (Etale (lift ≫ i0.inv))
  have hκj : κ ≫ i0.hom ≫ j = incl ≫ cq.chart.eta :=
    (Category.assoc _ _ _).trans ((congrArg (lift ≫ ·) (i0.inv_hom_id_assoc _)).trans hlift)
  have hκbase : κ ≫ Z0.X.hom = V.ι ≫ Y.hom :=
    (Category.assoc _ _ _).trans ((congrArg (lift ≫ ·) hi0).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Xo.X.hom) hlift).trans
        ((Category.assoc _ _ _).trans ((congrArg (incl ≫ ·) cq.chart.eta_over_base).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Y.hom) hincl)))))))
  -- The restriction of the chart square.
  have hle : g.left ⁻¹ᵁ V ≤ cp.chart.V := by
    intro w hw
    change w ∈ (cp.chart.V : Set W.left)
    rw [hV]
    exact hVle hw
  let k : (g.left ⁻¹ᵁ V).toScheme ⟶ cp.chart.V.toScheme := W.left.homOfLE hle
  have hk : k ≫ cp.chart.V.ι = (g.left ⁻¹ᵁ V).ι := Scheme.homOfLE_ι _ _
  have hkfr : k ≫ fr = (g.left ∣_ V) ≫ incl := by
    rw [← cancel_mono cq.chart.V.ι, Category.assoc, ← hres, ← Category.assoc, hk,
      Category.assoc, hincl, morphismRestrict_ι]
  have hcpsq : IsPullback cp.chart.V.ι fr g.left cq.chart.V.ι := by
    refine (IsOpenImmersion.isPullback fr cp.chart.V.ι cq.chart.V.ι g.left hres ?_).flip
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.ext hV.symm
  have hS1 : IsPullback k (g.left ∣_ V) fr incl := by
    refine IsPullback.of_right ?_ hkfr hcpsq
    rw [hk, hincl]
    exact (isPullback_morphismRestrict g.left V).flip
  have hS2 : IsPullback (k ≫ cp.chart.eta) (g.left ∣_ V) τ.left (incl ≫ cq.chart.eta) :=
    hS1.paste_horiz hpb
  have harange : Set.range (k ≫ cp.chart.eta) ⊆ Set.range O.ι := by
    rintro _ ⟨w, rfl⟩
    have h1 : τ.left ((k ≫ cp.chart.eta) w) = j (lift ((g.left ∣_ V) w)) := by
      have h2 := congrArg (fun m => m w) hS2.w
      have h3 := congrArg (fun m => m ((g.left ∣_ V) w)) hlift
      exact h2.trans h3.symm
    exact ⟨⟨(k ≫ cp.chart.eta) w, ⟨_, h1.symm⟩⟩, rfl⟩
  let a' : (g.left ⁻¹ᵁ V).toScheme ⟶ O.toScheme :=
    IsOpenImmersion.lift O.ι (k ≫ cp.chart.eta) harange
  have ha' : a' ≫ O.ι = k ≫ cp.chart.eta := IsOpenImmersion.lift_fac _ _ _
  have hS3 : IsPullback O.ι τ0 τ.left j := by
    refine (IsOpenImmersion.isPullback τ0 O.ι j τ.left hτ0.symm ?_).flip
    rw [Scheme.Opens.opensRange_ι]
  have hS4 : IsPullback a' (g.left ∣_ V) τ0 lift := by
    refine IsPullback.of_right ?_ ?_ hS3
    · rw [ha', hlift]
      exact hS2
    · exact (cancel_mono j).mp ((Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hτ0).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.left) ha').trans
          (hS2.w.trans ((congrArg ((g.left ∣_ V) ≫ ·) hlift.symm).trans
            (Category.assoc _ _ _).symm))))))
  let a : (g.left ⁻¹ᵁ V).toScheme ⟶ Z1.X.left := a' ≫ i1.inv
  have hsquare : IsPullback a (g.left ∣_ V) t.left κ := by
    refine hS4.of_iso (Iso.refl _) i1.symm (Iso.refl _) i0.symm ?_ ?_ ?_ ?_
    · simp [a]
    · simp
    · exact (Category.assoc _ _ _).trans (congrArg (i1.inv ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (t.left ≫ ·) i0.hom_inv_id).trans (Category.comp_id _))))
    · simp [κ]
  have habase : a ≫ Z1.X.hom = (g.left ⁻¹ᵁ V).ι ≫ W.hom :=
    (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hi1).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Po.X.hom) ha').trans
        ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) cp.chart.eta_over_base).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) hk)))))))
  -- The torus.
  have htorus : ∀ z : Z0.X.left, z ∈ Set.range Z0.embedding.left ↔
      ∀ x : S, AddMonoidAlgebra.single x (1 : ℂ) ∉ ((i0 ≪≫ φ2).hom z).asIdeal := by
    intro z
    rw [hZ0range, hrangeq]
    exact (htorus2 (i0.hom z)).trans ⟨fun hh x => hh x.1 x.2, fun hh x hx => hh ⟨x, hx⟩⟩
  have hUY : ∀ v : V.toScheme, v.1 ∈ UY ↔ κ v ∈ Set.range Z0.embedding.left := by
    intro v
    rw [hZ0range, hrangeq]
    have h1 : j (i0.hom (κ v)) = cq.chart.eta (incl v) := congrArg (fun m => m v) hκj
    have h2 : cq.chart.V.ι (incl v) = v.1 := congrArg (fun m => m v) hincl
    exact ((iff_of_eq (congrArg (· ∈ UY) h2.symm)).trans (cq.torus_preimage (incl v))).trans
      (iff_of_eq (congrArg (· ∈ Set.range Xo.embedding.left) h1.symm))
  have hU : ∀ w : (g.left ⁻¹ᵁ V).toScheme, w.1 ∈ U ↔ g.left w.1 ∈ UY := by
    intro w
    have h1 : cp.chart.V.ι (k w) = w.1 := congrArg (fun m => m w) hk
    have h2 : cq.chart.V.ι (fr (k w)) = g.left w.1 := by
      have h3 := congrArg (fun m => m (k w)) hres
      exact h3.symm.trans (congrArg g.left h1)
    have h4 : τ.left (cp.chart.eta (k w)) = cq.chart.eta (fr (k w)) :=
      congrArg (fun m => m (k w)) hcomm
    have h5 : cp.chart.eta (k w) ∈ Set.range Po.embedding.left ↔
        τ.left (cp.chart.eta (k w)) ∈ Set.range Xo.embedding.left := by
      rw [← hrangep, ← hrangeq]
      exact htor_iff _
    exact (iff_of_eq (congrArg (· ∈ U) h1.symm)).trans ((cp.torus_preimage (k w)).trans
      (h5.trans ((iff_of_eq (congrArg (· ∈ Set.range Xo.embedding.left) h4)).trans
        ((cq.torus_preimage (fr (k w))).symm.trans (iff_of_eq (congrArg (· ∈ UY) h2))))))
  have hgerm : ∀ (z : V.toScheme) (r : AddMonoidAlgebra ℂ S),
      IsUnit ((V.toScheme.presheaf.germ ⊤ z trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫ e.appTop).hom r)) ↔
      r ∉ (e z).asIdeal := by
    intro z r
    rw [← Scheme.mem_basicOpen V.toScheme _ z trivial]
    have h1 : V.toScheme.basicOpen
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S))).inv ≫ e.appTop).hom r) =
        e ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
      exact (Scheme.preimage_basicOpen_top e _).symm.trans
        (congrArg (e ⁻¹ᵁ ·)
          (basicOpen_eq_of_affine (R := CommRingCat.of (AddMonoidAlgebra ℂ S)) r))
    rw [h1]
    rfl
  have hcentre' : ∀ x : S, AddMonoidAlgebra.single x (1 : ℂ) ∈
      ((i0 ≪≫ φ2).hom (κ ⟨q, hqV⟩)).asIdeal ↔ -x.1 ∉ S := by
    intro x
    have h1 : (i0 ≪≫ φ2).hom (κ ⟨q, hqV⟩) = e ⟨q, hqV⟩ := by
      have h2 : κ ≫ (i0 ≪≫ φ2).hom = e := by
        rw [he_def, show κ = lift ≫ i0.inv from rfl, Iso.trans_hom, Category.assoc,
          Iso.inv_hom_id_assoc]
      exact congrArg (fun m => m ⟨q, hqV⟩) h2
    rw [h1]
    exact (not_not.symm.trans (not_congr (hgerm ⟨q, hqV⟩ _)).symm).trans (hcentre x.1 x.2)
  have hφbase : (i0 ≪≫ φ2).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Z0.X.hom := by
    rw [Iso.trans_hom, Category.assoc, hφ2, hZ0hom]
    rfl
  exact ⟨_, S, V, hqV, Z0, Z1, i0 ≪≫ φ2, t, b, κ, a, hfg, hsat, hgen, hφbase, htorus, hκ,
    hκbase, habase, htsq, hsquare, hUY, hU, hcentre'⟩

end HodgeAtoms
