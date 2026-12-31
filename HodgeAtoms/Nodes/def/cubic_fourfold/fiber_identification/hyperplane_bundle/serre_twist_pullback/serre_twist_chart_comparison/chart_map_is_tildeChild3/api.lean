module

public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild3
import all HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild3
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The chart map is an isomorphism and, on the global section attached to `c`, it is the
transported section of `O(n)` over `D₊(f)` whose value at each point `x` is `c`
localized at `x`. -/
theorem projTwistChartMap_spec {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) :
    IsIso (projTwistChartMap 𝒜 hf hm n) ∧
    ∀ (c : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
      ∃ s : Γ(Proj.twistingSheaf 𝒜 n, Proj.basicOpen 𝒜 f),
        (∀ (x : Proj.basicOpen 𝒜 f), s.1 x = Localization.awayLift
            (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
            (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
              (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1) ∧
        (projTwistChartMap 𝒜 hf hm n).app ⊤
          (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))
            (ModuleCat.of (HomogeneousLocalization.Away 𝒜 f)
            (HodgeAtoms.degreeNLocalization 𝒜 hf hm n)) ⊤ c) =
        (Proj.awayι 𝒜 f hf hm).pullbackSectionsLE (Proj.twistingSheaf 𝒜 n)
          (Proj.basicOpen 𝒜 f) ⊤
          (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hf hm) s := by
  classical
  let i := AlgebraicGeometry.Proj.awayι 𝒜 f hf hm
  let h : i ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
    i.image_top_eq_opensRange.trans (Proj.opensRange_awayι 𝒜 f hf hm)
  let M := ModuleCat.of (HomogeneousLocalization.Away 𝒜 f)
    (HodgeAtoms.degreeNLocalization 𝒜 hf hm n)
  let O := Proj.twistingSheaf 𝒜 n
  let N := (Scheme.Modules.restrictFunctor i).obj O
  let u := (Scheme.Modules.restrictFunctorIsoPullback i).hom.app O
  have key : ∀ (Φ : ∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m),
        HodgeAtoms.degreeNLocalization 𝒜 hf hm n →
          Γ(Proj.twistingSheaf 𝒜 n, Proj.basicOpen 𝒜 f)),
      (∀ (c : HodgeAtoms.degreeNLocalization 𝒜 hf hm n) (x : Proj.basicOpen 𝒜 f),
        (Φ f m hf hm c).1 x = Localization.awayLift
          (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
          (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1) →
      Function.Bijective (Φ f m hf hm) →
      (∀ (a b : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
        Φ f m hf hm (a + b) = Φ f m hf hm a + Φ f m hf hm b) →
      (∀ (r : HomogeneousLocalization.Away 𝒜 f)
        (c : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
        (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h).op (Φ f m hf hm (r • c)) =
          r • (show moduleSpecΓFunctor.obj N from
            (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h).op (Φ f m hf hm c))) →
      (∀ (mN : M ⟶ moduleSpecΓFunctor.obj N),
        (∀ c, mN c = (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h).op
          (Φ f m hf hm c)) →
        projTwistChartMap 𝒜 hf hm n =
          ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN ≫ u) →
      IsIso (projTwistChartMap 𝒜 hf hm n) ∧
      ∀ (c : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
        ∃ s : Γ(Proj.twistingSheaf 𝒜 n, Proj.basicOpen 𝒜 f),
          (∀ (x : Proj.basicOpen 𝒜 f), s.1 x = Localization.awayLift
              (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
              (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
                (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1) ∧
          (projTwistChartMap 𝒜 hf hm n).app ⊤
            (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))
              (ModuleCat.of (HomogeneousLocalization.Away 𝒜 f)
              (HodgeAtoms.degreeNLocalization 𝒜 hf hm n)) ⊤ c) =
          (Proj.awayι 𝒜 f hf hm).pullbackSectionsLE (Proj.twistingSheaf 𝒜 n)
            (Proj.basicOpen 𝒜 f) ⊤
            (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hf hm) s := by
    intro Φ heval hbij hadd hsmul hdefhyp
    let mN : M ⟶ moduleSpecΓFunctor.obj N :=
      ModuleCat.ofHom (X := HodgeAtoms.degreeNLocalization 𝒜 hf hm n)
        (Y := moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor i).obj O))
        { toFun := fun c => O.presheaf.map (eqToHom h).op (Φ f m hf hm c)
          map_add' := fun a b =>
            (congrArg _ (hadd a b)).trans (map_add _ _ _)
          map_smul' := fun r c => hsmul r c }
    have hmNΦ : ∀ c, mN c = O.presheaf.map (eqToHom h).op (Φ f m hf hm c) :=
      fun c => rfl
    have hdef : projTwistChartMap 𝒜 hf hm n =
        ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN ≫ u :=
      hdefhyp mN hmNΦ
    have hmN_bij : Function.Bijective mN.hom := by
      have hmap_bij : Function.Bijective (fun s : Γ(O, Proj.basicOpen 𝒜 f) =>
          O.presheaf.map (eqToHom h).op s) := by
        have hiso : IsIso (O.presheaf.map (eqToHom h).op) := by
          change IsIso (O.presheaf.mapIso (eqToIso h).op).hom
          infer_instance
        exact ConcreteCategory.bijective_of_isIso (O.presheaf.map (eqToHom h).op)
      change Function.Bijective (fun c => O.presheaf.map (eqToHom h).op (Φ f m hf hm c))
      exact hmap_bij.comp hbij
    have hfst : IsIso (projTwistChartMap 𝒜 hf hm n) := by
      haveI : IsIso mN := by
        rw [ConcreteCategory.isIso_iff_bijective]
        exact hmN_bij
      have hψ : ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN =
          (tilde.functor (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).map mN ≫
            (tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).counit.app N := by
        rw [Adjunction.homEquiv_counit]
      haveI : N.IsQuasicoherent :=
        (SheafOfModules.isQuasicoherent
          (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).ringCatSheaf).prop_of_iso
          (⟨(Scheme.Modules.restrictFunctorIsoPullback i).inv.app O,
            (Scheme.Modules.restrictFunctorIsoPullback i).hom.app O,
            CategoryTheory.Iso.inv_hom_id_app _ O, CategoryTheory.Iso.hom_inv_id_app _ O⟩ :
              (Scheme.Modules.pullback i).obj O ≅ N) inferInstance
      haveI : IsIso ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).counit.app N) :=
        Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent
          (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) N
      haveI : IsIso (((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN) := by
        rw [hψ]
        infer_instance
      haveI : IsIso u :=
        inferInstanceAs (IsIso ((Scheme.Modules.restrictFunctorIsoPullback i).hom.app O))
      rw [hdef, hψ]
      exact CategoryTheory.IsIso.comp_isIso
        (f := (tilde.functor (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).map mN ≫
          (tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).counit.app N)
        (h := u)
    refine ⟨hfst, fun c => ⟨Φ f m hf hm c, heval c, ?_⟩⟩
    rw [hdef]
    change u.app ⊤ ((((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN).app ⊤
      (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) M ⊤ c)) =
      i.pullbackSectionsLE O (Proj.basicOpen 𝒜 f) ⊤
        (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hf hm)
        (Φ f m hf hm c)
    have hg : (((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN).app ⊤
        (tilde.toOpen (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) M ⊤ c) = mN c := by
      have h := congrArg (fun φ : M ⟶ moduleSpecΓFunctor.obj N => φ c)
        (Equiv.apply_symm_apply ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N) mN)
      rw [Adjunction.homEquiv_unit, ModuleCat.comp_apply] at h
      exact h
    have hstep1 : u.app ⊤ (mN c) =
        i.pullbackSectionsLE O (i ''ᵁ ⊤) ⊤ (i.preimage_image_eq ⊤).ge (mN c) := by
      have hspec := Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
        O i ⊤ (mN c)
      exact hspec
    have hstep2 : i.pullbackSectionsLE O (i ''ᵁ ⊤) ⊤ (i.preimage_image_eq ⊤).ge (mN c) =
        i.pullbackSectionsLE O (Proj.basicOpen 𝒜 f) ⊤
          (AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hf hm) (Φ f m hf hm c) := by
      have hmap := Scheme.Hom.pullbackSectionsLE_map (g := i) (M := O)
        (U := Proj.basicOpen 𝒜 f) (U' := i ''ᵁ ⊤) (V := ⊤)
        (i := eqToHom h) (hV' := (i.preimage_image_eq ⊤).ge)
        (hV := AlgebraicGeometry.Proj.top_le_awayι_preimage_basicOpen hf hm)
        (Φ f m hf hm c)
      exact hmap
    rw [hg, hstep1, hstep2]
  exact key _
    (fun c x => (Classical.choose_spec (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n)).1
      f m hf hm c x)
    ((Classical.choose_spec (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n)).2.1 f m hf hm)
    (projTwistChartSection_add 𝒜 hf hm n)
    (projTwistChartSection_smul 𝒜 hf hm n)
    (by
      intro mN hmN
      show ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm _ ≫ u =
        ((tilde.adjunction (R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).homEquiv M N).symm mN ≫ u
      congr 2
      ext c
      exact (hmN c).symm)

end HodgeAtoms
