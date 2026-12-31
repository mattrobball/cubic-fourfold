module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.proj_closed_sections_surjective

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- A closed immersion `i : X ⟶ P` restricted over an open chart `c : Q ⟶ P` is a closed
immersion `ι : Z ⟶ Q`, and surjectivity of sections on the chart gives surjectivity of the
sections of `i^* M` over the preimage of the chart. -/
theorem exists_closedImmersion_surjective_pullbackSectionsLE {X P Q : Scheme.{u}}
    (i : X ⟶ P) [IsClosedImmersion i] (c : Q ⟶ P) [IsOpenImmersion c] :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ Q) (_ : IsClosedImmersion ι),
      ∀ (M : P.Modules) (N : Q.Modules) (α : (Scheme.Modules.pullback c).obj M ≅ N)
        (V : P.Opens) (_ : c.opensRange = V) (hV : (⊤ : Q.Opens) ≤ c ⁻¹ᵁ V)
        (W : X.Opens) (_ : i ⁻¹ᵁ V = W) (hW : W ≤ i ⁻¹ᵁ V) (β : Type u) (m : β → Γ(M, V)),
        (∀ t : Γ((Scheme.Modules.pullback ι).obj N, ⊤), ∃ a, ι.pullbackSections N ⊤
          (α.hom.app ⊤ (c.pullbackSectionsLE M V ⊤ hV (m a))) = t) →
        Function.Surjective (fun a => i.pullbackSectionsLE M V W hW (m a)) := by
  let Z : Scheme.{u} := (i ⁻¹ᵁ c.opensRange).toScheme
  let j : Z ⟶ X := (i ⁻¹ᵁ c.opensRange).ι
  let ι : Z ⟶ Q := (i ∣_ c.opensRange) ≫ c.isoOpensRange.inv
  have hι : IsClosedImmersion ι := by
    have : IsClosedImmersion (i ∣_ c.opensRange) :=
      IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance _
    exact inferInstance
  have h : ι ≫ c = j ≫ i := by
    simp only [ι, j, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    exact morphismRestrict_ι i c.opensRange
  refine ⟨Z, ι, hι, fun M N α V hVr hV W hWr hW β m hsurj s => ?_⟩
  subst hVr hWr
  have htop : (⊤ : Z.Opens) ≤ j ⁻¹ᵁ (i ⁻¹ᵁ c.opensRange) :=
    ((i ⁻¹ᵁ c.opensRange).ι_preimage_self).ge
  have htopι : (⊤ : Z.Opens) ≤ ι ⁻¹ᵁ (⊤ : Q.Opens) := le_rfl
  let Φ : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback i).obj M) ⟶
      (Scheme.Modules.pullback ι).obj N :=
    (Scheme.Modules.pullbackComp j i).hom.app M ≫
      (Scheme.Modules.pullbackCongr h.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp ι c).inv.app M ≫ (Scheme.Modules.pullback ι).map α.hom
  have hΦiso : IsIso Φ := by
    dsimp only [Φ]
    infer_instance
  have hΦ (b : β) : Φ.app ⊤ (j.pullbackSectionsLE _ (i ⁻¹ᵁ c.opensRange) ⊤ htop
        (i.pullbackSectionsLE M c.opensRange (i ⁻¹ᵁ c.opensRange) le_rfl (m b))) =
      ι.pullbackSections N ⊤ (α.hom.app ⊤ (c.pullbackSectionsLE M c.opensRange ⊤ hV (m b))) := by
    have h1 : ((Scheme.Modules.pullbackComp j i).hom.app M).app ⊤
        (j.pullbackSectionsLE _ (i ⁻¹ᵁ c.opensRange) ⊤ htop
          (i.pullbackSectionsLE M c.opensRange (i ⁻¹ᵁ c.opensRange) le_rfl (m b))) =
        (j ≫ i).pullbackSectionsLE M c.opensRange ⊤ htop (m b) := by
      rw [← Scheme.Hom.pullbackSectionsLE_comp i M c.opensRange j (i ⁻¹ᵁ c.opensRange)
        le_rfl htop (m b)]
      exact congrArg (fun f => f.app ⊤ ((j ≫ i).pullbackSectionsLE M c.opensRange ⊤ htop (m b)))
        ((Scheme.Modules.pullbackComp j i).inv_hom_id_app M)
    have h2 : ((Scheme.Modules.pullbackCongr h.symm).hom.app M).app ⊤
        ((j ≫ i).pullbackSectionsLE M c.opensRange ⊤ htop (m b)) =
        (ι ≫ c).pullbackSectionsLE M c.opensRange ⊤ (htopι.trans (ι.preimage_mono hV)) (m b) :=
      Scheme.Hom.pullbackSectionsLE_congr (j ≫ i) M c.opensRange ⊤ htop h.symm (m b)
    have h3 : ((Scheme.Modules.pullbackComp ι c).inv.app M).app ⊤
        ((ι ≫ c).pullbackSectionsLE M c.opensRange ⊤ (htopι.trans (ι.preimage_mono hV)) (m b)) =
        ι.pullbackSectionsLE _ ⊤ ⊤ htopι (c.pullbackSectionsLE M c.opensRange ⊤ hV (m b)) :=
      Scheme.Hom.pullbackSectionsLE_comp c M c.opensRange ι ⊤ hV htopι (m b)
    have h4 : ((Scheme.Modules.pullback ι).map α.hom).app ⊤
        (ι.pullbackSectionsLE _ ⊤ ⊤ htopι (c.pullbackSectionsLE M c.opensRange ⊤ hV (m b))) =
        ι.pullbackSections N ⊤
          (α.hom.app ⊤ (c.pullbackSectionsLE M c.opensRange ⊤ hV (m b))) := by
      refine (Scheme.Hom.pullbackSectionsLE_naturality ι _ ⊤ ⊤ htopι α.hom _).trans ?_
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      exact congrArg (fun f => f (ι.pullbackSections N ⊤
        (α.hom.app ⊤ (c.pullbackSectionsLE M c.opensRange ⊤ hV (m b)))))
        (((Scheme.Modules.pullback ι).obj N).presheaf.map_id (op ⊤))
    exact (congrArg (fun y => ((Scheme.Modules.pullback ι).map α.hom).app ⊤
      (((Scheme.Modules.pullbackComp ι c).inv.app M).app ⊤ y))
      ((congrArg (((Scheme.Modules.pullbackCongr h.symm).hom.app M).app ⊤) h1).trans h2)).trans
      ((congrArg (((Scheme.Modules.pullback ι).map α.hom).app ⊤) h3).trans h4)
  obtain ⟨a, ha⟩ := hsurj (Φ.app ⊤ (j.pullbackSectionsLE _ (i ⁻¹ᵁ c.opensRange) ⊤ htop s))
  refine ⟨a, ?_⟩
  have hinj : Function.Injective (Φ.app (⊤ : Z.Opens)) :=
    (ConcreteCategory.bijective_of_isIso (Φ.app (⊤ : Z.Opens))).1
  have hj : Function.Injective (fun y => j.pullbackSectionsLE
      ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ c.opensRange) ⊤ htop y) := by
    have hb : Function.Bijective (j.pullbackSections ((Scheme.Modules.pullback i).obj M)
        (i ⁻¹ᵁ c.opensRange)) :=
      Scheme.Hom.bijective_pullbackSections_of_le_opensRange j _ _
        (by rw [Scheme.Opens.opensRange_ι])
    have : IsIso (homOfLE htop) := ⟨homOfLE le_top, rfl, rfl⟩
    intro y z hyz
    simp only [Scheme.Hom.pullbackSectionsLE_apply] at hyz
    exact hb.1 ((ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback i).obj M)).presheaf.map
        (homOfLE htop).op)).1 hyz)
  exact hj (hinj ((hΦ a).trans ha))

/-- On a chart of relative `Proj` over an affine open of the base, the pullback of `𝒪(n)` is
`𝒪(n)` of the chart, and the section given by a degree-`n` element of the graded algebra pulls
back to the section given by the same element. -/
theorem exists_relativeProjChartIso_toTwistingSheaf {Y : Scheme.{u}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (U : Y.AffineZariskiSite) (n : ℕ)
    (hV : (⊤ : (Proj (A.gradedSectionsGrading U.toOpens)).Opens) ≤
      A.relativeProjCover.f U ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens)) :
    ∃ α : (Scheme.Modules.pullback (A.relativeProjCover.f U)).obj
        (A.relativeProjTwistingSheaf (n : ℤ)) ≅
        Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) (n : ℤ),
      ∀ a : Γ(A.X n, U.toOpens),
        α.hom.app ⊤ ((A.relativeProjCover.f U).pullbackSectionsLE
          (A.relativeProjTwistingSheaf (n : ℤ)) (A.relativeProjToBase ⁻¹ᵁ U.toOpens) ⊤ hV
          ((A.relativeProjToTwistingSheaf (j := n) (n := (n : ℤ)) rfl).app U.toOpens a)) =
        Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) rfl ⊤
          ⟨DirectSum.of _ n a, A.of_mem_gradedSectionsGrading n a⟩ := by
  let c := A.relativeProjCover.f U
  let M := A.relativeProjTwistingSheaf (n : ℤ)
  let V := A.relativeProjToBase ⁻¹ᵁ U.toOpens
  let e := Scheme.Modules.restrictFunctorIsoPullback c
  refine ⟨(e.app M).symm ≪≫ A.restrictRelativeProjTwistingSheafIso (n : ℤ) U, fun a => ?_⟩
  let m := (A.relativeProjToTwistingSheaf (j := n) (n := (n : ℤ)) rfl).app U.toOpens a
  -- pulling back a section is restricting it, then comparing restriction with pullback
  have hunit : c.pullbackSections M V m =
      (e.hom.app M).app (c ⁻¹ᵁ V)
        (M.presheaf.map (homOfLE (c.image_preimage_le V)).op m) := by
    refine (Scheme.Hom.pullbackSections_apply c M V m).trans ?_
    exact (congrArg (fun f => f.app V m) (Adjunction.unit_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction c)
      (Scheme.Modules.pullbackPushforwardAdjunction c) M)).symm
  have hinv : (e.inv.app M).app (c ⁻¹ᵁ V) (c.pullbackSections M V m) =
      M.presheaf.map (homOfLE (c.image_preimage_le V)).op m := by
    rw [hunit]
    exact congrArg (fun f => f.app (c ⁻¹ᵁ V)
      (M.presheaf.map (homOfLE (c.image_preimage_le V)).op m)) (e.hom_inv_id_app M)
  have hchart : (A.restrictRelativeProjTwistingSheafIso (n : ℤ) U).hom.app (c ⁻¹ᵁ V)
      (M.presheaf.map (homOfLE (c.image_preimage_le V)).op m) =
      Proj.toTwistingSheaf (A.gradedSectionsGrading U.toOpens) rfl (c ⁻¹ᵁ V)
        ⟨DirectSum.of _ n a, A.of_mem_gradedSectionsGrading n a⟩ := by
    rw [A.restrictRelativeProjTwistingSheafIso_hom]
    refine (TauCeti.ModulesGlueData.restrictGluedHom_app_apply _ U _ _).trans ?_
    have hnat := PresheafOfModules.naturality_apply
      ((A.relativeProjTwistingSheafGlueData (n : ℤ)).π U).val
      (homOfLE (c.image_preimage_le V)).op m
    exact (congrArg _ (hnat.trans (congrArg _
      (A.π_app_relativeProjToTwistingSheaf_app (j := n) (n := (n : ℤ)) rfl U a)))).trans rfl
  change (A.restrictRelativeProjTwistingSheafIso (n : ℤ) U).hom.app ⊤
    ((e.inv.app M).app ⊤ (c.pullbackSectionsLE M V ⊤ hV m)) = _
  have hnat1 := PresheafOfModules.naturality_apply (e.inv.app M).val (homOfLE hV).op
    (c.pullbackSections M V m)
  have hnat2 := PresheafOfModules.naturality_apply
    (A.restrictRelativeProjTwistingSheafIso (n : ℤ) U).hom.val (homOfLE hV).op
    (M.presheaf.map (homOfLE (c.image_preimage_le V)).op m)
  refine (congrArg _ (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply c M V ⊤ hV m))).trans ?_
  refine (congrArg _ (hnat1.trans (congrArg _ hinv))).trans ?_
  refine hnat2.trans ?_
  exact (congrArg _ hchart).trans rfl

/-- For a closed immersion into relative `Proj`, restriction of degree-`n` sections is
surjective over an affine open of the base for all large `n`, when the graded algebra of
sections over that open is finitely generated in degree one over a noetherian ring. -/
theorem exists_forall_surjective_restrictedProjCoordinateSection {X Y : Scheme.{0}}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) [IsClosedImmersion i] (p : X ⟶ Y)
    (hi : i ≫ A.relativeProjToBase = p) (U : Y.AffineZariskiSite)
    [IsNoetherianRing (A.gradedSectionsGrading U.toOpens 0)] {k : ℕ}
    (x : Fin k → DirectSum ℕ fun d => Γ(A.X d, U.toOpens))
    (hx : ∀ j, x j ∈ A.gradedSectionsGrading U.toOpens 1)
    (hgen : Algebra.adjoin (A.gradedSectionsGrading U.toOpens 0) (Set.range x) = ⊤) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Function.Surjective (restrictedProjCoordinateSection A i p hi U.toOpens n) := by
  let c : Proj (A.gradedSectionsGrading U.toOpens) ⟶ A.relativeProj := A.relativeProjCover.f U
  have hc : IsOpenImmersion c :=
    inferInstanceAs (IsOpenImmersion (A.relativeProjCover.f U))
  obtain ⟨Z, ι, hι, hsurj⟩ := exists_closedImmersion_surjective_pullbackSectionsLE i c
  obtain ⟨n₀, hn₀⟩ := exists_forall_surjective_closedImmersion_toTwistingSheaf
    (A.gradedSectionsGrading U.toOpens) x hx hgen ι
  refine ⟨n₀, fun n hn => ?_⟩
  have hrange := (A.relativeProjToBase_preimage U).symm
  have hV : (⊤ : (Proj (A.gradedSectionsGrading U.toOpens)).Opens) ≤
      A.relativeProjCover.f U ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) := by
    intro z _
    exact hrange.le ⟨z, rfl⟩
  obtain ⟨α, hα⟩ := exists_relativeProjChartIso_toTwistingSheaf A U n hV
  have hpre : i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ U.toOpens) = p ⁻¹ᵁ U.toOpens := by
    rw [← Scheme.Hom.comp_preimage, hi]
  have key := hsurj (A.relativeProjTwistingSheaf (n : ℤ)) _ α
    (A.relativeProjToBase ⁻¹ᵁ U.toOpens) hrange hV (p ⁻¹ᵁ U.toOpens) hpre hpre.ge
    (ULift.{0} Γ(A.X n, U.toOpens))
    (fun a => (A.relativeProjToTwistingSheaf (j := n) (n := (n : ℤ)) rfl).app U.toOpens a.down)
    (fun t => by
      obtain ⟨b, hb⟩ := hn₀ n hn t
      obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp b.2
      refine ⟨⟨a⟩, ?_⟩
      have hab : (⟨DirectSum.of _ n a, A.of_mem_gradedSectionsGrading n a⟩ :
          A.gradedSectionsGrading U.toOpens n) = b := Subtype.ext ha
      exact (congrArg (ι.pullbackSections _ ⊤)
        ((hα a).trans (congrArg (Proj.toTwistingSheaf _ rfl ⊤) hab))).trans hb)
  intro s
  obtain ⟨a, ha⟩ := key s
  exact ⟨a.down, by rw [restrictedProjCoordinateSection_def]; exact ha⟩

end HodgeAtoms
