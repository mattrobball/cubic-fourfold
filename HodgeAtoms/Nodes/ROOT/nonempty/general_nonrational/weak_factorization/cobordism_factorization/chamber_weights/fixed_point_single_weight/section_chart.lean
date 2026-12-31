module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms

/-- A chart of the projective bundle composed with its projection is the affine projection followed
by the inclusion of the affine open. -/
private theorem sectionChart_cover_comp_π {Z : Scheme} (F : Z.Modules) [F.IsQuasicoherent]
    (V : Z.affineOpens) :
    (projectiveBundleGluingData F).cover.f V ≫ F.projectiveBundleπ =
      affineProjectiveBundle.π Γ(Z, V) Γ(F, V) ≫ V.2.fromSpec := by
  refine ((projectiveBundleGluingData F).ι_toBase V).trans ?_
  change (affineProjectiveBundle.π Γ(Z, V) Γ(F, V) ≫ V.2.isoSpec.inv) ≫ (V : Z.Opens).ι = _
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsAffineOpen.isoSpec_inv_ι V.2))

/-- Chart identity for a section followed by an action map, from the chart formulas of the base
change comparison and of the second factor. -/
private theorem sectionChart_assemble {C : Type*} [Category* C] {AU AW PB PE X Y : C}
    {π : PE ⟶ X} {q : Y ⟶ X} [HasPullback π q] (s : X ⟶ Y)
    (j : AU ⟶ PE) (mν : AU ⟶ AW) (mq ma : AW ⟶ AU) (mT : AU ⟶ AU)
    (c : AW ⟶ PB) (e : PB ≅ pullback π q) (A : pullback π q ⟶ PE) (B : PB ⟶ PE)
    (πB : PB ⟶ Y)
    (hq : c ≫ e.hom ≫ pullback.fst π q = mq ≫ j)
    (hπ : c ≫ e.hom ≫ pullback.snd π q = c ≫ πB)
    (hbase : mν ≫ c ≫ πB = j ≫ π ≫ s)
    (hmq : mν ≫ mq = 𝟙 AU)
    (heq : A = e.inv ≫ B)
    (ha : c ≫ B = ma ≫ j)
    (hT : mT = mν ≫ ma)
    (h : 𝟙 PE ≫ π = (π ≫ s) ≫ q) :
    j ≫ pullback.lift (𝟙 PE) (π ≫ s) h ≫ A = mT ≫ j := by
  have hsec : mν ≫ c ≫ e.hom = j ≫ pullback.lift (𝟙 PE) (π ≫ s) h := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id, hq,
        ← Category.assoc, hmq, Category.id_comp]
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd, hπ, hbase]
  rw [← Category.assoc, ← hsec, heq, hT]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ha]

/-- On the chart over an affine open `U`, the section `s` of the projection followed by the induced
projective-bundle action is the affine projective-bundle map of the linear map `T`, where `T` is
computed by the linearization and any retraction `ν` of pulled-back sections along `s`. -/
@[blueprint "fixed_point_section_chart"]
theorem projectiveBundle_cover_comp_sectionLift_inducedAction
    {S : Scheme} {G : Over S} [GrpObj G] [IsAffineHom G.hom]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G) p E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p)))
    (s : X ⟶ (Over.forget S).obj (G ⊗ Over.mk p))
    (hs : s ≫ (Over.forget S).map (snd G (Over.mk p)) = 𝟙 X)
    (U : X.affineOpens)
    (T : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U))
    (hT : Submodule.span Γ(X, U) (Set.range ⇑T) = ⊤)
    (hchart : ∀ (hU : (U : X.Opens) ≤
          s ⁻¹ᵁ ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)))
        (ν : Γ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E,
            (Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) →ₛₗ[
          (s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) U hU).hom]
            Γ(E, U)),
        (∀ y : Γ(E, U), ν (Scheme.Hom.pullbackSections
          ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y) = y) →
        ∀ y : Γ(E, U), ν (L.pullbackIso.hom.app
          ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens))
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app
            ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens))
            (Scheme.Hom.pullbackSections
              ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y))) = T y)
    (h : 𝟙 E.projectiveBundle ≫ E.projectiveBundleπ =
      (E.projectiveBundleπ ≫ s) ≫ (Over.forget S).map (snd G (Over.mk p))) :
    (projectiveBundleGluingData E).cover.f U ≫
        pullback.lift (𝟙 E.projectiveBundle) (E.projectiveBundleπ ≫ s) h ≫
          inducedProjectiveBundleActionGeneral p E L =
      affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, U))) T hT ≫
        (projectiveBundleGluingData E).cover.f U := by
  have : IsAffineHom ((Over.forget S).map (snd G (Over.mk p))) := by
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback G.hom p) inferInstance
  have hW : IsAffineOpen ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) :=
    U.2.preimage _
  have hVa : (Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens) ≤
      (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) ⁻¹ᵁ (U : X.Opens) := by
    rw [haq]
  have hUs : (U : X.Opens) ≤
      s ⁻¹ᵁ ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) := by
    rw [← Scheme.Hom.comp_preimage, hs]
    exact le_rfl
  obtain ⟨hqE, e, heπ, hchartq, heq, -, hcharta⟩ :=
    inducedProjectiveBundleActionSpec p E L.isCoherent L
  have := hqE
  obtain ⟨mq, hmq, hsq, hcq⟩ := hchartq U ⟨_, hW⟩ le_rfl
  obtain ⟨ma, hma, hsa, hca⟩ := hcharta U ⟨_, hW⟩ hVa
  -- pulled-back sections for the two chart maps
  have hmq' : ∀ y : Γ(E, U), mq y =
      Scheme.Hom.pullbackSections ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y := by
    intro y
    rw [hmq y, Scheme.Hom.pullbackSections_apply]
    simp
  have hma' : ∀ y : Γ(E, U), ma y =
      L.pullbackIso.hom.app ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens))
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app
          ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens))
          (Scheme.Hom.pullbackSections ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y)) := by
    intro y
    have hc := Scheme.Hom.pullbackSectionsLE_congr
      ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E (U : X.Opens)
      ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) hVa haq y
    rw [Scheme.Hom.pullbackSectionsLE_self] at hc
    have hinv := congrArg (((Scheme.Modules.pullbackCongr haq).inv.app E).app
      ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens))) hc
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hinv
    rw [hma y, ← hinv, Scheme.Hom.pullbackSectionsLE_apply,
      Scheme.Hom.pullbackSections_apply]
  -- the retraction of pulled-back sections along `s`
  let φ := (Scheme.Modules.pullbackComp s ((Over.forget S).map (snd G (Over.mk p)))).app E ≪≫
    (Scheme.Modules.pullbackCongr hs).app E ≪≫ (Scheme.Modules.pullbackId X).app E
  let res := Scheme.Hom.pullbackSectionsLE s
    ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E)
    ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) U hUs
  let ν : Γ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E,
      (Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) →ₛₗ[
        (s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) U hUs).hom]
      Γ(E, U) :=
    { toFun := fun x => φ.hom.app U (res x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [map_smulₛₗ]
        exact Scheme.Modules.Hom.app_smul φ.hom _ _ }
  have hν : ∀ y : Γ(E, U), ν (Scheme.Hom.pullbackSections
      ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y) = y := by
    intro y
    have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom
      ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) s
      ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) le_rfl (W := (U : X.Opens))
      hUs y
    rw [Scheme.Hom.pullbackSectionsLE_self] at h1
    have h2 := Scheme.Hom.pullbackSectionsLE_congr
      (s ≫ (Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) U
      (hUs.trans (Set.preimage_mono (le_refl _))) hs y
    change ((Scheme.Modules.pullbackId X).hom.app E).app U
      (((Scheme.Modules.pullbackCongr hs).hom.app E).app U
        (((Scheme.Modules.pullbackComp s
          ((Over.forget S).map (snd G (Over.mk p)))).hom.app E).app U
          (res (Scheme.Hom.pullbackSections ((Over.forget S).map (snd G (Over.mk p))) E (U : X.Opens) y)))) = y
    refine (congrArg (fun z => ((Scheme.Modules.pullbackId X).hom.app E).app U
      (((Scheme.Modules.pullbackCongr hs).hom.app E).app U z)) h1).trans ?_
    refine (congrArg (((Scheme.Modules.pullbackId X).hom.app E).app U) h2).trans ?_
    refine Eq.trans ?_ (Scheme.Hom.pullbackSections_id E (U : X.Opens) y)
    exact congrArg (((Scheme.Modules.pullbackId X).hom.app E).app U)
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) E (U : X.Opens) y)
  -- the two composites of affine projective-bundle maps
  have happ : ∀ (f : X ⟶ X) (hf : f = 𝟙 X) (e' : (U : X.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)),
      f.appLE U U e' = 𝟙 _ := by
    rintro f rfl e'
    exact (Category.id_comp _).trans (X.presheaf.map_id _)
  have hspan : Submodule.span Γ(X, U) (Set.range ⇑ν) = ⊤ :=
    eq_top_iff.2 fun y _ => Submodule.subset_span ⟨_, hν y⟩
  have hmapq : affineProjectiveBundle.mapHom
        (s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) (U : X.Opens) hUs)
        ν hspan ≫
      affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
            (homOfLE (le_refl ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)))).op).hom.comp
            (((Over.forget S).map (snd G (Over.mk p))).app (U : X.Opens)).hom)) mq hsq = 𝟙 _ := by
    have hid : Submodule.span Γ(X, U) (Set.range ⇑(LinearMap.id :
        Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U))) = ⊤ := by
      simp
    have hχ : 𝟙 Γ(X, U) =
        ((Over.forget S).map (snd G (Over.mk p))).appLE (U : X.Opens)
          ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) le_rfl ≫
        s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) (U : X.Opens) hUs :=
      ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans (happ _ hs _)).symm
    refine (affineProjectiveBundle.mapHom_eq_comp (χ := 𝟙 Γ(X, U)) hχ mq ν
      (LinearMap.id : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U)) (fun y => ?_) hsq hspan hid).symm.trans
      (affineProjectiveBundle.mapHom_eq_id rfl _ (fun _ => rfl) hid)
    exact ((congrArg ν (hmq' y)).trans (hν y)).symm
  have hsa' : s ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) = 𝟙 X := by
    rw [haq, hs]
  have hmapa : affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, U))) T hT =
      affineProjectiveBundle.mapHom
        (s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) (U : X.Opens) hUs)
        ν hspan ≫
      affineProjectiveBundle.mapHom
        (CommRingCat.ofHom
          ((((Over.forget S).obj (G ⊗ Over.mk p)).presheaf.map
            (homOfLE hVa).op).hom.comp
            (((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).app
              (U : X.Opens)).hom)) ma hsa := by
    have hχ : CommRingCat.ofHom (RingHom.id Γ(X, U)) =
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))).appLE (U : X.Opens)
          ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) hVa ≫
        s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) (U : X.Opens) hUs :=
      ((Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans (happ _ hsa' _)).symm
    refine affineProjectiveBundle.mapHom_eq_comp hχ ma ν T (fun y => ?_) hsa hspan hT
    exact ((congrArg ν (hma' y)).trans (hchart hUs ν hν y)).symm
  -- assemble the chart identity
  have hbase : affineProjectiveBundle.mapHom
        (s.appLE ((Over.forget S).map (snd G (Over.mk p)) ⁻¹ᵁ (U : X.Opens)) (U : X.Opens) hUs)
        ν hspan ≫
      colimit.ι (projectiveBundleGluingData
        ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E)).functor
          ⟨_, hW⟩ ≫
      ((Scheme.Modules.pullback
        ((Over.forget S).map (snd G (Over.mk p)))).obj E).projectiveBundleπ =
      colimit.ι (projectiveBundleGluingData E).functor U ≫ E.projectiveBundleπ ≫ s := by
    have h1 := sectionChart_cover_comp_π
      ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E) ⟨_, hW⟩
    have h2 := sectionChart_cover_comp_π E U
    refine (congrArg (fun z => affineProjectiveBundle.mapHom _ ν hspan ≫ z) h1).trans ?_
    refine (affineProjectiveBundle.mapHom_π_assoc _ ν hspan _).trans ?_
    refine (congrArg (fun z => affineProjectiveBundle.π Γ(X, U) Γ(E, U) ≫ z)
      (IsAffineOpen.SpecMap_appLE_fromSpec s hW U.2 hUs)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ s) h2.symm).trans ?_)
    exact Category.assoc _ _ _
  exact sectionChart_assemble s _ _ _ _ _ _ e _ _ _ hcq
    (congrArg (fun z => _ ≫ z) heπ) hbase hmapq heq hca hmapa h

end HodgeAtoms
