module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Hironaka.Algebra.SymmetricAlgebra.Away
import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- An occurring weight gives a section over a prescribed affine chart: if `b` occurs at `pt`
and `qW` is the chart point over an affine open `W` mapping to `pt`, then some section of the
weight-`b` summand over `W`, viewed in degree one of the symmetric algebra of the sections of
`E` over `W`, does not vanish at `qW`. (Restrict the occurring section to a basic open of `W`
around the base point of `pt` and clear denominators, using quasi-coherence of the summand.) -/
@[blueprint "occurring_weight_section_over_chart"]
theorem occurringWeightSection_overChart {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq)
    (pt : E.projectiveBundle) (b : ℤ) (hb : b ∈ occurringCharacterWeights p E L haq Wd pt)
    (W : X.AffineZariskiSite)
    (qW : affineProjectiveBundle Γ(X, W.toOpens) Γ(E, W.toOpens))
    (hqW : (projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ qW = pt) :
    ∃ t : Γ((Wd.summand b).toSheafOfModules, W.toOpens),
      SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens t) ∉
        qW.asHomogeneousIdeal.toIdeal := by
  obtain ⟨U, q, hq, s, hs⟩ := (mem_occurringCharacterWeights_iff p E L haq Wd pt b).mp hb
  haveI : Epi ((Scheme.Modules.pullbackId X).hom.app E) :=
    (projectiveBundleMap_of_pullbackId E).1
  have hPMapId : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E) = 𝟙 E.projectiveBundle :=
    (projectiveBundleMap_of_pullbackId E).2
  -- Restriction of sections commutes with module hom components.
  have happ_restrict : ∀ {F G : X.Modules} (φ : F ⟶ G) {V U' : X.Opens} (h : V ≤ U')
      (t : Γ(F, U')),
      Scheme.Modules.Hom.app φ V (F.presheaf.map (homOfLE h).op t) =
        G.presheaf.map (homOfLE h).op (Scheme.Modules.Hom.app φ U' t) := by
    intro F G φ V U' h t
    have hnat := φ.mapPresheaf.naturality (homOfLE h).op
    exact congr($hnat t)
  -- The base point of a chart point lies in the chart's open.
  have hbase : ∀ (A : X.affineOpens) (qA : affineProjectiveBundle Γ(X, A) Γ(E, A)),
      (projectiveBundleGluingData E).cover.f A qA = pt →
      E.projectiveBundleπ pt ∈ (A : X.Opens) := by
    intro A qA hqA
    have h := (projectiveBundleGluingData E).preimage_toBase_eq_range_ι A
    have hmem : pt ∈ Set.range (colimit.ι (projectiveBundleGluingData E).functor A) :=
      ⟨qA, by rw [← (projectiveBundleGluingData E).cover_f A]; exact hqA⟩
    have hmem' := h.symm ▸ hmem
    obtain ⟨y, hy⟩ := hmem'
    rw [AlgebraicGeometry.Scheme.directedAffineCover_f] at hy
    have hπ : E.projectiveBundleπ pt = (projectiveBundleGluingData E).toBase pt := rfl
    rw [hπ, ← hy]
    exact y.property
  have hxW : E.projectiveBundleπ pt ∈ W.toOpens :=
    hbase ⟨W.toOpens, W.property⟩ qW hqW
  have hxU : E.projectiveBundleπ pt ∈ (U : X.Opens) := hbase U q hq
  -- A basic open of `W` around the base point, contained in `U`.
  obtain ⟨f, hfU, hxf⟩ := W.property.exists_basicOpen_le (V := (U : X.Opens))
    ⟨E.projectiveBundleπ pt, hxU⟩ hxW
  have hVaff : IsAffineOpen (X.basicOpen f) := W.property.basicOpen f
  set Vaff : X.affineOpens := ⟨X.basicOpen f, hVaff⟩ with hVaffdef
  have hVW : (Vaff : X.Opens) ≤ W.toOpens := X.basicOpen_le f
  have hVU : (Vaff : X.Opens) ≤ (U : X.Opens) := hfU
  -- The chart point over the basic open mapping to `pt`.
  obtain ⟨qV, hqV⟩ : ∃ qV : affineProjectiveBundle Γ(X, Vaff) Γ(E, Vaff),
      (projectiveBundleGluingData E).cover.f Vaff qV = pt := by
    have hmem : pt ∈ Set.range (colimit.ι (projectiveBundleGluingData E).functor Vaff) := by
      rw [← (projectiveBundleGluingData E).preimage_toBase_eq_range_ι Vaff]
      exact ⟨⟨E.projectiveBundleπ pt, hxf⟩, rfl⟩
    obtain ⟨qV, hqV⟩ := hmem
    refine ⟨qV, ?_⟩
    rw [(projectiveBundleGluingData E).cover_f Vaff]
    exact hqV
  -- Chart data for an inclusion of affines: restriction map and point identification.
  have hchart_at : ∀ (A : X.affineOpens) (hVA : (Vaff : X.Opens) ≤ (A : X.Opens))
      (qA : affineProjectiveBundle Γ(X, A) Γ(E, A)),
      (projectiveBundleGluingData E).cover.f A qA = pt →
      ∃ (ψ : Γ(X, A) →+* Γ(X, Vaff)) (m : Γ(E, A) →ₛₗ[ψ] Γ(E, Vaff))
        (hs : Submodule.span Γ(X, Vaff) (Set.range m) = ⊤),
        (∀ t, m t = E.presheaf.map (homOfLE hVA).op t) ∧
        affineProjectiveBundle.map ψ m hs qV = qA := by
    intro A hVA qA hqA
    have hVA' : (Vaff : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (A : X.Opens) := hVA
    obtain ⟨m, hm0, hs, hcheq⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E E
      ((Scheme.Modules.pullbackId X).hom.app E) A Vaff hVA'
    refine ⟨_, m, hs, ?_, ?_⟩
    · intro t
      have hid : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E)
            (𝟙 X ⁻¹ᵁ (A : X.Opens))
            (Scheme.Hom.pullbackSections (𝟙 X) E (A : X.Opens) t) = t :=
        Scheme.Hom.pullbackSections_id E (A : X.Opens) t
      rw [hm0 t, Scheme.Hom.pullbackSectionsLE_apply,
        happ_restrict ((Scheme.Modules.pullbackId X).hom.app E) hVA', hid]
      rfl
    · haveI : AlgebraicGeometry.IsOpenImmersion ((projectiveBundleGluingData E).cover.f A) :=
        (projectiveBundleGluingData E).cover.map_prop A
      apply ((projectiveBundleGluingData E).cover.f A).isOpenEmbedding.injective
      rw [hqA, (projectiveBundleGluingData E).cover_f A]
      have h := congrFun (congrArg (fun f => f.base) hcheq) qV
      have hpt : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
          ((Scheme.Modules.pullbackId X).hom.app E)
          (colimit.ι (projectiveBundleGluingData E).functor Vaff qV) = pt := by
        rw [hPMapId, ← (projectiveBundleGluingData E).cover_f Vaff]
        exact hqV
      exact h.symm.trans hpt
  obtain ⟨ψW, mW, hsW, hmW, hmapW⟩ :=
    hchart_at ⟨W.toOpens, W.property⟩ hVW qW hqW
  obtain ⟨ψU, mU, hsU, hmU, hmapU⟩ := hchart_at U hVU q hq
  -- Membership in a mapped chart prime is membership after the graded map.
  have hmem_aff : ∀ {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
      [AddCommGroup N] [Module B N] (ψ : A →+* B) (m : M →ₛₗ[ψ] N)
      (hs : Submodule.span B (Set.range m) = ⊤) (qb : affineProjectiveBundle B N)
      (a : SymmetricAlgebra A M),
      a ∈ ((affineProjectiveBundle.map ψ m hs) qb).asHomogeneousIdeal.toIdeal ↔
        (SymmetricAlgebra.hironakaGradedMap ψ m) a ∈ qb.asHomogeneousIdeal.toIdeal := by
    intro A B M N _ _ _ _ _ _ ψ m hs qb a
    have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
      (SymmetricAlgebra.hironakaGradedMap ψ m)
      (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m hs) qb
    constructor
    · intro ha
      have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
          (SymmetricAlgebra.hironakaGradedMap ψ m)
          (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m hs)).hom.base) qb).asHomogeneousIdeal :=
        ha
      have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m) ⁻¹' ↑qb.asHomogeneousIdeal :=
        hcar ▸ ha'
      exact ha''
    · intro ha
      have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m) ⁻¹' ↑qb.asHomogeneousIdeal := ha
      have ha'' := hcar.symm ▸ ha'
      exact ha''
  -- Clear denominators in `E` over `W`, then project to the summand.
  obtain ⟨k, e, he⟩ := W.property.exists_restrictOpen_eq_pow_smul E f
    (E.presheaf.map (homOfLE hVU).op (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s))
  have he' : E.presheaf.map (homOfLE hVW).op e =
      (X.presheaf.map (homOfLE hVW).op f) ^ k •
        (E.presheaf.map (homOfLE hVU).op
          (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s)) := he
  refine ⟨Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e, ?_⟩
  intro hmem
  -- The image of the chosen section restricts to `f^k` times the restricted witness.
  have hprojι : ∀ t : Γ((Wd.summand b).toSheafOfModules, (Vaff : X.Opens)),
      Scheme.Modules.Hom.app (Wd.projection b) (Vaff : X.Opens)
        (Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens) t) = t := by
    intro t
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ (Vaff : X.Opens) t)
      (Wd.inclusion_projection b)
  have htV : Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
        ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVW).op
          (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e)) =
      (X.presheaf.map (homOfLE hVW).op f) ^ k •
        Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
          ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVU).op s) := by
    have step1 : (Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVW).op
          (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e) =
        Scheme.Modules.Hom.app (Wd.projection b) (Vaff : X.Opens)
          (E.presheaf.map (homOfLE hVW).op e) :=
      (happ_restrict (Wd.projection b) hVW e).symm
    have step2 : E.presheaf.map (homOfLE hVU).op
          (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s) =
        Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
          ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVU).op s) :=
      (happ_restrict (Wd.summand b).ι hVU s).symm
    calc Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
          ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVW).op
            (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e))
        = Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
            (Scheme.Modules.Hom.app (Wd.projection b) (Vaff : X.Opens)
              (E.presheaf.map (homOfLE hVW).op e)) := congrArg _ step1
      _ = Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
            (Scheme.Modules.Hom.app (Wd.projection b) (Vaff : X.Opens)
              ((X.presheaf.map (homOfLE hVW).op f) ^ k •
                Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
                  ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map
                    (homOfLE hVU).op s))) := by rw [he', step2]
      _ = (X.presheaf.map (homOfLE hVW).op f) ^ k •
            Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
              ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map
                (homOfLE hVU).op s) :=
        (congrArg _
          ((Scheme.Modules.Hom.app_smul _ _ _).trans
            (congrArg _ (hprojι _)))).trans (Scheme.Modules.Hom.app_smul _ _ _)
  -- Transport the assumed vanishing to the basic-open chart.
  have hgy : (SymmetricAlgebra.hironakaGradedMap ψW mW)
        (SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
            (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e))) =
      algebraMap Γ(X, Vaff) (SymmetricAlgebra Γ(X, Vaff) Γ(E, Vaff))
          ((X.presheaf.map (homOfLE hVW).op f) ^ k) *
        (SymmetricAlgebra.ι Γ(X, Vaff) Γ(E, Vaff)
          (Scheme.Modules.Hom.app (Wd.summand b).ι (Vaff : X.Opens)
            ((Scheme.Modules.presheaf (Wd.summand b).toSheafOfModules).map (homOfLE hVU).op s))) := by
    rw [SymmetricAlgebra.gradedMap_ι, hmW, ← happ_restrict (Wd.summand b).ι hVW, htV,
      _root_.map_smul, Algebra.smul_def]
  have hmemV : (SymmetricAlgebra.hironakaGradedMap ψW mW)
        (SymmetricAlgebra.ι Γ(X, W.toOpens) Γ(E, W.toOpens)
          (Scheme.Modules.Hom.app (Wd.summand b).ι W.toOpens
            (Scheme.Modules.Hom.app (Wd.projection b) W.toOpens e))) ∈
      qV.asHomogeneousIdeal.toIdeal :=
    (hmem_aff ψW mW hsW qV _).mp (hmapW ▸ hmem)
  rw [hgy] at hmemV
  rcases qV.isPrime.mem_or_mem hmemV with h1 | h2
  · have hfunit : IsUnit (X.presheaf.map (homOfLE hVW).op f) :=
      AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
    have hunit : IsUnit (algebraMap Γ(X, Vaff) (SymmetricAlgebra Γ(X, Vaff) Γ(E, Vaff))
        ((X.presheaf.map (homOfLE hVW).op f) ^ k)) := (hfunit.pow k).map _
    haveI : qV.asHomogeneousIdeal.toIdeal.IsPrime := qV.isPrime
    exact Ideal.notMem_of_isUnit _ hunit h1
  · have hgy2 : (SymmetricAlgebra.hironakaGradedMap ψU mU)
          (SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
            (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s)) =
        SymmetricAlgebra.ι Γ(X, Vaff) Γ(E, Vaff)
          (E.presheaf.map (homOfLE hVU).op
            (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s)) := by
      rw [SymmetricAlgebra.gradedMap_ι, hmU]
    rw [happ_restrict (Wd.summand b).ι hVU s] at h2
    have h3 : (SymmetricAlgebra.hironakaGradedMap ψU mU)
        (SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
          (Scheme.Modules.Hom.app (Wd.summand b).ι (U : X.Opens) s)) ∈
        qV.asHomogeneousIdeal.toIdeal := by
      rw [hgy2]
      exact h2
    exact hs (hmapU ▸ (hmem_aff ψU mU hsU qV _).mpr h3)

end HodgeAtoms
