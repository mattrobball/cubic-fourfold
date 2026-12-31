module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.exists_summand_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import Oka.AlgebraicGeometry.Modules.QuasicoherentSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.translation_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.torus_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiCompact
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.DualClosedPoints
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import StacksFrontier.AlgebraicGeometry.Variety.Projective.ProjectiveSpectrumSurjection
import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange
import TauCeti.RingTheory.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

public section

namespace HodgeAtoms



local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
/-- In a fixed affine chart over `U` containing a point of the projective bundle, a weight occurs
at that point exactly when some section of the corresponding summand over `U` does not vanish at
the chart point. -/
theorem occurringCharacterWeights_chart_iff
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (Spec (CommRingCat.of R))
      (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) inferInstance X p inferInstance E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (U : X.affineOpens) (q : affineProjectiveBundle Γ(X, U) Γ(E, U)) (b : ℤ) :
    b ∈ occurringCharacterWeights p E L haq D ((projectiveBundleGluingData E).cover.f U q) ↔
      ∃ s : Γ((D.summand b).toSheafOfModules, U),
        SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
          (Scheme.Modules.Hom.app (D.summand b).ι U s) ∉ q.asHomogeneousIdeal.toIdeal := by
  constructor
  · intro hb
    set pt := (projectiveBundleGluingData E).cover.f U q with hpt
    obtain ⟨Vw, qw, hqw, s, hs⟩ := (mem_occurringCharacterWeights_iff p E L haq D pt b).mp hb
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
    have hxU : E.projectiveBundleπ pt ∈ (U : X.Opens) := hbase U q hpt.symm
    have hxV : E.projectiveBundleπ pt ∈ (Vw : X.Opens) := hbase Vw qw hqw
    -- A basic open of `U` around the base point, contained in the witnessing chart `Vw`.
    obtain ⟨f, hfV, hxf⟩ := U.2.exists_basicOpen_le (V := (Vw : X.Opens))
      ⟨E.projectiveBundleπ pt, hxV⟩ hxU
    have hBaff : IsAffineOpen (X.basicOpen f) := U.2.basicOpen f
    set Baff : X.affineOpens := ⟨X.basicOpen f, hBaff⟩ with hBaffdef
    have hBaffU : (Baff : X.Opens) ≤ (U : X.Opens) := X.basicOpen_le f
    have hBaffV : (Baff : X.Opens) ≤ (Vw : X.Opens) := hfV
    -- The chart point over the basic open mapping to `pt`.
    obtain ⟨qb, hqb⟩ : ∃ qb : affineProjectiveBundle Γ(X, Baff) Γ(E, Baff),
        (projectiveBundleGluingData E).cover.f Baff qb = pt := by
      have hmem : pt ∈ Set.range (colimit.ι (projectiveBundleGluingData E).functor Baff) := by
        rw [← (projectiveBundleGluingData E).preimage_toBase_eq_range_ι Baff]
        exact ⟨⟨E.projectiveBundleπ pt, hxf⟩, rfl⟩
      obtain ⟨qb, hqb⟩ := hmem
      refine ⟨qb, ?_⟩
      rw [(projectiveBundleGluingData E).cover_f Baff]
      exact hqb
    -- Chart data for an inclusion of affines: restriction map and point identification.
    have hchart_at : ∀ (A : X.affineOpens) (hBA : (Baff : X.Opens) ≤ (A : X.Opens))
        (qA : affineProjectiveBundle Γ(X, A) Γ(E, A)),
        (projectiveBundleGluingData E).cover.f A qA = pt →
        ∃ (ψ : Γ(X, A) →+* Γ(X, Baff)) (m : Γ(E, A) →ₛₗ[ψ] Γ(E, Baff))
          (hs : Submodule.span Γ(X, Baff) (Set.range m) = ⊤),
          (∀ t, m t = E.presheaf.map (homOfLE hBA).op t) ∧
          affineProjectiveBundle.map ψ m hs qb = qA := by
      intro A hBA qA hqA
      have hBA' : (Baff : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (A : X.Opens) := hBA
      obtain ⟨m, hm0, hs, hcheq⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E E
        ((Scheme.Modules.pullbackId X).hom.app E) A Baff hBA'
      refine ⟨_, m, hs, ?_, ?_⟩
      · intro t
        have hid : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E)
              (𝟙 X ⁻¹ᵁ (A : X.Opens))
              (Scheme.Hom.pullbackSections (𝟙 X) E (A : X.Opens) t) = t :=
          Scheme.Hom.pullbackSections_id E (A : X.Opens) t
        rw [hm0 t, Scheme.Hom.pullbackSectionsLE_apply,
          happ_restrict ((Scheme.Modules.pullbackId X).hom.app E) hBA', hid]
        rfl
      · haveI : AlgebraicGeometry.IsOpenImmersion ((projectiveBundleGluingData E).cover.f A) :=
          (projectiveBundleGluingData E).cover.map_prop A
        apply ((projectiveBundleGluingData E).cover.f A).isOpenEmbedding.injective
        rw [hqA, (projectiveBundleGluingData E).cover_f A]
        have h := congrFun (congrArg (fun f => f.base) hcheq) qb
        have hptv : Scheme.Modules.projectiveBundleMap (𝟙 X) E E
            ((Scheme.Modules.pullbackId X).hom.app E)
            (colimit.ι (projectiveBundleGluingData E).functor Baff qb) = pt := by
          rw [hPMapId, ← (projectiveBundleGluingData E).cover_f Baff]
          exact hqb
        exact h.symm.trans hptv
    obtain ⟨ψU, mU, hsU, hmU, hmapU⟩ := hchart_at U hBaffU q hpt.symm
    obtain ⟨ψV, mV, hsV, hmV, hmapV⟩ := hchart_at Vw hBaffV qw hqw
    -- Membership in a mapped chart prime is membership after the graded map.
    have hmem_aff : ∀ {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
        [AddCommGroup N] [Module B N] (ψ : A →+* B) (m : M →ₛₗ[ψ] N)
        (hs : Submodule.span B (Set.range m) = ⊤) (qbb : affineProjectiveBundle B N)
        (a : SymmetricAlgebra A M),
        a ∈ ((affineProjectiveBundle.map ψ m hs) qbb).asHomogeneousIdeal.toIdeal ↔
          (SymmetricAlgebra.hironakaGradedMap ψ m) a ∈ qbb.asHomogeneousIdeal.toIdeal := by
      intro A B M N _ _ _ _ _ _ ψ m hs qbb a
      have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
        (SymmetricAlgebra.hironakaGradedMap ψ m)
        (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m hs) qbb
      constructor
      · intro ha
        have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
            (SymmetricAlgebra.hironakaGradedMap ψ m)
            (SymmetricAlgebra.irrelevant_le_map_gradedMap ψ m hs)).hom.base) qbb).asHomogeneousIdeal :=
          ha
        have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m) ⁻¹' ↑qbb.asHomogeneousIdeal :=
          hcar ▸ ha'
        exact ha''
      · intro ha
        have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap ψ m) ⁻¹' ↑qbb.asHomogeneousIdeal := ha
        have ha'' := hcar.symm ▸ ha'
        exact ha''
    -- Clear denominators in `E` over `U`, then project to the summand.
    obtain ⟨k, e, he⟩ := U.2.exists_restrictOpen_eq_pow_smul E f
      (E.presheaf.map (homOfLE hBaffV).op (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s))
    have he' : E.presheaf.map (homOfLE hBaffU).op e =
        (X.presheaf.map (homOfLE hBaffU).op f) ^ k •
          (E.presheaf.map (homOfLE hBaffV).op
            (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s)) := he
    refine ⟨Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e, ?_⟩
    intro hmem
    -- The image of the chosen section restricts to `f^k` times the restricted witness.
    have hprojι : ∀ t : Γ((D.summand b).toSheafOfModules, (Baff : X.Opens)),
        Scheme.Modules.Hom.app (D.projection b) (Baff : X.Opens)
          (Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens) t) = t := by
      intro t
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ (Baff : X.Opens) t)
        (D.inclusion_projection b)
    have htB : Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
          ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffU).op
            (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e)) =
        (X.presheaf.map (homOfLE hBaffU).op f) ^ k •
          Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
            ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffV).op s) := by
      have step1 : (Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffU).op
            (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e) =
          Scheme.Modules.Hom.app (D.projection b) (Baff : X.Opens)
            (E.presheaf.map (homOfLE hBaffU).op e) :=
        (happ_restrict (D.projection b) hBaffU e).symm
      have step2 : E.presheaf.map (homOfLE hBaffV).op
            (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s) =
          Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
            ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffV).op s) :=
        (happ_restrict (D.summand b).ι hBaffV s).symm
      calc Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
            ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffU).op
              (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e))
          = Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
              (Scheme.Modules.Hom.app (D.projection b) (Baff : X.Opens)
                (E.presheaf.map (homOfLE hBaffU).op e)) := congrArg _ step1
        _ = Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
              (Scheme.Modules.Hom.app (D.projection b) (Baff : X.Opens)
                ((X.presheaf.map (homOfLE hBaffU).op f) ^ k •
                  Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
                    ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map
                      (homOfLE hBaffV).op s))) := by rw [he', step2]
        _ = (X.presheaf.map (homOfLE hBaffU).op f) ^ k •
              Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
                ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map
                  (homOfLE hBaffV).op s) :=
          (congrArg _
            ((Scheme.Modules.Hom.app_smul _ _ _).trans
              (congrArg _ (hprojι _)))).trans (Scheme.Modules.Hom.app_smul _ _ _)
    -- Transport the assumed vanishing to the basic-open chart.
    have hgy : (SymmetricAlgebra.hironakaGradedMap ψU mU)
          (SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
            (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)
              (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e))) =
        algebraMap Γ(X, Baff) (SymmetricAlgebra Γ(X, Baff) Γ(E, Baff))
            ((X.presheaf.map (homOfLE hBaffU).op f) ^ k) *
          (SymmetricAlgebra.ι Γ(X, Baff) Γ(E, Baff)
            (Scheme.Modules.Hom.app (D.summand b).ι (Baff : X.Opens)
              ((Scheme.Modules.presheaf (D.summand b).toSheafOfModules).map (homOfLE hBaffV).op s))) := by
      rw [SymmetricAlgebra.gradedMap_ι, hmU, ← happ_restrict (D.summand b).ι hBaffU, htB,
        _root_.map_smul, Algebra.smul_def]
    have hmemB : (SymmetricAlgebra.hironakaGradedMap ψU mU)
          (SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
            (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)
              (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e))) ∈
        qb.asHomogeneousIdeal.toIdeal :=
      (hmem_aff ψU mU hsU qb _).mp (hmapU ▸ hmem)
    rw [hgy] at hmemB
    rcases qb.isPrime.mem_or_mem hmemB with h1 | h2
    · have hfunit : IsUnit (X.presheaf.map (homOfLE hBaffU).op f) :=
        AlgebraicGeometry.RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
      have hunit : IsUnit (algebraMap Γ(X, Baff) (SymmetricAlgebra Γ(X, Baff) Γ(E, Baff))
          ((X.presheaf.map (homOfLE hBaffU).op f) ^ k)) := (hfunit.pow k).map _
      haveI : qb.asHomogeneousIdeal.toIdeal.IsPrime := qb.isPrime
      exact Ideal.notMem_of_isUnit _ hunit h1
    · have hgy2 : (SymmetricAlgebra.hironakaGradedMap ψV mV)
            (SymmetricAlgebra.ι Γ(X, (Vw : X.Opens)) Γ(E, (Vw : X.Opens))
              (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s)) =
          SymmetricAlgebra.ι Γ(X, Baff) Γ(E, Baff)
            (E.presheaf.map (homOfLE hBaffV).op
              (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s)) := by
        rw [SymmetricAlgebra.gradedMap_ι, hmV]
      rw [happ_restrict (D.summand b).ι hBaffV s] at h2
      have h3 : (SymmetricAlgebra.hironakaGradedMap ψV mV)
            (SymmetricAlgebra.ι Γ(X, (Vw : X.Opens)) Γ(E, (Vw : X.Opens))
              (Scheme.Modules.Hom.app (D.summand b).ι (Vw : X.Opens) s)) ∈
          qb.asHomogeneousIdeal.toIdeal := by
        rw [hgy2]
        exact h2
      exact hs (hmapV ▸ (hmem_aff ψV mV hsV qb _).mpr h3)
  · intro h
    exact (mem_occurringCharacterWeights_iff p E L haq D
      ((projectiveBundleGluingData E).cover.f U q) b).mpr ⟨U, q, rfl, h⟩

end HodgeAtoms
