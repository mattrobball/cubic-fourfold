module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_representability_alg_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Algebra.SymmetricAlgebra.Away
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.translation_left_of_fixed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms


local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

open AlgebraicGeometry.Scheme.Modules in
/-- If the weight `b` occurs at a point of the projective bundle and no other weight
occurs there, then the point lies in the image of the weight-`b` summand
projective-bundle map. The chart representative is pulled back along the graded
map of the summand inclusion; its image is the original point because the
composite inclusion-projection differs from the identity only by sections of
the other summands, which all vanish at the point. -/
theorem mem_range_projectiveBundleMap_of_occurring {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (b : ℤ)
    (hqc : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent)
    (pt : E.projectiveBundle)
    (hb : b ∈ occurringCharacterWeights p E L haq D pt)
    (hbocc : ∀ c : ℤ, c ≠ b → c ∉ occurringCharacterWeights p E L haq D pt) :
    letI : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent := hqc
    letI : ∀ c : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection c) := fun c =>
      have : Epi (D.projection c) :=
        SplitEpi.epi ⟨(D.summand c).ι, D.inclusion_projection c⟩
      epi_comp _ _
    pt ∈ Set.range (Scheme.Modules.projectiveBundleMap (𝟙 X) E
      (D.summand b).toSheafOfModules
      ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) := by
  letI : ∀ c : ℤ, ((D.summand c).toSheafOfModules).IsQuasicoherent := hqc
  letI : ∀ c : ℤ, Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection c) := fun c =>
    have : Epi (D.projection c) :=
      SplitEpi.epi ⟨(D.summand c).ι, D.inclusion_projection c⟩
    epi_comp _ _
  obtain ⟨U, q, hq, sb, hsb⟩ := (mem_occurringCharacterWeights_iff p E L haq D pt b).mp hb
  set σ : Γ(X, (U : X.Opens)) →+* Γ(X, (U : X.Opens)) :=
    ((X.presheaf.map
      (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
      (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom with hσdef
  haveI : ((D.summand b).toSheafOfModules).IsQuasicoherent := hqc b
  letI : Module Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)) :=
    (E.val.obj (Opposite.op (U : X.Opens))).isModule
  letI : Module Γ(X, (U : X.Opens))
      Γ(((D.summand b).toSheafOfModules), (U : X.Opens)) :=
    (((D.summand b).toSheafOfModules).val.obj (Opposite.op (U : X.Opens))).isModule
  have hσid : ∀ r : Γ(X, (U : X.Opens)), σ r = r := by
    intro r
    have hmor : (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op =
        𝟙 (Opposite.op (U : X.Opens)) := rfl
    have hmapid : X.presheaf.map (𝟙 (Opposite.op (U : X.Opens))) =
        𝟙 (CommRingCat.of Γ(X, (U : X.Opens))) :=
      CategoryTheory.Functor.map_id _ _
    have e1 : (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom r = r := by
      simp
      rfl
    have e2 : ∀ s : Γ(X, (𝟙 X) ⁻¹ᵁ (U : X.Opens)),
        ((X.presheaf.map
          (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom) s = s := by
      intro s
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmapid) s
    rw [hσdef]
    simp only [RingHom.comp_apply]
    rw [e2, e1]
  obtain ⟨m, hm, hs_span, hchart⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E
    ((D.summand b).toSheafOfModules)
    ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b) U U le_rfl
  set n : Γ(((D.summand b).toSheafOfModules), (U : X.Opens)) →ₛₗ[σ]
      Γ(E, (U : X.Opens)) :=
    { toFun := Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)
      map_add' := map_add _
      map_smul' := fun r t => by
        have h := Scheme.Modules.Hom.app_smul (D.summand b).ι r t
        simpa [hσid r] using h } with hndef
  have hn_apply : ∀ t, n t =
      Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) t := fun t => rfl
  have hm_apply : ∀ e : Γ(E, (U : X.Opens)),
      m e = Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e := by
    intro e
    rw [hm e]
    show (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens))
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E) (U : X.Opens))
          (Scheme.Hom.pullbackSectionsLE (𝟙 X) E (U : X.Opens) ((𝟙 X) ⁻¹ᵁ (U : X.Opens))
            le_rfl e)) =
      (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens)) e
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_id]
  set f := SymmetricAlgebra.hironakaGradedMap σ m with hfdef
  set g := SymmetricAlgebra.hironakaGradedMap σ n with hgdef
  set J : Ideal (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) :=
    Ideal.span {a | ∃ (c : ℤ) (_ : c ≠ b)
      (t : Γ(((D.summand c).toSheafOfModules), (U : X.Opens))),
      a = SymmetricAlgebra.ι _ _ (Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens) t)}
    with hJdef
  have hJq : J ≤ q.asHomogeneousIdeal.toIdeal := by
    rw [hJdef, Ideal.span_le]
    rintro a ⟨c, hc, t, rfl⟩
    by_contra hnot
    exact hbocc c hc ((mem_occurringCharacterWeights_iff p E L haq D pt c).mpr
      ⟨U, q, hq, t, hnot⟩)
  obtain ⟨ρ, κ, -, -, -, hproj⟩ := D.on_affines
  have hdecomp : ∀ e : Γ(E, (U : X.Opens)), ∃ t : Finset ℤ,
      (∀ c ∉ t, Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e = 0) ∧
      e = ∑ c ∈ t, Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
        (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e) := by
    intro e
    letI : X.Over (Spec (CommRingCat.of R)) := ⟨p⟩
    letI : Module R Γ(E, (U : X.Opens)) :=
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op (U : X.Opens))).hom
    letI : TauCeti.Comodule R (MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1)))
        Γ(E, (U : X.Opens)) := ρ ⟨(U : X.Opens), U.2⟩
    obtain ⟨t, htvanish, ht⟩ := comodule_eq_sum_weightProj_rankOne (R := R) Γ(E, (U : X.Opens)) e
    have hproj' : ∀ c : ℤ,
        Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
          (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e) =
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          Γ(E, (U : X.Opens)) (χ c) e := fun c => hproj c ⟨(U : X.Opens), U.2⟩ e
    refine ⟨t, ?_, ?_⟩
    · intro c hc
      have h0 : Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
          (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e) = 0 := by
        rw [hproj' c]
        exact htvanish c hc
      have hcomp : (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens))
          (Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
            (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e)) =
          Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e := by
        have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ (U : X.Opens)
          (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e))
          (D.inclusion_projection c)
        exact h2
      rw [h0, map_zero] at hcomp
      exact hcomp.symm
    · nth_rewrite 1 [ht]
      exact Finset.sum_congr rfl fun c _ => (hproj' c).symm
  have hdiffι : ∀ e : Γ(E, (U : X.Opens)),
      SymmetricAlgebra.ι _ _ e - (g.comp f) (SymmetricAlgebra.ι _ _ e) ∈ J := by
    intro e
    rw [GradedRingHom.comp_apply, hfdef, hgdef, SymmetricAlgebra.gradedMap_ι,
      SymmetricAlgebra.gradedMap_ι, hm_apply, hn_apply, ← map_sub]
    obtain ⟨t, htvanish, ht⟩ := hdecomp e
    have hsum : e - Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)
        (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) e) =
        ∑ c ∈ t.erase b, Scheme.Modules.Hom.app (D.summand c).ι (U : X.Opens)
          (Scheme.Modules.Hom.app (D.projection c) (U : X.Opens) e) := by
      by_cases hbmem : b ∈ t
      · nth_rewrite 1 [ht]
        rw [← Finset.sum_erase_add _ _ hbmem, add_sub_cancel_right]
      · rw [htvanish b hbmem, map_zero, sub_zero, Finset.erase_eq_self.mpr hbmem]
        exact ht
    rw [hsum, map_sum]
    refine Ideal.sum_mem _ fun c hc => ?_
    refine Ideal.subset_span ⟨c, Finset.ne_of_mem_erase hc, _, rfl⟩
  have hdiff : ∀ a : SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)),
      a - (g.comp f) a ∈ J := by
    set S : Subalgebra Γ(X, (U : X.Opens))
        (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) :=
      { carrier := {a | a - (g.comp f) a ∈ J}
        mul_mem' := by
          intro x y hx hy
          show x * y - (g.comp f) (x * y) ∈ J
          have heq : x * y - (g.comp f) (x * y) =
              x * (y - (g.comp f) y) + (x - (g.comp f) x) * ((g.comp f) y) := by
            simp [map_mul]
            ring
          rw [heq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hx)
        one_mem' := by simp
        add_mem' := by
          intro x y hx hy
          show x + y - (g.comp f) (x + y) ∈ J
          have heq : x + y - (g.comp f) (x + y) =
              (x - (g.comp f) x) + (y - (g.comp f) y) := by
            simp [map_add]
            ring
          rw [heq]
          exact Ideal.add_mem _ hx hy
        zero_mem' := by simp
        algebraMap_mem' := by
          intro r
          show (algebraMap Γ(X, (U : X.Opens))
              (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) r) -
            (g.comp f) (algebraMap Γ(X, (U : X.Opens))
              (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) r) ∈ J
          have h1 : (g.comp f) (algebraMap Γ(X, (U : X.Opens))
              (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) r) =
              algebraMap Γ(X, (U : X.Opens))
                (SymmetricAlgebra Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) r := by
            simp [hfdef, hgdef, SymmetricAlgebra.gradedMap_algebraMap, hσid]
          rw [h1, sub_self]
          exact Ideal.zero_mem _ } with hSdef
    intro a
    have ha : a ∈ Algebra.adjoin Γ(X, (U : X.Opens))
        (Set.range (SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)))) := by
      rw [SymmetricAlgebra.adjoin_range_ι]
      exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      exact hdiffι e
    | algebraMap r => exact S.algebraMap_mem r
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | mul x y _ _ hx hy => exact S.mul_mem hx hy
  have hcomapeq : (q.asHomogeneousIdeal.comap g).comap f = q.asHomogeneousIdeal := by
    apply le_antisymm
    · intro a ha
      have h1 : (g.comp f) a ∈ q.asHomogeneousIdeal.toIdeal := ha
      have h2 : a - (g.comp f) a ∈ q.asHomogeneousIdeal.toIdeal := hJq (hdiff a)
      have h3 : a = (g.comp f) a + (a - (g.comp f) a) := by ring
      rw [h3]
      exact Ideal.add_mem _ h1 h2
    · intro a ha
      show (g.comp f) a ∈ q.asHomogeneousIdeal.toIdeal
      have h2 : a - (g.comp f) a ∈ q.asHomogeneousIdeal.toIdeal := hJq (hdiff a)
      have h3 : (g.comp f) a = a - (a - (g.comp f) a) := by ring
      rw [h3]
      exact Ideal.sub_mem _ ha h2
  set qb : ProjectiveSpectrum
      (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens))
        Γ(((D.summand b).toSheafOfModules), (U : X.Opens))) :=
    { asHomogeneousIdeal := q.asHomogeneousIdeal.comap g
      isPrime := q.isPrime.comap g
      not_irrelevant_le := by
        intro hle
        have hmem : SymmetricAlgebra.ι _ _ sb ∈
            (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens))
              Γ(((D.summand b).toSheafOfModules), (U : X.Opens)) 1) := by
          simpa only [_root_.SymmetricAlgebra.grading, pow_one] using
            LinearMap.mem_range_self (SymmetricAlgebra.ι _ _) sb
        have hirr : SymmetricAlgebra.ι _ _ sb ∈
            HomogeneousIdeal.irrelevant
              (_root_.SymmetricAlgebra.grading Γ(X, (U : X.Opens))
                Γ(((D.summand b).toSheafOfModules), (U : X.Opens))) :=
          HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one hmem
        have hmemq : SymmetricAlgebra.ι _ _ sb ∈
            (q.asHomogeneousIdeal.comap g).toIdeal := hle hirr
        rw [HomogeneousIdeal.toIdeal_comap] at hmemq
        have hgeq : g.toRingHom (SymmetricAlgebra.ι _ _ sb) =
            SymmetricAlgebra.ι _ _ (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) sb) := by
          simp [hgdef, SymmetricAlgebra.gradedMap_ι, hn_apply]
        exact hsb (hgeq ▸ hmemq) } with hqbdef
  have hmapqb : affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m hs_span qb = q := by
    apply ProjectiveSpectrum.ext
    show (ProjectiveSpectrum.comapFun f
      (SymmetricAlgebra.irrelevant_le_map_gradedMap σ m hs_span) qb).asHomogeneousIdeal =
      q.asHomogeneousIdeal
    rw [ProjectiveSpectrum.comapFun_asHomogeneousIdeal]
    exact hcomapeq
  refine ⟨(projectiveBundleGluingData ((D.summand b).toSheafOfModules)).cover.f U qb, ?_⟩
  have h2 : (colimit.ι (projectiveBundleGluingData
        ((D.summand b).toSheafOfModules)).functor U ≫
      Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)) qb =
      (affineProjectiveBundle.mapHom (CommRingCat.ofHom
        (((X.presheaf.map (homOfLE (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op).hom).comp
          (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom)) m hs_span ≫
        colimit.ι (projectiveBundleGluingData E).functor U) qb := by
    rw [hchart]
    rfl
  have h2' : Scheme.Modules.projectiveBundleMap (𝟙 X) E ((D.summand b).toSheafOfModules)
        ((Scheme.Modules.pullbackId X).hom.app E ≫ D.projection b)
        (colimit.ι (projectiveBundleGluingData
          ((D.summand b).toSheafOfModules)).functor U qb) =
      colimit.ι (projectiveBundleGluingData E).functor U
        (affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m hs_span qb) := h2
  rw [hmapqb] at h2'
  have hqb2 : colimit.ι (projectiveBundleGluingData
      ((D.summand b).toSheafOfModules)).functor U qb =
      (projectiveBundleGluingData ((D.summand b).toSheafOfModules)).cover.f U qb := rfl
  rw [hqb2] at h2'
  exact h2'.trans hq

end HodgeAtoms
