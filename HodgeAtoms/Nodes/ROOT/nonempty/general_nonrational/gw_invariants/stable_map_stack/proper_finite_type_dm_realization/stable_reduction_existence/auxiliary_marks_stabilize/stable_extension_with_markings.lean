module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stabilizing_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.constant_closed_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.target_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.constant_map_range

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A field-valued point of the spectrum of a discrete valuation ring that does not lie over the
closed point factors through the spectrum of the fraction field. -/
private theorem exists_factor_genericPoint {A L : Type u} [CommRing A] [IsDomain A] [Field L]
    [Algebra A L] [IsFractionRing A L] {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : (s (IsLocalRing.closedPoint Ω)).asIdeal = ⊥) :
    ∃ t : Spec (.of Ω) ⟶ Spec (.of L),
      t ≫ Spec.map (CommRingCat.ofHom (algebraMap A L)) = s := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
  have hinj : Function.Injective ψ.hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : x ∈ (Spec.map ψ (IsLocalRing.closedPoint Ω)).asIdeal := by
      change ψ.hom x ∈ IsLocalRing.maximalIdeal Ω
      rw [hx]
      exact zero_mem _
    rw [hs] at h1
    exact h1
  refine ⟨Spec.map (CommRingCat.ofHom (IsFractionRing.lift (K := L) hinj)), ?_⟩
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact IsFractionRing.lift_algebraMap hinj x

/-- **A stable model with auxiliary markings.** Let `Y ⟶ S` be locally of finite type, `R` a
discrete valuation ring with fraction field `K` and `sR : Spec R ⟶ S`. Let `Q` be a genus-zero
prestable map to `Y` over `Spec R` whose restriction to `Spec K` is the stable map `X`. After a
finite separable extension `K'` of `K` with a chosen place `R'` above `R` there is a stable
genus-zero map over `Spec R'` with `r` more markings whose restriction to `Spec K'` is, after
forgetting these, the restriction of `X`. Either `X` has at least three markings or this stable
map is not constant on any geometric fibre. -/
theorem exists_stable_extension_with_markings {S Y : Scheme.{u}} (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] {n : ℕ} (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (.of R) ⟶ S) (Q : PrestableMap (pullback.snd sY sR) n)
    (hQ : GenusZero Q.curve.toBase)
    (X : PrestableMap (pullback.snd sY
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) n) (hX : X.IsStableMap)
    (e : (Q.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).postcomp
      (r := pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
      (pullback.map (pullback.snd sY sR) (Spec.map (CommRingCat.ofHom (algebraMap R K))) sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) (pullback.fst sY sR) (𝟙 _) sR
        pullback.condition.symm (Category.id_comp _).symm) (by simp) ≅ X) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (r : ℕ)
      (W : PrestableMap (pullback.snd sY
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)) (n + r)),
      W.IsStableMap ∧ GenusZero W.curve.toBase ∧
      Nonempty (((W.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap E.localRing E.extensionField)))).postcomp
          (r := pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
          (pullback.map (pullback.snd sY
              (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR))
            (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))) sY
            (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
            (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)) (𝟙 _)
            (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)
            pullback.condition.symm
            (by simp only [Category.id_comp, ← Category.assoc, ← Spec.map_comp,
              ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])) (by simp)).reindex
          (Fin.castAddEmb r) ≅
          (X.pullback (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)))).postcomp
            (r := pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
            (pullback.map (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
              (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) sY
              (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
                Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
              (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) (𝟙 _)
              (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
              pullback.condition.symm (Category.id_comp _).symm) (by simp)) ∧
      (3 ≤ n ∨ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
        (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
        ¬ (Set.range (W.pullback s).map).Subsingleton) := by
  have hQj : (Q.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).IsStableMap :=
    PrestableMap.IsStableMap.of_postcomp _ _ (hX.of_iso e.symm)
  obtain ⟨E, r, W₀, hW₀, hst⟩ := exists_stabilizing_markings R K Q hQj
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hiso := isIso_pullback_map_target sY sR
    (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) _ rfl
  have hiso' := isIso_pullback_map_target sY
    (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
    (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) _ rfl
  have hgen : GenusZero W₀.curve.toBase := by
    have h1 : GenusZero (W₀.reindex (Fin.castAddEmb r)).curve.toBase := by
      rw [hW₀]
      exact GenusZero.of_isPullback (IsPullback.of_hasPullback Q.curve.toBase _) hQ
    exact h1
  -- the comparison of the generic fibres
  obtain ⟨c₁⟩ := nonempty_iso_pullback_pullback_postcomp sY sR _
    (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
    (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)))
    (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))) rfl
    (by rw [← Category.assoc, hsq, Category.assoc]) _ hsq Q
  obtain ⟨c₂⟩ := nonempty_iso_pullback_pullback_postcomp sY sR _ _
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) rfl rfl _ rfl Q
  rw [← hW₀] at c₁
  have c := c₁ ≪≫ c₂.symm ≪≫ (nonempty_iso_pullback_postcomp_of_iso e _ _ _).some
  let W := W₀.postcomp (r := pullback.snd sY
    (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR))
    (pullback.map (pullback.snd sY sR) (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))) sY
    (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR) (pullback.fst sY sR) (𝟙 _) sR
    pullback.condition.symm (Category.id_comp _).symm) (by simp)
  have hWst : W.IsStableMap := (PrestableMap.isStableMap_postcomp_iff _ _ _).2 hst
  refine ⟨E, r, W, hWst, hgen, ⟨c⟩, ?_⟩
  by_cases hn : 3 ≤ n
  · exact Or.inl hn
  refine Or.inr fun Ω _ _ s hs => hn ?_
  -- some geometric generic fibre is constant
  obtain ⟨Ω', _, _, t, ht⟩ : ∃ (Ω' : Type u) (_ : Field Ω') (_ : IsAlgClosed Ω')
      (t : Spec (.of Ω') ⟶ Spec (.of E.extensionField)), (Set.range (W.pullback
        (t ≫ Spec.map (CommRingCat.ofHom
          (algebraMap E.localRing E.extensionField)))).map).Subsingleton := by
    by_cases hx : (s (IsLocalRing.closedPoint Ω)).asIdeal = ⊥
    · obtain ⟨t, rfl⟩ := exists_factor_genericPoint (L := E.extensionField) s hx
      exact ⟨Ω, inferInstance, inferInstance, t, hs⟩
    · have hx' : s (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint E.localRing :=
        PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
          ((s (IsLocalRing.closedPoint Ω)).isPrime.isMaximal hx))
      exact ⟨AlgebraicClosure E.extensionField, inferInstance, inferInstance,
        Spec.map (CommRingCat.ofHom (algebraMap E.extensionField _)),
        subsingleton_range_pullback_of_closedPoint W s hx' hs _⟩
  have transfer : ∀ {A B : PrestableMap (pullback.snd sY
      (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) n}, (A ≅ B) →
      (Set.range (A.pullback t).map).Subsingleton → (Set.range (B.pullback t).map).Subsingleton :=
    fun i h => subsingleton_range_map_of_iso ((PrestableMap.pullbackFunctor t).mapIso i) h
  have h2 := transfer c (subsingleton_range_map_pullback_postcomp _ _ _ t
    (subsingleton_range_map_pullback_pullback W _ t ht))
  refine three_le_of_subsingleton_range_map _ ?_ ?_ h2
  swap
  · refine PrestableMap.IsStableMap.pullback ?_ t
    exact (PrestableMap.isStableMap_postcomp_iff _ _ _).2 (hX.pullback _)
  -- the genus of the generic fibre
  have h3 : GenusZero X.curve.toBase :=
    genusZero_of_iso e (GenusZero.of_isPullback
      (IsPullback.of_hasPullback Q.curve.toBase _) hQ)
  exact GenusZero.of_isPullback (IsPullback.of_hasPullback _ _)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback X.curve.toBase _) h3)

end HodgeAtoms.Stack
