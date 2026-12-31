module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.base_change_transport

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- **Refining one nodal component model along a map of chosen extensions.** The base change of
a proper nodal model of the projective line with its map to `Y` and its disjoint smooth sections
is again such data over the larger local ring. -/
theorem exists_refinedModel {A L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (E D : TauCeti.FiniteDVRExtension A L) (T : E ⟶ D)
    {S Y : Scheme.{0}} (sY : Y ⟶ S) (sA : Spec (.of A) ⟶ S)
    (N : TauCeti.Model E.localRing E.extensionField
      (pullback (projectiveLine L ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))))
      (pullback.snd _ _))
    [N.IsProper] (hnodal : AtWorstNodalOfRelativeDimensionOne N.toBase)
    (gN : N.total ⟶ Y) (φ : projectiveLine L ⟶ Y)
    (hgN : gN ≫ sY = N.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap A E.localRing)) ≫ sA)
    (hgφ : N.genericι ≫ gN =
      pullback.fst (projectiveLine L ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))) ≫ φ)
    {ι : Type} (p : ι → (Spec (.of L) ⟶ projectiveLine L))
    (pE : ι → (Spec (.of E.extensionField) ⟶
      pullback (projectiveLine L ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField)))))
    (hpE : ∀ j, pE j ≫ pullback.snd (projectiveLine L ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))) = 𝟙 _)
    (hpEfst : ∀ j, pE j ≫ pullback.fst (projectiveLine L ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))) =
      Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField)) ≫ p j)
    (hsm : ∀ j, Set.range (N.extendSection (pE j) (hpE j)) ⊆ N.toBase.smoothLocus)
    (hdisj : Pairwise fun j j' => Disjoint (Set.range (N.extendSection (pE j) (hpE j)))
      (Set.range (N.extendSection (pE j') (hpE j')))) :
    ∃ (N' : TauCeti.Model D.localRing D.extensionField (projectiveLine D.extensionField)
        (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)))
      (_ : N'.IsProper),
      AtWorstNodalOfRelativeDimensionOne N'.toBase ∧
      (∃ g' : N'.total ⟶ Y,
        g' ≫ sY = N'.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap A D.localRing)) ≫ sA ∧
        N'.genericι ≫ g' = projectiveLine.baseChangeProjection L D.extensionField ≫ φ) ∧
      (∀ (j : ι) (p' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
        (hp' : p' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _),
        p' ≫ projectiveLine.baseChangeProjection L D.extensionField =
          Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j →
        Set.range (N'.extendSection p' hp') ⊆ N'.toBase.smoothLocus) ∧
      ∀ (j j' : ι) (p' p'' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
        (hp' : p' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _)
        (hp'' : p'' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _),
        j ≠ j' →
        p' ≫ projectiveLine.baseChangeProjection L D.extensionField =
          Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j →
        p'' ≫ projectiveLine.baseChangeProjection L D.extensionField =
          Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j' →
        Disjoint (Set.range (N'.extendSection p' hp')) (Set.range (N'.extendSection p'' hp'')) := by
  let toL := projectiveLine L ↘ Spec (.of L)
  let toD := projectiveLine D.extensionField ↘ Spec (.of D.extensionField)
  let kE := Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))
  let kD := Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField))
  let pi := projectiveLine.baseChangeProjection L D.extensionField
  let kT := Spec.map (CommRingCat.ofHom T.field.toRingHom)
  let kR := Spec.map (CommRingCat.ofHom T.localMap.toRingHom)
  let jE := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
  let jD := Spec.map (CommRingCat.ofHom (algebraMap D.localRing D.extensionField))
  have hk : kT ≫ kE = kD := by
    dsimp only [kT, kE, kD]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact T.field.comp_algebraMap
  have hP : IsPullback pi toD toL kD :=
    projectiveLine.isPullback_baseChangeProjection L D.extensionField
  have w : pi ≫ toL = (toD ≫ kT) ≫ kE := by rw [hP.w, Category.assoc, hk]
  let c : projectiveLine D.extensionField ⟶ pullback toL kE := pullback.lift pi (toD ≫ kT) w
  have c1 : c ≫ pullback.fst toL kE = pi := pullback.lift_fst _ _ _
  have c2 : c ≫ pullback.snd toL kE = toD ≫ kT := pullback.lift_snd _ _ _
  have hc : IsPullback c toD (pullback.snd toL kE) kT :=
    IsPullback.of_right (h₁₂ := pullback.fst toL kE) (v₁₃ := toL) (h₂₂ := kE)
      (by rw [c1, hk]; exact hP) c2 (IsPullback.of_hasPullback toL kE)
  have wR : kT ≫ jE = jD ≫ kR :=
    TauCeti.FiniteDVRExtension.Hom.SpecMap_field_comp_SpecMap_algebraMap T
  obtain ⟨N', v, sq, hv⟩ := exists_model_baseChange N kR kT wR hc
  have hproper : N'.IsProper :=
    MorphismProperty.of_isPullback (P := @IsProper) sq (inferInstance : IsProper N.toBase)
  have hnodal' : AtWorstNodalOfRelativeDimensionOne N'.toBase :=
    MorphismProperty.of_isPullback (P := @AtWorstNodalOfRelativeDimensionOne) sq hnodal
  have := N.flat
  have := N.locallyOfFinitePresentation
  have := N'.locallyOfFinitePresentation
  obtain ⟨σ, hσ, hσd⟩ := sections_baseChange sq (fun j => N.extendSection (pE j) (hpE j))
    (fun j => N.extendSection_toBase _ _) hsm hdisj
  have key (j : ι) (p' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
      (hp' : p' ≫ toD = 𝟙 _) (h : p' ≫ pi = kD ≫ p j) : σ j = N'.extendSection p' hp' := by
    have h2 : p' ≫ c = kT ≫ pE j := by
      apply pullback.hom_ext
      · rw [Category.assoc, c1, h, Category.assoc, hpEfst, ← Category.assoc, hk]
      · rw [Category.assoc, c2, ← Category.assoc, hp', Category.id_comp, Category.assoc, hpE,
          Category.comp_id]
    refine N'.eq_extendSection p' hp' (σ j) (hσ j).1 ?_
    apply sq.hom_ext
    · change (jD ≫ σ j) ≫ v = (p' ≫ N'.genericι) ≫ v
      rw [Category.assoc, (hσ j).2.1, ← Category.assoc, ← wR, Category.assoc, Category.assoc, hv]
      dsimp only [jE]
      rw [N.specMap_extendSection, ← Category.assoc, ← h2, Category.assoc]
    · rw [Category.assoc, (hσ j).1, Category.comp_id, Category.assoc, N'.genericι_toBase,
        ← Category.assoc, hp', Category.id_comp]
  have hkR : kR ≫ Spec.map (CommRingCat.ofHom (algebraMap A E.localRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap A D.localRing)) := by
    dsimp only [kR]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact T.localMap.comp_algebraMap
  refine ⟨N', hproper, hnodal', ⟨v ≫ gN, ?_, ?_⟩, fun j p' hp' h => ?_,
    fun j j' p' p'' hp' hp'' hne h h' => ?_⟩
  · rw [Category.assoc, hgN, ← Category.assoc, sq.w, Category.assoc, ← Category.assoc kR, hkR]
  · rw [← Category.assoc, hv, Category.assoc, hgφ, ← Category.assoc, c1]
  · rw [← key j p' hp' h]
    exact (hσ j).2.2
  · rw [← key j p' hp' h, ← key j' p'' hp'' h']
    exact hσd hne

end HodgeAtoms.Stack
