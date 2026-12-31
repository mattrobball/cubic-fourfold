module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution

public section

open CategoryTheory Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- A complex vanishing above `n` admits a termwise epimorphic quasi-isomorphism from a complex
of flat sheaves that also vanishes above `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child2"]
lemma boundedAboveFlatResolution :
    ∀ (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (n : ℤ),
      (∀ i, n < i → IsZero (K.X i)) →
        ∃ (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (φ : P ⟶ K),
          (∀ i, n < i → IsZero (P.X i)) ∧
            (∀ i, Flat R (P.X i)) ∧
              (∀ i, Epi (φ.f i)) ∧
                QuasiIso φ := by
  intro K n hK
  have : HasFilteredColimitsOfSize.{0, 0} (SheafOfModules.{u} (ringCatSheaf R)) :=
    hasFilteredColimitsOfSize_shrink.{0, 0, u, u}
  have : AB5OfSize.{0, 0} (SheafOfModules.{u} (ringCatSheaf R)) :=
    AB5OfSize_shrink.{0, 0, u, u} _
  -- a tensor functor by a zero object is exact, so zero objects are flat
  have hflatZero : ∀ X : SheafOfModules.{u} (ringCatSheaf R), IsZero X → Flat R X := by
    intro X hX
    have hz : ∀ Y, IsZero ((MonoidalCategory.tensorLeft X).obj Y) := fun Y => by
      rw [IsZero.iff_id_eq_zero]
      have h : 𝟙 ((MonoidalCategory.tensorLeft X).obj Y) =
          MonoidalCategoryStruct.whiskerRight (𝟙 X) Y :=
        (MonoidalCategory.id_whiskerRight X Y).symm
      rw [h, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
    refine ⟨⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩,
      ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩⟩
    · exact { lift := fun _ => 0
              fac := fun _ _ => (hz _).eq_of_tgt _ _
              uniq := fun _ _ _ => (hz _).eq_of_tgt _ _ }
    · exact { desc := fun _ => 0
              fac := fun _ _ => (hz _).eq_of_src _ _
              uniq := fun _ _ _ => (hz _).eq_of_src _ _ }
  -- flat covers that send zero objects to zero objects
  have hcover : ∀ X : SheafOfModules.{u} (ringCatSheaf R),
      ∃ (F : SheafOfModules.{u} (ringCatSheaf R)) (q : F ⟶ X),
        Epi q ∧ Flat R F ∧ (IsZero X → IsZero F) := by
    intro X
    by_cases hX : IsZero X
    · exact ⟨X, 𝟙 X, inferInstance, hflatZero X hX, fun _ => hX⟩
    · obtain ⟨ι, Y, f, hf, hflat⟩ := flatSheafGenerators R X
      exact ⟨_, f, hf, hflat, fun h => (hX h).elim⟩
  choose E p hp hE hE0 using hcover
  have : ∀ X, Epi (p X) := hp
  have : ∀ X, PreservesFiniteLimits (MonoidalCategory.tensorLeft (E X)) := fun X => (hE X).1
  have hstage : ∀ (k : ℕ) (i : ℤ), n < i →
      IsZero (((CochainComplex.kFlatResolution.sequence E p K).obj k).X i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact hE0 _ (IsZero.of_mono (K.iCycles i) (hK i hi))
    | succ k ih =>
      intro i hi
      let f := (CochainComplex.kFlatResolution.toComplex E p K).app k
      have hP : IsZero (((CochainComplex.kFlatResolution.sequence E p K).obj k).X (i + 1)) :=
        ih _ (by omega)
      have hW : IsZero (CochainComplex.kFlatResolution.boundaryPairs f (i + 1)) := by
        rw [IsZero.iff_id_eq_zero]
        apply pullback.hom_ext
        · exact (IsZero.of_mono (HomologicalComplex.iCycles _ (i + 1)) hP).eq_of_tgt _ _
        · exact (hK (i + 1 - 1) (by omega)).eq_of_tgt _ _
      exact IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hE0 _ hW, ih i hi⟩)
        (homotopyCofiber.XIsoBiprod (CochainComplex.kFlatResolution.attachingMap f
          fun j => p (CochainComplex.kFlatResolution.boundaryPairs f j)) i (i + 1) rfl)
  have hepi : ∀ i, Epi (((CochainComplex.kFlatResolution.toComplex E p K).app 1).f i) := by
    intro m
    let f := (CochainComplex.kFlatResolution.toComplex E p K).app 0
    have hcyc : Epi (cyclesMap f (m + 1)) := by
      have hfac := K.iCyclesIso_inv_cyclesMap_fromGraded (fun j => p (K.cycles j)) (m + 1)
      have h : Epi (((graded (.up ℤ) fun j => E (K.cycles j)).iCyclesIso (m + 1) _ rfl rfl).inv ≫
          cyclesMap (K.fromGraded fun j => p (K.cycles j)) (m + 1)) := by
        rw [hfac]
        exact hp _
      exact epi_of_epi
        ((graded (.up ℤ) fun j => E (K.cycles j)).iCyclesIso (m + 1) _ rfl rfl).inv
        (cyclesMap (K.fromGraded fun j => p (K.cycles j)) (m + 1))
    have key : Epi ((CochainComplex.kFlatResolution.attachDesc f
        fun j => p (CochainComplex.kFlatResolution.boundaryPairs f j)).f m) := by
      rw [epi_iff_surjective_up_to_refinements]
      intro A x
      let x' : A ⟶ K.X (m + 1 - 1) := x ≫ (K.XIsoOfEq (by omega : m = m + 1 - 1)).hom
      obtain ⟨A₁, π₁, _, c, hc⟩ := surjective_up_to_refinements_of_epi (cyclesMap f (m + 1))
        (x' ≫ K.toCycles (m + 1 - 1) (m + 1))
      obtain ⟨A₂, π₂, _, z, hz⟩ := surjective_up_to_refinements_of_epi
        (p (CochainComplex.kFlatResolution.boundaryPairs f (m + 1)))
        (pullback.lift c (π₁ ≫ x') (by simpa using hc.symm))
      refine ⟨A₂, π₂ ≫ π₁, inferInstance,
        z ≫ (CochainComplex.mappingCone.inl (CochainComplex.kFlatResolution.attachingMap f
          fun j => p (CochainComplex.kFlatResolution.boundaryPairs f j))).v (m + 1) m
            (by omega), ?_⟩
      have hsnd : z ≫ p (CochainComplex.kFlatResolution.boundaryPairs f (m + 1)) ≫
          pullback.snd _ _ = π₂ ≫ π₁ ≫ x' := by
        rw [← Category.assoc, ← hz]
        simp
      rw [Category.assoc z, CochainComplex.mappingCone.inl_v_desc_f]
      simp only [CochainComplex.HomComplex.Cochain.mk_v]
      rw [reassoc_of% hsnd]
      simp [x']
    exact key
  refine ⟨CochainComplex.kFlatResolution E p K, CochainComplex.kFlatResolution.π E p K,
    ?_, ?_, ?_, inferInstance⟩
  · intro i hi
    have hc := isColimitOfPreserves (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
      (colimit.isColimit (CochainComplex.kFlatResolution.sequence E p K))
    rw [IsZero.iff_id_eq_zero]
    exact hc.hom_ext fun k => (hstage k i hi).eq_of_src _ _
  · intro i
    exact ⟨inferInstance, inferInstance⟩
  · intro i
    have hfac := congrArg (fun g => g.f i) (CochainComplex.kFlatResolution.ι_π E p K 1)
    have h1 := hepi i
    simp only [HomologicalComplex.comp_f] at hfac
    rw [← hfac] at h1
    exact epi_of_epi ((colimit.ι (CochainComplex.kFlatResolution.sequence E p K) 1).f i) _
