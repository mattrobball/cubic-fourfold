module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Other.AlgebraicGeometry.ComplexPoint.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A dominant morphism of smooth projective complex varieties of equal dimension `k` and function
field degree `e` has a complex point `y` of the target whose fibre on complex points has exactly
`e` elements. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_cardinality"]
theorem exists_fiber_cardinality_of_generic_degree
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) [IsDominant g.left] (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e) :
    ∃ y : ComplexPoint B,
      Nat.card {x : ComplexPoint A // Point.map g x = y} = e := by
  let : Algebra B.left.functionField A.left.functionField := (Scheme.Hom.functionFieldMap g.left).hom.toAlgebra
  have hAlg : (g.left.functionFieldAlgHom ℂ).toRingHom = (Scheme.Hom.functionFieldMap g.left).hom := by
    ext x
    exact g.left.functionFieldAlgHom_apply ℂ x
  have hdegree : Module.Finite B.left.functionField A.left.functionField ∧
      Module.finrank B.left.functionField A.left.functionField = e := by
    unfold finiteFunctionFieldExtensionAlongMorphism at he
    rw [hAlg] at he
    split at he
    · rename_i hfin
      exact ⟨hfin, Option.some.inj he⟩
    · contradiction
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth k B.hom
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : IsProper (g.left ≫ B.hom) := by rw [Over.w g]; infer_instance
  have : IsProper g.left := IsProper.of_comp g.left B.hom
  have := hdegree.1
  let pullbackToStalk (x : A.left) (hx : g.left x = genericPoint B.left) :
      B.left.functionField ⟶ A.left.presheaf.stalk x :=
    B.left.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ g.left.stalkMap x
  have hstalk (x : A.left) (hx : g.left x = genericPoint B.left) :
      pullbackToStalk x hx ≫
        A.left.presheaf.stalkSpecializes ((genericPoint_spec A.left).specializes trivial) =
          (Scheme.Hom.functionFieldMap g.left) := by
    apply (g.left.eq_functionFieldMap_iff _).mpr
    simp only [pullbackToStalk, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  -- A stalk over the generic point embeds in the finite function field extension, so it is a
  -- domain integral over a field. Its spectrum consists of just the closed point.
  have hgeneric (x : A.left) (hx : g.left x = genericPoint B.left) :
      x = genericPoint A.left := by
    have hsp : genericPoint A.left ⤳ x := (genericPoint_spec A.left).specializes trivial
    let ψ := pullbackToStalk x hx
    have hψ : ψ ≫ A.left.presheaf.stalkSpecializes hsp = (Scheme.Hom.functionFieldMap g.left) := hstalk x hx
    let : Algebra B.left.functionField (A.left.presheaf.stalk x) := ψ.hom.toAlgebra
    let j : A.left.presheaf.stalk x →ₐ[B.left.functionField] A.left.functionField :=
      { toRingHom := (A.left.presheaf.stalkSpecializes hsp).hom
        commutes' := fun t ↦
          congrArg (fun (m : B.left.functionField ⟶ A.left.functionField) ↦ m.hom t) hψ }
    have : Algebra.IsIntegral B.left.functionField (A.left.presheaf.stalk x) :=
      Algebra.IsIntegral.of_injective j
        (IsFractionRing.injective (A.left.presheaf.stalk x) A.left.functionField)
    have hfield : IsField (A.left.presheaf.stalk x) :=
      isField_of_isIntegral_of_isField' (Field.toIsField B.left.functionField)
    let := hfield.toField
    have hmem : genericPoint A.left ∈ Set.range (A.left.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hsp
    obtain ⟨t, ht⟩ := hmem
    rw [← ht, Subsingleton.elim (α := PrimeSpectrum (A.left.presheaf.stalk x)) t
        (IsLocalRing.closedPoint (A.left.presheaf.stalk x)), Scheme.fromSpecStalk_closedPoint]
  have hgenEtale : genericPoint A.left ∉ g.left.nonEtaleLocus := by
    have : CharZero B.left.functionField :=
      charZero_of_injective_algebraMap (algebraMap ℂ B.left.functionField).injective
    rw [g.left.mem_nonEtaleLocus_iff_stalkMap, not_not]
    constructor
    · refine RingHom.Flat.of_isField ?_ _
      rw [g.left.genericPoint_eq_of_isDominant]
      exact Field.toIsField B.left.functionField
    · let δ := B.left.presheaf.stalkSpecializes
        (specializes_of_eq g.left.genericPoint_eq_of_isDominant)
      refine RingHom.FormallyUnramified.of_comp (f := δ.hom) ?_
      change (pullbackToStalk (genericPoint A.left) g.left.genericPoint_eq_of_isDominant).hom.FormallyUnramified
      have hgen : pullbackToStalk (genericPoint A.left) g.left.genericPoint_eq_of_isDominant =
          (Scheme.Hom.functionFieldMap g.left) := by
        simpa only [TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id] using
          hstalk (genericPoint A.left) g.left.genericPoint_eq_of_isDominant
      rw [hgen]
      exact Algebra.FormallyUnramified.of_isSeparable _ _
  -- Properness lets us remove the image of the non-étale locus from the target.
  let U : B.left.Opens :=
    ⟨(g.left '' g.left.nonEtaleLocus)ᶜ,
      (g.left.isClosedMap _ g.left.isClosed_nonEtaleLocus).isOpen_compl⟩
  have hU : genericPoint B.left ∈ U := by
    rintro ⟨x, hx, hfx⟩
    exact hgenEtale (hgeneric x hfx ▸ hx)
  have hetale : Etale (g.left ∣_ U) :=
    (g.left.etale_morphismRestrict_iff U).mpr <|
      Set.disjoint_left.mpr fun x hx hbad ↦ hx ⟨x, hbad, rfl⟩
  have hfinite : IsFinite (g.left ∣_ U) := IsFinite.of_isProper_of_locallyQuasiFinite _
  -- Restriction to nonempty opens identifies the function fields and their pullback maps.
  have hrank (u : U.toScheme) : (g.left ∣_ U).finrank u = e := by
    let V := g.left ⁻¹ᵁ U
    let f := g.left ∣_ U
    have : Nonempty U.toScheme := ⟨⟨genericPoint B.left, hU⟩⟩
    have : Nonempty V.toScheme :=
      ⟨⟨genericPoint A.left, by simpa [V, g.left.genericPoint_eq_of_isDominant] using hU⟩⟩
    have : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsDominant (f ≫ U.ι) := by
      dsimp [f]
      rw [morphismRestrict_ι]
      infer_instance
    have : IsDominant f := IsDominant.of_comp_of_isOpenImmersion f U.ι
    have : IsFinite f := hfinite
    have : Flat f := by change Flat (g.left ∣_ U); infer_instance
    let : Algebra U.toScheme.functionField V.toScheme.functionField :=
      (Scheme.Hom.functionFieldMap f).hom.toAlgebra
    let i := (asIso (Scheme.Hom.functionFieldMap U.ι)).commRingCatIsoToRingEquiv
    let j := (asIso (Scheme.Hom.functionFieldMap V.ι)).commRingCatIsoToRingEquiv
    have hmaps : Scheme.Hom.functionFieldMap U.ι ≫ (Scheme.Hom.functionFieldMap f) =
        (Scheme.Hom.functionFieldMap g.left) ≫ (Scheme.Hom.functionFieldMap V.ι) := by
      simp only [← Scheme.Hom.functionFieldMap_comp]
      congr 1
      exact morphismRestrict_ι _ _
    have hcompare : Module.finrank B.left.functionField A.left.functionField =
        Module.finrank U.toScheme.functionField V.toScheme.functionField :=
      Algebra.finrank_eq_of_equiv_equiv i j (by
        ext x
        exact congrArg (fun (m : B.left.functionField ⟶ V.toScheme.functionField) ↦ m.hom x) hmaps)
    calc
      f.finrank u = Module.finrank (Scheme.Hom.functionFieldMap f).hom.fieldRange V.toScheme.functionField :=
        f.finrank_eq_finrank_fieldRange_functionFieldMap u
      _ = Module.finrank U.toScheme.functionField V.toScheme.functionField :=
        (Algebra.finrank_eq_of_equiv_equiv (Scheme.Hom.functionFieldMap f).hom.rangeRestrictFieldEquiv
          (.refl _) (by ext; rfl)).symm
      _ = e := hcompare.symm.trans hdegree.2
  let b : U.toScheme ⟶ Spec (CommRingCat.of ℂ) := U.ι ≫ B.hom
  have : Smooth b := by dsimp [b]; infer_instance
  have hsections := b.denseRange_rationalSections
  have hmem : (Set.univ : Set U.toScheme).Nonempty := ⟨⟨genericPoint B.left, hU⟩, trivial⟩
  obtain ⟨z, -⟩ := hsections.exists_mem_open isOpen_univ hmem
  let y : ComplexPoint B :=
    Over.homMk (z.val ≫ U.ι) (by simpa [b, Category.assoc] using z.property)
  let p := pullback.snd (g.left ∣_ U) z.val
  have hsquare := IsPullback.of_hasPullback (g.left ∣_ U) z.val
  have hfiber : IsPullback
      (pullback.fst (g.left ∣_ U) z.val ≫ (g.left ⁻¹ᵁ U).ι) p g.left y.left :=
    hsquare.paste_horiz (isPullback_morphismRestrict g.left U).flip
  have : IsFinite p := MorphismProperty.of_isPullback hsquare hfinite
  have : Etale p := MorphismProperty.of_isPullback hsquare hetale
  have hp : p.finrank (default : Spec (CommRingCat.of ℂ)) = e :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hsquare _).trans (hrank _)
  -- A finite extension used to split the étale fiber is trivial over the algebraically closed base.
  have hsectionsCard : Nat.card (ComplexPoint (Over.mk p)) = e := by
    obtain ⟨L, _, _, _, _, -, hL⟩ := p.exists_natCard_hom_eq_finrank_of_isFinite_of_etale default
    have hiso : IsIso (Spec.algebraMap ℂ L) := by
      let h := RingEquiv.ofBijective (algebraMap ℂ L)
        IsAlgClosed.algebraMap_bijective_of_isIntegral
      change IsIso (Spec.map h.toCommRingCatIso.hom)
      infer_instance
    let q : Over.mk (Spec.algebraMap ℂ L) ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.isoMk (asIso (Spec.algebraMap ℂ L)) (by simp)
    exact (Nat.card_congr (Iso.homCongr q.symm (Iso.refl _))).trans (hL.trans hp)
  let i := pullback.fst (g.left ∣_ U) z.val ≫ (g.left ⁻¹ᵁ U).ι
  let fiberEquiv : {x : ComplexPoint A // Point.map g x = y} ≃ ComplexPoint (Over.mk p) :=
    { toFun := fun x ↦ by
        have hx : x.val.left ≫ g.left = y.left :=
          congrArg (fun a : ComplexPoint B ↦ a.left) x.property
        have hx' : x.val.left ≫ g.left = 𝟙 _ ≫ y.left := by simpa using hx
        exact Over.homMk (hfiber.lift x.val.left (𝟙 _) hx') (hfiber.lift_snd _ _ _)
      invFun := fun x ↦ by
        have hxp : x.left ≫ p = 𝟙 _ := Over.w x
        have hxy : (x.left ≫ i) ≫ g.left = y.left := by
          rw [Category.assoc, hfiber.w, ← Category.assoc, hxp, Category.id_comp]
        refine ⟨Over.homMk (x.left ≫ i) ?_, ?_⟩
        · rw [show A.hom = g.left ≫ B.hom from (Over.w g).symm, ← Category.assoc, hxy]
          exact Over.w y
        · apply Over.OverMorphism.ext
          exact hxy
      left_inv := by
        intro x
        apply Subtype.ext
        apply Over.OverMorphism.ext
        exact hfiber.lift_fst _ _ _
      right_inv := by
        intro x
        apply Over.OverMorphism.ext
        apply hfiber.hom_ext
        · exact hfiber.lift_fst _ _ _
        · exact (hfiber.lift_snd _ _ _).trans (Over.w x).symm }
  exact ⟨y, (Nat.card_congr fiberEquiv).trans hsectionsCard⟩

end HodgeAtoms
