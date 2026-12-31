module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
import all HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# The positive generator of local cohomology selected by an orientation

For a real topological vector space `V` of dimension `d` with an orientation `ov`, the positive
generator of `Hᵈ(V, V ∖ {0}; ℤ) ≅ ℤ` selected by `ov`, computed through a continuous linear
equivalence `L : V ≃L[ℝ] ℝᵈ`. This is the Kronecker-dual class that Tau Ceti attaches to a local
orientation (`TauCeti.LocalOrientation.cohomologyClass`), read through `L` and transported across
the ℤ / ULift ℤ coefficient equivalence. In positive degree the local orientation is the
oriented-chart generator of `L` carrying `ov`; in degree 0 it is the point-class generator signed
by `ov`.
-/

@[expose] public section

noncomputable section

-- The finite-dimensional instance below is used only to feed a typeclass argument of
-- `Orientation.eq_or_eq_neg`; proof irrelevance makes the `letI` harmless.
set_option linter.style.haveILetI false

open CategoryTheory Module TauCeti

namespace HodgeAtoms





/-- Reversing the orientation negates the selected local orientation. -/
theorem orientedLocalOrientation_neg (V : Type) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T1Space V] (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalOrientation V d (-ov) L = -orientedLocalOrientation V d ov L := by
  cases d with
  | zero =>
    classical
    letI : FiniteDimensional ℝ V := L.symm.toLinearEquiv.finiteDimensional
    have hfin : Nat.card (Fin 0) = finrank ℝ V := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, L.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    have hp : -(positiveOrientation : Orientation ℝ V (Fin 0)) ≠ positiveOrientation :=
      (Module.Ray.ne_neg_self _).symm
    rcases Orientation.eq_or_eq_neg ov positiveOrientation hfin with h | h
    · simp [orientedLocalOrientation, h, hp]
    · have hnn := neg_neg (positiveOrientation : Orientation ℝ V (Fin 0))
      simp [orientedLocalOrientation, h, hp, hnn]
  | succ m =>
    simpa only [orientedLocalOrientation, Orientation.map_neg] using
      (OpenPartialHomeomorph.localOrientationOfOrientedChart_neg
        (L.toHomeomorph.toOpenPartialHomeomorph) (Set.mem_univ (0 : V))
        (ov.map (Fin (m + 1)) L.toLinearEquiv) finrank_euclideanSpace_fin)

/-- Chart independence of the positive local generator in positive degree: the generator
selected by an orientation `ov` of `V` does not depend on the continuous linear chart used
to read it. -/
theorem orientedLocalGenerator_chart_independent {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T1Space V] {n : ℕ} (ov : Orientation ℝ V (Fin (n + 1)))
    (L₁ L₂ : V ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    orientedLocalGenerator V (n + 1) ov L₁ = orientedLocalGenerator V (n + 1) ov L₂ := by
  -- The local orientation read through any chart `L` is the one read through `L₁`:
  -- the change-of-chart sign is cancelled by the sign with which `L` transports `ov`.
  have key : ∀ L : V ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      orientedLocalOrientation V (n + 1) ov L = orientedLocalOrientation V (n + 1) ov L₁ := by
    intro L
    simp only [orientedLocalOrientation]
    set φ := L₁.toHomeomorph.toOpenPartialHomeomorph with hφdef
    set χ := L.toHomeomorph.toOpenPartialHomeomorph with hχdef
    set h := L₁.symm.trans L with hhdef
    have hL1 : (0 : V) ∈ φ.source := Set.mem_univ 0
    have hL : (0 : V) ∈ χ.source := Set.mem_univ 0
    have hcomp : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), (χ ∘ φ.symm) y = h y := by
      intro y
      rfl
    have hderiv : HasFDerivAt (χ ∘ φ.symm) h.toContinuousLinearMap (φ 0) :=
      h.hasFDerivAt.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hcomp))
    have hdet : h.toContinuousLinearMap.det ≠ 0 :=
      (LinearEquiv.isUnit_det' h.toLinearEquiv).ne_zero
    have hsign := OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul
      (ω := ov.map _ L₁.toLinearEquiv) (hE := finrank_euclideanSpace_fin) φ χ hL1 hL hderiv hdet
    have hmapL : ov.map _ L.toLinearEquiv = (ov.map _ L₁.toLinearEquiv).map _ h.toLinearEquiv := by
      rw [← Orientation.map_trans]
      congr 1
      ext v
      simp [hhdef]
    have hcard : Nat.card (Fin (n + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_euclideanSpace_fin]
    set b := ((ov.map _ L₁.toLinearEquiv).finOrthonormalBasis (Nat.succ_pos n)
      finrank_euclideanSpace_fin).toBasis with hbdef
    have hb : b.orientation = ov.map _ L₁.toLinearEquiv :=
      Orientation.finOrthonormalBasis_orientation _ _ _
    apply Subtype.ext
    show (χ.localOrientationOfOrientedChart _ (ov.map _ L.toLinearEquiv) _).val =
      (φ.localOrientationOfOrientedChart _ (ov.map _ L₁.toLinearEquiv) _).val
    rcases ((ov.map _ L₁.toLinearEquiv).map _ h.toLinearEquiv).eq_or_eq_neg
        (ov.map _ L₁.toLinearEquiv) hcard with hm | hm
    · have hdetpos : 0 < h.toContinuousLinearMap.det := by
        have hmp := (Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos b
          h.toLinearEquiv).mp (by
          rw [Module.Basis.orientation_map, hb, hm])
        exact hmp
      rw [hmapL, hm, hsign]
      simp [hdetpos]
    · have hdetneg : h.toContinuousLinearMap.det < 0 := by
        have hmp := (Module.Basis.orientation_comp_linearEquiv_eq_neg_iff_det_neg b
          h.toLinearEquiv).mp (by
          rw [Module.Basis.orientation_map, hb, hm])
        exact hmp
      rw [hmapL, hm]
      have h2 : (χ.localOrientationOfOrientedChart hL (-(ov.map _ L₁.toLinearEquiv))
            finrank_euclideanSpace_fin).val =
          (φ.localOrientationOfOrientedChart hL1 (ov.map _ L₁.toLinearEquiv)
            finrank_euclideanSpace_fin).val := by
        rw [OpenPartialHomeomorph.localOrientationOfOrientedChart_neg,
          LocalOrientation.coe_neg, hsign]
        simp [hdetneg]
      exact h2
  have hgen : ∀ L : V ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      orientedLocalGenerator V (n + 1) ov L =
        Eq.rec (motive := fun m _ => LocalOrientation V 0 m →
          (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
            (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m)
          (fun o => (singularCohomologyPairULiftIso ℤ ℤ _ _).hom
            (o.cohomologyClass (L.toHomeomorph.toOpenPartialHomeomorph) (Set.mem_univ 0)))
          finrank_euclideanSpace_fin (orientedLocalOrientation V (n + 1) ov L) := fun L => rfl
  rw [hgen L₁, hgen L₂, key L₂]
  exact congrArg (fun f => Eq.rec (motive := fun m _ => LocalOrientation V 0 m →
        (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
          (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) m) f finrank_euclideanSpace_fin
      (orientedLocalOrientation V (n + 1) ov L₁))
    (funext fun o => congrArg _ (LocalOrientation.cohomologyClass_eq o _ _ _ _))

/-- The local orientation of a real normed space read through a continuous linear chart with
the transported orientation has the same underlying local homology class as the local
orientation selected by the original orientation. -/
theorem orientedLocalOrientation_val_eq_localOrientation {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ω : Orientation ℝ F (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    (Lchart : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (orientedLocalOrientation F (n + 1) ω Lchart).val =
      (ω.localOrientation hF).val := by
  classical
  set φ := Lchart.toHomeomorph.toOpenPartialHomeomorph with hφdef
  have hx : (0 : F) ∈ φ.source := Set.mem_univ 0
  have hφ_apply : ∀ x : F, φ x = Lchart x := fun x => rfl
  set ν : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)) :=
    ω.map (Fin (n + 1)) Lchart.toLinearEquiv with hνdef
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  set ochart := φ.localOrientationOfOrientedChart hx ν hE with horientdef
  have ho_eq : orientedLocalOrientation F (n + 1) ω Lchart = ochart := by
    rw [orientedLocalOrientation.eq_def]
  -- The chart local orientation has the same underlying class as `ω.localOrientation hF`.
  have hνmap : ν.map (Fin (n + 1)) Lchart.symm.toLinearEquiv = ω := by
    have htrans : Lchart.toLinearEquiv.trans Lchart.symm.toLinearEquiv =
        LinearEquiv.refl ℝ F := by
      ext x
      simp
    calc ν.map (Fin (n + 1)) Lchart.symm.toLinearEquiv
        = ω.map (Fin (n + 1))
            (Lchart.toLinearEquiv.trans Lchart.symm.toLinearEquiv) := by
          rw [hνdef, Orientation.map_trans]
      _ = ω := by rw [htrans]; simp
  set g : C(↥φ.source, F) :=
    (ContinuousMap.ofClass (Lchart.symm :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] F)).comp
      ((⟨fun y => y - φ 0, by fun_prop⟩ :
        C(EuclideanSpace ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin (n + 1)))).comp
        φ.sourceRestrict) with hgdef
  have hg_apply : ∀ y : ↥φ.source, g y = y.val := by
    intro y
    simp only [hgdef, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
      ContinuousMap.coe_mk, OpenPartialHomeomorph.sourceRestrict_apply, hφ_apply,
      map_zero, sub_zero]
    exact ContinuousLinearEquiv.symm_apply_apply Lchart y.val
  have hpre : (g : ↥φ.source → F) ⁻¹' {0} ⊆ {⟨0, hx⟩} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    rw [hg_apply] at hy
    exact Set.mem_singleton_iff.mpr (Subtype.ext hy)
  have hgmap : g = ⟨Subtype.val, continuous_subtypeVal⟩ := by
    ext y
    exact hg_apply y
  have hj : Topology.IsOpenEmbedding (Subtype.val : ↥φ.source → F) :=
    φ.open_source.isOpenEmbedding_subtypeVal
  have hsub : (Subtype.val : ↥φ.source → F) ⁻¹'
      {Subtype.val (⟨0, hx⟩ : ↥φ.source)} ⊆ {⟨0, hx⟩} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    exact Set.mem_singleton_iff.mpr (Subtype.ext hy)
  have hsubtype := hj.localHomologyMap_localOrientationEquiv_symm ⟨0, hx⟩ ochart hsub
  have hchart := φ.localHomologyMap_chart_localOrientationOfOrientedChart hx
    Lchart.symm ν hE hF hpre
  rw [hνmap] at hchart
  have hval : ochart.val = (ω.localOrientation hF).val := by
    have h2 := hchart
    rw [TauCeti.localHomologyMap_congr _ hgmap hpre (n + 1)] at h2
    exact hsubtype.symm.trans h2
  rw [ho_eq]
  exact hval

/-- For a real normed space of finrank `n + 1`, the positive local generator in degree
`n + 1` selected by an orientation and read through a continuous linear chart is the image
of the orientation's local cohomology class under the `ULift ℤ` / `ℤ` coefficient comparison
in degree `n + 1`. -/
theorem orientedLocalGenerator_eq_pairULiftIso_localCohomologyClass
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ω : Orientation ℝ F (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    (Lchart : F ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    orientedLocalGenerator F (n + 1) ω Lchart =
      (singularCohomologyPairULiftIso ℤ ℤ
        (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)) (n + 1)).hom
        (ω.localCohomologyClass hF) := by
  classical
  set φ := Lchart.toHomeomorph.toOpenPartialHomeomorph with hφdef
  have hx : (0 : F) ∈ φ.source := Set.mem_univ 0
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  let UCoh (k : ℕ) :=
    (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) k
  let HomK (k : ℕ) := TauCeti.localHomology (ModuleCat.of ℤ (ULift ℤ)) ({0} : Set F) k
  let C (k : ℕ) :=
    (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k
  let e := singularCohomologyPairULiftIso ℤ ℤ
    (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F))
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  let f (o : LocalOrientation F 0 (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :=
    e.hom (o.cohomologyClass φ hx)
  have hkey : ∀ (m : ℕ)
      (hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m)
      (o : LocalOrientation F 0 m),
      Eq.rec (motive := fun k _ => LocalOrientation F 0 k → C k) f hm o =
        (singularCohomologyPairULiftIso ℤ ℤ
          (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)) m).hom
          (Eq.rec (motive := fun k _ => UCoh k)
            ((Eq.rec (motive := fun k _ => LocalOrientation F 0 k) o hm.symm).cohomologyClass
              φ hx) hm) := by
    intro m hm o
    cases hm
    rfl
  have hvalcast : ∀ (m : ℕ)
      (hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m)
      (o : LocalOrientation F 0 m),
      (Eq.rec (motive := fun k _ => LocalOrientation F 0 k) o hm.symm).val =
        Eq.rec (motive := fun k _ => HomK k) o.val hm.symm := by
    intro m hm o
    cases hm
    rfl
  have hcastinv : ∀ (m : ℕ)
      (hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m)
      (α : UCoh m),
      Eq.rec (motive := fun k _ => UCoh k)
          (Eq.rec (motive := fun k _ => UCoh k) α hm.symm) hm = α := by
    intro m hm α
    cases hm
    rfl
  have htransport : ∀ (m : ℕ)
      (hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = m)
      (α : UCoh m) (z : HomK m),
      (((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularKronecker ℤ
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (Eq.rec (motive := fun k _ => UCoh k) α hm.symm))).hom
        (Eq.rec (motive := fun k _ => HomK k) z hm.symm) =
      (((TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularKronecker ℤ m)
        α).hom z := by
    intro m hm α z
    cases hm
    rfl
  have hβ : Eq.rec (motive := fun k _ => UCoh k) (ω.localCohomologyClass hF)
      hE.symm =
      (Eq.rec (motive := fun k _ => LocalOrientation F 0 k)
        (orientedLocalOrientation F (n + 1) ω Lchart) hE.symm).cohomologyClass φ hx := by
    apply (TauCeti.LocalOrientation.eq_cohomologyClass_iff _ φ hx _).mpr
    rw [hvalcast (n + 1) hE (orientedLocalOrientation F (n + 1) ω Lchart),
      orientedLocalOrientation_val_eq_localOrientation ω hF Lchart]
    exact (htransport (n + 1) hE (ω.localCohomologyClass hF)
      (ω.localOrientation hF).val).trans
      (Orientation.kronecker_localCohomologyClass ω hF)
  have hcastω : Eq.rec (motive := fun k _ => UCoh k)
      ((Eq.rec (motive := fun k _ => LocalOrientation F 0 k)
        (orientedLocalOrientation F (n + 1) ω Lchart) hE.symm).cohomologyClass φ hx) hE =
      ω.localCohomologyClass hF := by
    rw [← hβ]
    exact hcastinv (n + 1) hE (ω.localCohomologyClass hF)
  have hgen : orientedLocalGenerator F (n + 1) ω Lchart =
      Eq.rec (motive := fun k _ => LocalOrientation F 0 k → C k) f hE
        (orientedLocalOrientation F (n + 1) ω Lchart) := by
    rfl
  rw [hgen, hkey (n + 1) hE (orientedLocalOrientation F (n + 1) ω Lchart), hcastω]

end HodgeAtoms
