module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
public import Hironaka.Scheme.BlowUp.AffineAlgebra
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# The affine charts of a normalized blow-up

Let `f : X' ⟶ X` be the normalized blow-up of the ideal sheaf `I`, `U` an affine open of `X` and
`m` a function in `I(U)`. The points of `X'` over `U` at which the pullback of `m` generates the
pulled back ideal form an affine open of `X'`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The points over `U` at which the pullback of `m` divides the pullbacks of all functions in
`I(U)`. For `m ∈ I(U)` these are the points at which the pullback of `m` generates the pulled back
ideal. -/
def generatorLocus {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X) (U : X.affineOpens)
    (m : Γ(X, U.1)) : Set X' :=
  {x | ∃ hx : x ∈ f ⁻¹ᵁ U.1, ∀ n ∈ I.ideal U,
    X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 m) ∣
      X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 n)}

theorem mem_generatorLocus_iff {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X)
    (U : X.affineOpens) (m : Γ(X, U.1)) (x : X') :
    x ∈ generatorLocus I f U m ↔ ∃ hx : x ∈ f ⁻¹ᵁ U.1, ∀ n ∈ I.ideal U,
      X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 m) ∣
        X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 n) := by
  rw [generatorLocus]
  rfl

private theorem specMap_fromSpec_appLE {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {A : CommRingCat.{u}} (φ : Γ(X, U) ⟶ A) (V : (Spec A).Opens)
    (e : V ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U) (n : Γ(X, U)) :
    (Spec.map φ ≫ hU.fromSpec).appLE U V e n =
      (Spec A).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso A).inv (φ n)) := by
  have e' : V ≤ Spec.map φ ⁻¹ᵁ hU.fromSpec ⁻¹ᵁ U := e
  have h : (Spec.map φ ≫ hU.fromSpec).appLE U V e =
      φ ≫ (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op := calc
    _ = hU.fromSpec.app U ≫ (Spec.map φ).appLE (hU.fromSpec ⁻¹ᵁ U) V e' :=
      Scheme.Hom.comp_appLE _ _ _ _ _
    _ = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map
          (eqToHom hU.fromSpec_preimage_self).op ≫
          (Spec.map φ).appLE (hU.fromSpec ⁻¹ᵁ U) V e' := by
      rw [hU.fromSpec_app_self, Category.assoc]
    _ = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map φ).appLE ⊤ V le_top :=
      congrArg ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ ·) ((Spec.map φ).map_appLE e' _)
    _ = (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec.map φ).appTop ≫
          (Spec A).presheaf.map (homOfLE le_top).op := rfl
    _ = _ := by rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [h, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]

section BlowUp

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)

private theorem chart_opensRange_le (m : I.ideal U) :
    (Scheme.IdealSheafData.blowUp.chart I U m).opensRange ≤ I.blowUpπ ⁻¹ᵁ U.1 := by
  rw [← Scheme.IdealSheafData.blowUp.iSup_opensRange_chart I U]
  exact le_iSup (fun a => (Scheme.IdealSheafData.blowUp.chart I U a).opensRange) m

/-- On the chart of `m` the pullback of a function of the ideal is the function given by the chart
ring. -/
private theorem chart_app_π (m : I.ideal U) (n : Γ(X, U.1)) :
    (Scheme.IdealSheafData.blowUp.chart I U m).app
        (Scheme.IdealSheafData.blowUp.chart I U m).opensRange
        (I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) n) =
      (Spec (.of (affineBlowUpAlgebra (I.ideal U) m))).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (.of (affineBlowUpAlgebra (I.ideal U) m))).inv
          (algebraMap Γ(X, U.1) (affineBlowUpAlgebra (I.ideal U) m) n)) := by
  let j := Scheme.IdealSheafData.blowUp.chart I U m
  let φ : Γ(X, U.1) ⟶ .of (affineBlowUpAlgebra (I.ideal U) m) :=
    CommRingCat.ofHom (algebraMap Γ(X, U.1) (affineBlowUpAlgebra (I.ideal U) m))
  have hU : IsAffineOpen U.1 := U.2
  have hj : j ≫ I.blowUpπ = Spec.map φ ≫ hU.fromSpec :=
    (Scheme.IdealSheafData.blowUp.chart_π I U m).trans
      (congrArg (Spec.map φ ≫ ·) hU.isoSpec_inv_ι)
  have hle : j ⁻¹ᵁ j.opensRange ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U.1 := by
    rw [← hj]
    exact j.preimage_mono (chart_opensRange_le I U m)
  have hcongr : ∀ {a b : Spec (.of (affineBlowUpAlgebra (I.ideal U) m)) ⟶ X} (_ : a = b)
      (h₁ : j ⁻¹ᵁ j.opensRange ≤ a ⁻¹ᵁ U.1) (h₂ : j ⁻¹ᵁ j.opensRange ≤ b ⁻¹ᵁ U.1),
      a.appLE U.1 _ h₁ = b.appLE U.1 _ h₂ := by
    intro a b hab h₁ h₂
    subst hab
    rfl
  have h1 : I.blowUpπ.appLE U.1 j.opensRange (chart_opensRange_le I U m) ≫ j.app j.opensRange =
      (Spec.map φ ≫ hU.fromSpec).appLE U.1 _ hle := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact hcongr hj _ _
  have h2 := ConcreteCategory.congr_hom h1 n
  rw [ConcreteCategory.comp_apply, specMap_fromSpec_appLE hU φ _ hle n] at h2
  exact h2

/-- On the chart of `m` the pullback of every function `n` of the ideal is a multiple of the
pullback of `m`, and the quotient is invertible exactly on the chart of `n`. -/
private theorem exists_chart_ratio (m n : I.ideal U) :
    ∃ s : Γ(I.blowUp, (Scheme.IdealSheafData.blowUp.chart I U m).opensRange),
      I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) n =
        s * I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) m ∧
      I.blowUp.basicOpen s = (Scheme.IdealSheafData.blowUp.chart I U m).opensRange ⊓
        (Scheme.IdealSheafData.blowUp.chart I U n).opensRange := by
  let j := Scheme.IdealSheafData.blowUp.chart I U m
  let A := affineBlowUpAlgebra (I.ideal U) m
  have hiso : IsIso (j.app j.opensRange) := j.isIso_app j.opensRange le_rfl
  have hbij : Function.Bijective (j.app j.opensRange) := ConcreteCategory.bijective_of_isIso _
  obtain ⟨s, hs⟩ := hbij.2 ((Spec (.of A)).presheaf.map (homOfLE le_top).op
    ((Scheme.ΓSpecIso (.of A)).inv (affineBlowUpAlgebra.ratio (I.ideal U) m n)))
  refine ⟨s, hbij.1 ?_, ?_⟩
  · rw [map_mul, chart_app_π, chart_app_π, hs, ← map_mul, ← map_mul,
      algebraMap_eq_mul_ratio (I := I.ideal U) (b := m) (a := n), mul_comm]
  · have h2 : j ⁻¹ᵁ (Scheme.IdealSheafData.blowUp.chart I U n).opensRange =
        PrimeSpectrum.basicOpen (affineBlowUpAlgebra.ratio (I.ideal U) m n) :=
      Scheme.IdealSheafData.blowUp.chart_preimage_chart I U m n
    have h1 : j ⁻¹ᵁ I.blowUp.basicOpen s =
        j ⁻¹ᵁ (Scheme.IdealSheafData.blowUp.chart I U n).opensRange := by
      rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_res, basicOpen_eq_of_affine, h2]
      ext z
      constructor
      · intro hz
        exact hz.2
      · intro hz
        exact ⟨⟨z, rfl⟩, hz⟩
    ext y
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := I.blowUp.basicOpen_le s hy
      exact ⟨⟨z, rfl⟩, h1.le hy⟩
    · rintro ⟨⟨z, rfl⟩, hy⟩
      exact h1.ge hy

/-- The chart ring maps onto the functions on the chart of `m`, compatibly with the functions on
`U`. -/
private theorem exists_chart_ringHom (m : I.ideal U) :
    ∃ κ : affineBlowUpAlgebra (I.ideal U) m →+*
        Γ(I.blowUp, (Scheme.IdealSheafData.blowUp.chart I U m).opensRange),
      Function.Surjective κ ∧ ∀ a, κ (algebraMap Γ(X, U.1) _ a) =
        I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) a := by
  let j := Scheme.IdealSheafData.blowUp.chart I U m
  let A := affineBlowUpAlgebra (I.ideal U) m
  have hiso : IsIso (j.app j.opensRange) := j.isIso_app j.opensRange le_rfl
  let ε := (asIso (j.app j.opensRange)).commRingCatIsoToRingEquiv
  have hε : ∀ s, ε s = j.app j.opensRange s := fun _ => rfl
  have hV : j ⁻¹ᵁ j.opensRange = ⊤ := top_le_iff.mp fun w _ => ⟨w, rfl⟩
  have hmap : IsIso ((Spec (.of A)).presheaf.map
      (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)).op) := by
    have : IsIso (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)) := ⟨homOfLE hV.ge, rfl, rfl⟩
    infer_instance
  let ρ : CommRingCat.of A ⟶ Γ(Spec (.of A), j ⁻¹ᵁ j.opensRange) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).presheaf.map (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)).op
  have hρ : IsIso ρ := IsIso.comp_isIso
  refine ⟨ε.symm.toRingHom.comp ρ.hom,
    ε.symm.surjective.comp (ConcreteCategory.bijective_of_isIso ρ).2, fun a => ?_⟩
  change ε.symm (ρ (algebraMap Γ(X, U.1) A a)) = _
  rw [RingEquiv.symm_apply_eq, hε, chart_app_π]
  rfl

/-- The pullback of `m` is nonzero on the chart of `m` unless the chart is empty. -/
private theorem chart_app_ne_zero (m : I.ideal U)
    (hne : ((Scheme.IdealSheafData.blowUp.chart I U m).opensRange : Set I.blowUp).Nonempty) :
    I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) m ≠ 0 := by
  let j := Scheme.IdealSheafData.blowUp.chart I U m
  let A := affineBlowUpAlgebra (I.ideal U) m
  intro h0
  obtain ⟨_, z, rfl⟩ := hne
  have h1 := chart_app_π I U m m
  rw [h0, map_zero] at h1
  have h2 : (algebraMap Γ(X, U.1) A m) = 0 := by
    have hV : j ⁻¹ᵁ j.opensRange = ⊤ := top_le_iff.mp fun w _ => ⟨w, rfl⟩
    have hmap : IsIso ((Spec (.of A)).presheaf.map
        (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)).op) := by
      have : IsIso (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)) :=
        ⟨homOfLE hV.ge, rfl, rfl⟩
      infer_instance
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1
    apply (ConcreteCategory.bijective_of_isIso ((Spec (.of A)).presheaf.map
        (homOfLE (le_top : j ⁻¹ᵁ j.opensRange ≤ ⊤)).op)).1
    rw [map_zero, map_zero]
    exact h1.symm
  have h3 := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := I.ideal U) (a := (m : Γ(X, U.1)))
  rw [show algebraMap Γ(X, U.1) (affineBlowUpAlgebra (I.ideal U) m) m = 0 from h2] at h3
  have hsub : Subsingleton A := subsingleton_of_zero_eq_one
    ((mem_nonZeroDivisors_iff.mp h3).1 1 (by rw [zero_mul])).symm
  let z' : PrimeSpectrum A := z
  exact z'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by rw [show (1 : A) = 0 from Subsingleton.elim _ _]; exact z'.asIdeal.zero_mem))

end BlowUp

/-- The charts of a normalized blow-up over an affine open. -/
private theorem IsNormalizedBlowUp.exists_charts {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens) :
    ∃ (D : I.ideal U → X'.Opens) (hD : ∀ m, D m ≤ f ⁻¹ᵁ U.1),
      (∀ m, IsAffineOpen (D m)) ∧ (∀ x ∈ f ⁻¹ᵁ U.1, ∃ m, x ∈ D m) ∧
      (∀ m, (D m : Set X').Nonempty → f.appLE U.1 (D m) (hD m) m ≠ 0) ∧
      (∀ m n : I.ideal U, ∃ s : Γ(X', D m), f.appLE U.1 (D m) (hD m) n = s * f.appLE U.1 (D m) (hD m) m ∧
        X'.basicOpen s = D m ⊓ D n) ∧
      ∀ m : I.ideal U, ∃ κ : affineBlowUpAlgebra (I.ideal U) m →+* Γ(X', D m), κ.IsIntegral ∧
        ∀ a, κ (algebraMap Γ(X, U.1) _ a) = f.appLE U.1 (D m) (hD m) a := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, -, ν, hν, hbir, rfl⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hdom := hbir.isDominant
  let O : I.ideal U → I.blowUp.Opens := fun m =>
    (Scheme.IdealSheafData.blowUp.chart I U m).opensRange
  have hD : ∀ m, ν ⁻¹ᵁ O m ≤ (ν ≫ I.blowUpπ) ⁻¹ᵁ U.1 := fun m =>
    ν.preimage_mono (chart_opensRange_le I U m)
  have happ : ∀ (m : I.ideal U) (n : Γ(X, U.1)), (ν ≫ I.blowUpπ).appLE U.1 (ν ⁻¹ᵁ O m) (hD m) n =
      ν.app (O m) (I.blowUpπ.appLE U.1 _ (chart_opensRange_le I U m) n) := by
    intro m n
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  refine ⟨fun m => ν ⁻¹ᵁ O m, hD, fun m => (isAffineOpen_opensRange _).preimage ν, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : ν x ∈ I.blowUpπ ⁻¹ᵁ U.1 := hx
    rw [← Scheme.IdealSheafData.blowUp.iSup_opensRange_chart I U] at h1
    obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
    exact ⟨m, hm⟩
  · intro m hne h0
    rw [happ, Scheme.Hom.app_eq_appLE] at h0
    have : Nonempty (ν ⁻¹ᵁ O m) := hne.to_subtype
    have hinj := Scheme.Hom.appLE_injective_of_isDominant ν (O m) (ν ⁻¹ᵁ O m) le_rfl
    obtain ⟨x, hx⟩ := hne
    exact chart_app_ne_zero I U m ⟨ν x, hx⟩ (hinj (h0.trans (map_zero _).symm))
  · intro m n
    obtain ⟨s, hs, hsO⟩ := exists_chart_ratio I U m n
    refine ⟨ν.app (O m) s, ?_, ?_⟩
    · rw [happ, happ, hs, map_mul]
    · rw [← Scheme.preimage_basicOpen, hsO]
      rfl
  · intro m
    obtain ⟨κ, hκ, hκa⟩ := exists_chart_ringHom I U m
    refine ⟨(ν.app (O m)).hom.comp κ,
      (RingHom.isIntegral_of_surjective κ hκ).trans _ _
        (ν.isIntegral_app (O m) (isAffineOpen_opensRange _)), fun a => ?_⟩
    rw [happ, ← hκa]
    rfl

private theorem germ_appLE {X X' : Scheme.{u}} (f : X' ⟶ X) {U : X.Opens} {D : X'.Opens}
    (hD : D ≤ f ⁻¹ᵁ U) (x : X') (hx : x ∈ D) (n : Γ(X, U)) :
    X'.presheaf.germ D x hx (f.appLE U D hD n) =
      X'.presheaf.germ (f ⁻¹ᵁ U) x (hD hx) (f.app U n) := by
  rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
  exact X'.presheaf.germ_res_apply (homOfLE hD) x hx _

/-- The charts of a normalized blow-up are the generator loci. -/
private theorem IsNormalizedBlowUp.exists_charts_eq {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens) :
    ∃ (D : I.ideal U → X'.Opens) (hD : ∀ m, D m ≤ f ⁻¹ᵁ U.1),
      (∀ m, (D m : Set X') = generatorLocus I f U m) ∧
      (∀ m, IsAffineOpen (D m)) ∧ (∀ x ∈ f ⁻¹ᵁ U.1, ∃ m, x ∈ D m) ∧
      (∀ m, (D m : Set X').Nonempty → f.appLE U.1 (D m) (hD m) m ≠ 0) ∧
      (∀ m n : I.ideal U, ∃ s : Γ(X', D m), f.appLE U.1 (D m) (hD m) n = s * f.appLE U.1 (D m) (hD m) m ∧
        X'.basicOpen s = D m ⊓ D n) ∧
      ∀ m : I.ideal U, ∃ κ : affineBlowUpAlgebra (I.ideal U) m →+* Γ(X', D m), κ.IsIntegral ∧
        ∀ a, κ (algebraMap Γ(X, U.1) _ a) = f.appLE U.1 (D m) (hD m) a := by
  obtain ⟨D, hD, haff, hcov, hne, hratio, hκ⟩ := hf.exists_charts U
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  refine ⟨D, hD, fun m => ?_, haff, hcov, hne, hratio, hκ⟩
  ext x
  rw [mem_generatorLocus_iff]
  constructor
  · intro hx
    refine ⟨hD m hx, fun n hn => ?_⟩
    obtain ⟨s, hs, -⟩ := hratio m ⟨n, hn⟩
    rw [← germ_appLE f (hD m) x hx, ← germ_appLE f (hD m) x hx, hs, map_mul]
    exact Dvd.intro_left _ rfl
  · rintro ⟨hx, h⟩
    obtain ⟨n, hn⟩ := hcov x hx
    obtain ⟨s, hs, hsD⟩ := hratio n m
    obtain ⟨t, ht⟩ := h n n.2
    rw [← germ_appLE f (hD n) x hn, ← germ_appLE f (hD n) x hn, hs, map_mul, mul_assoc,
      mul_comm (X'.presheaf.germ (D n) x hn (f.appLE U.1 (D n) (hD n) n)) t, ← mul_assoc] at ht
    have h0 : X'.presheaf.germ (D n) x hn (f.appLE U.1 (D n) (hD n) n) ≠ 0 := by
      intro h1
      exact hne n ⟨x, hn⟩ (germ_injective_of_isIntegral X' x hn (h1.trans (map_zero _).symm))
    have h2 : X'.presheaf.germ (D n) x hn s * t = 1 :=
      mul_right_cancel₀ h0 (by rw [one_mul]; exact ht.symm)
    have h3 : x ∈ X'.basicOpen s :=
      (X'.mem_basicOpen s x hn).mpr (IsUnit.of_mul_eq_one _ h2)
    rw [hsD] at h3
    exact h3.2

/-- The generator locus of a function of the ideal is an affine open. -/
theorem IsNormalizedBlowUp.exists_isAffineOpen_generatorLocus {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {m : Γ(X, U.1)} (hm : m ∈ I.ideal U) :
    ∃ O : X'.Opens, IsAffineOpen O ∧ (O : Set X') = generatorLocus I f U m := by
  obtain ⟨D, -, hDeq, haff, -⟩ := hf.exists_charts_eq U
  exact ⟨D ⟨m, hm⟩, haff _, hDeq _⟩

/-- On a nonempty generator locus of `m` the pullback of `m` is not zero. -/
theorem IsNormalizedBlowUp.appLE_ne_zero {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {m : Γ(X, U.1)} (hm : m ∈ I.ideal U) {O : X'.Opens}
    (hO : (O : Set X') ⊆ generatorLocus I f U m) (hne : (O : Set X').Nonempty)
    (hle : O ≤ f ⁻¹ᵁ U.1) : f.appLE U.1 O hle m ≠ 0 := by
  obtain ⟨D, hD, hDeq, -, -, hzero, -⟩ := hf.exists_charts_eq U
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  obtain ⟨x, hx⟩ := hne
  have hxD : x ∈ D ⟨m, hm⟩ := (hDeq ⟨m, hm⟩).ge (hO hx)
  intro h0
  have h1 := germ_appLE f hle x hx m
  rw [h0, map_zero, ← germ_appLE f (hD ⟨m, hm⟩) x hxD] at h1
  exact hzero ⟨m, hm⟩ ⟨x, hxD⟩ (germ_injective_of_isIntegral X' x hxD (h1.symm.trans (map_zero _).symm))

/-- On the generator locus of `m` the pullback of `n` is a multiple of the pullback of `m`, and the
quotient is invertible exactly on the generator locus of `n`. -/
theorem IsNormalizedBlowUp.exists_ratio {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {m n : Γ(X, U.1)} (hm : m ∈ I.ideal U) (hn : n ∈ I.ideal U) {O O' : X'.Opens}
    (hO : (O : Set X') = generatorLocus I f U m) (hO' : (O' : Set X') = generatorLocus I f U n)
    (hle : O ≤ f ⁻¹ᵁ U.1) :
    ∃ s : Γ(X', O), f.appLE U.1 O hle n = s * f.appLE U.1 O hle m ∧
      X'.basicOpen s = O ⊓ O' := by
  obtain ⟨D, hD, hDeq, -, -, -, hratio, -⟩ := hf.exists_charts_eq U
  obtain rfl : O = D ⟨m, hm⟩ := TopologicalSpace.Opens.ext (hO.trans (hDeq ⟨m, hm⟩).symm)
  obtain rfl : O' = D ⟨n, hn⟩ := TopologicalSpace.Opens.ext (hO'.trans (hDeq ⟨n, hn⟩).symm)
  exact hratio ⟨m, hm⟩ ⟨n, hn⟩

/-- The functions on the generator locus of `m` are integral over the chart ring of the blow-up at
`m`, that is, over the functions on `U` with the quotients of the functions of the ideal by `m`
adjoined. -/
theorem IsNormalizedBlowUp.exists_isIntegral_affineBlowUpAlgebra {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {m : Γ(X, U.1)} (hm : m ∈ I.ideal U) {O : X'.Opens}
    (hO : (O : Set X') = generatorLocus I f U m) (hle : O ≤ f ⁻¹ᵁ U.1) :
    ∃ κ : affineBlowUpAlgebra (I.ideal U) m →+* Γ(X', O), κ.IsIntegral ∧
      ∀ a, κ (algebraMap Γ(X, U.1) _ a) = f.appLE U.1 O hle a := by
  obtain ⟨D, hD, hDeq, -, -, -, -, hκ⟩ := hf.exists_charts_eq U
  obtain rfl : O = D ⟨m, hm⟩ := TopologicalSpace.Opens.ext (hO.trans (hDeq ⟨m, hm⟩).symm)
  exact hκ ⟨m, hm⟩

/-- The generator loci of generators of the ideal cover the preimage of the affine open. -/
theorem IsNormalizedBlowUp.exists_mem_generatorLocus {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) (U : X.affineOpens)
    {S : Set Γ(X, U.1)} (hS : Ideal.span S = I.ideal U) (x : X') (hx : x ∈ f ⁻¹ᵁ U.1) :
    ∃ m ∈ S, x ∈ generatorLocus I f U m := by
  obtain ⟨D, hD, hDeq, -, hcov, hzero, hratio, -⟩ := hf.exists_charts_eq U
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  obtain ⟨n, hn⟩ := hcov x hx
  by_contra hcon
  push Not at hcon
  let ψ : Γ(X, U.1) →+* X'.presheaf.stalk x :=
    (X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx).hom.comp (f.app U.1).hom
  have hψ : ∀ a, ψ a = X'.presheaf.germ (D n) x hn (f.appLE U.1 (D n) (hD n) a) := fun a =>
    (germ_appLE f (hD n) x hn a).symm
  have hle : Ideal.span S ≤ (IsLocalRing.maximalIdeal (X'.presheaf.stalk x) *
      Ideal.span {ψ n}).comap ψ := by
    rw [Ideal.span_le]
    intro m hm
    have hmI : m ∈ I.ideal U := hS ▸ Ideal.subset_span hm
    obtain ⟨s, hs, hsD⟩ := hratio n ⟨m, hmI⟩
    change ψ m ∈ IsLocalRing.maximalIdeal (X'.presheaf.stalk x) * Ideal.span {ψ n}
    rw [Ideal.mem_mul_span_singleton]
    refine ⟨X'.presheaf.germ (D n) x hn s, ?_, ?_⟩
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : x ∈ X'.basicOpen s := (X'.mem_basicOpen s x hn).mpr hu
      rw [hsD] at h1
      exact hcon m hm ((hDeq ⟨m, hmI⟩).le h1.2)
    · rw [hψ, hψ, ← map_mul]
      exact congrArg _ hs.symm
  have h1 := hle (hS.ge n.2)
  rw [Ideal.mem_comap, Ideal.mem_mul_span_singleton] at h1
  obtain ⟨z, hz, hzn⟩ := h1
  have hn0 : ψ n ≠ 0 := by
    rw [hψ]
    intro h2
    exact hzero n ⟨x, hn⟩ (germ_injective_of_isIntegral X' x hn (h2.trans (map_zero _).symm))
  have h2 : z = 1 := mul_right_cancel₀ hn0 (by rw [hzn, one_mul])
  rw [h2, IsLocalRing.mem_maximalIdeal] at hz
  exact hz isUnit_one

/-- The generator locus of the restriction of `m` to a smaller affine open. -/
theorem generatorLocus_restrict {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X)
    {U V : X.affineOpens} (h : V ≤ U) (m : Γ(X, U.1)) :
    generatorLocus I f V (X.presheaf.map (homOfLE h).op m) =
      generatorLocus I f U m ∩ (f ⁻¹ᵁ V.1 : X'.Opens) := by
  have hgerm : ∀ (x : X') (hx : x ∈ f ⁻¹ᵁ V.1) (n : Γ(X, U.1)),
      X'.presheaf.germ (f ⁻¹ᵁ V.1) x hx (f.app V.1 (X.presheaf.map (homOfLE h).op n)) =
        X'.presheaf.germ (f ⁻¹ᵁ U.1) x (f.preimage_mono h hx) (f.app U.1 n) := by
    intro x hx n
    rw [← germ_appLE f (f.preimage_mono h) x hx n]
    congr 1
    exact ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) n
  ext x
  rw [Set.mem_inter_iff, mem_generatorLocus_iff, mem_generatorLocus_iff]
  constructor
  · rintro ⟨hx, hdvd⟩
    refine ⟨⟨f.preimage_mono h hx, fun n hn => ?_⟩, hx⟩
    rw [← hgerm x hx, ← hgerm x hx]
    exact hdvd _ (I.map_ideal h ▸ Ideal.mem_map_of_mem _ hn)
  · rintro ⟨⟨hxU, hdvd⟩, hx⟩
    refine ⟨hx, fun n hn => ?_⟩
    let ψ : Γ(X, V.1) →+* X'.presheaf.stalk x :=
      (X'.presheaf.germ (f ⁻¹ᵁ V.1) x hx).hom.comp (f.app V.1).hom
    have hle : I.ideal V ≤ (Ideal.span {ψ (X.presheaf.map (homOfLE h).op m)}).comap ψ := by
      rw [← I.map_ideal h, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_span_singleton]
      have h1 := hdvd a ha
      rw [← hgerm x hx, ← hgerm x hx] at h1
      exact h1
    exact Ideal.mem_span_singleton.mp (hle hn)

/-- An automorphism of `X'` over an endomorphism of `X` that preserves the ideal over `U` and
multiplies `m` by a unit preserves the generator locus of `m`. -/
theorem generatorLocus_of_isIso {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X)
    (U : X.affineOpens) {m : Γ(X, U.1)} (e' : X' ⟶ X') [IsIso e'] (e : X ⟶ X)
    (hcomm : e' ≫ f = f ≫ e) (hU : U.1 ≤ e ⁻¹ᵁ U.1)
    (hI : ∀ n ∈ I.ideal U, e.appLE U.1 U.1 hU n ∈ I.ideal U) (w : Γ(X, U.1)) (hw : IsUnit w)
    (hm : e.appLE U.1 U.1 hU m = w * m) (x : X') (hx : x ∈ generatorLocus I f U m) :
    e' x ∈ generatorLocus I f U m := by
  rw [mem_generatorLocus_iff] at hx ⊢
  obtain ⟨hx, hdvd⟩ := hx
  have hle : f ⁻¹ᵁ U.1 ≤ e' ⁻¹ᵁ f ⁻¹ᵁ U.1 := by
    have h1 : f ⁻¹ᵁ U.1 ≤ (f ≫ e) ⁻¹ᵁ U.1 := f.preimage_mono hU
    rw [← hcomm] at h1
    exact h1
  have hcongr : ∀ {a b : X' ⟶ X} (_ : a = b) (h₁ : f ⁻¹ᵁ U.1 ≤ a ⁻¹ᵁ U.1)
      (h₂ : f ⁻¹ᵁ U.1 ≤ b ⁻¹ᵁ U.1), a.appLE U.1 _ h₁ = b.appLE U.1 _ h₂ := by
    intro a b hab h₁ h₂
    subst hab
    rfl
  have hstalk : ∀ n : Γ(X, U.1), e'.stalkMap x
      (X'.presheaf.germ (f ⁻¹ᵁ U.1) (e' x) (hle hx) (f.app U.1 n)) =
        X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 (e.appLE U.1 U.1 hU n)) := by
    intro n
    have h1 : f.app U.1 ≫ e'.appLE (f ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) hle =
        e.appLE U.1 U.1 hU ≫ f.app U.1 := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact hcongr hcomm _ _
    have h2 := ConcreteCategory.congr_hom h1 n
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
    refine (Scheme.Hom.germ_stalkMap_apply e' (f ⁻¹ᵁ U.1) x (hle hx) (f.app U.1 n)).trans ?_
    rw [← h2, germ_appLE e' hle x hx]
  have hinj : Function.Bijective (e'.stalkMap x) := ConcreteCategory.bijective_of_isIso _
  refine ⟨hle hx, fun n hn => ?_⟩
  obtain ⟨t, ht⟩ := hdvd _ (hI n hn)
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  obtain ⟨t', ht'⟩ := hinj.2 (X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 w') * t)
  refine ⟨t', hinj.1 ?_⟩
  rw [map_mul, hstalk, hstalk, ht', ht, hm, map_mul, map_mul]
  have h1 : X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 w') *
      X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 w) = 1 := by
    rw [← map_mul, ← map_mul, hw', map_one, map_one]
  linear_combination (-(X'.presheaf.germ (f ⁻¹ᵁ U.1) x hx (f.app U.1 m) * t)) * h1

end HodgeAtoms
