module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.RegularSmooth.SchemeForms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Smooth.BlowUpSmooth
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import Hironaka.Scheme.Smooth.ExceptionalDivisorSmooth
public import HodgeConjecture.Mathlib.Topology.KrullDimension
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions.smooth_open_krull_dimension.smooth_stalk_dimension_bound.standard_smooth_localization_dimension_le"]
theorem standard_smooth_localization_dimension_le
    {k S : Type u} [Field k] [CommRing S] [Algebra k S] (d : ℕ)
    (hstd : Algebra.IsStandardSmoothOfRelativeDimension d k S)
    (p : Ideal S) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) ≤ d := by
  let B : CommRingCat := CommRingCat.of S
  have hdim : ringKrullDim S = ((d : ℕ∞) : WithBot ℕ∞) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S]
    calc
      topologicalKrullDim (PrimeSpectrum S) = topologicalKrullDim (⊤ : TopologicalSpace.Opens (PrimeSpectrum B)) := by
        exact ((Homeomorph.setCongr (TopologicalSpace.Opens.coe_top (α := PrimeSpectrum S))).trans
          (Homeomorph.Set.univ (PrimeSpectrum S))).isHomeomorph.topologicalKrullDim_eq.symm
      _ = ((d : ℕ∞) : WithBot ℕ∞) :=
        field_smooth_algebra_nonempty_open_dimension k B d hstd ⊤
          ⟨⟨p, inferInstance⟩, by simp⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact p.height_le_ringKrullDim_of_isPrime.trans (le_of_eq hdim)

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions.smooth_open_krull_dimension.smooth_stalk_dimension_bound"]
theorem smooth_stalk_dimension_bound
    {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d g] (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) ≤ d := by
  obtain ⟨V, hV, hyV, hstd⟩ := g.exists_affineOpen_isStandardSmoothOfRelativeDimension d y
  let _ := g.hironaka_sectionsAlgebra V
  let _ := g.stalkAlgebra y
  let _ := Y.presheaf.algebra_section_stalk ⟨y, hyV⟩
  have := g.isScalarTower_sectionsAlgebra_stalk V hyV
  have := hV.isLocalization_stalk ⟨y, hyV⟩
  let p := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let e : Localization.AtPrime p ≃ₐ[k] Y.presheaf.stalk y :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (Y.presheaf.stalk y)).restrictScalars k
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact standard_smooth_localization_dimension_le (k := k) (S := Γ(Y, V)) d hstd p

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions.smooth_open_krull_dimension.nonempty_open_stalk_dimension_attained"]
theorem nonempty_open_stalk_dimension_attained
    {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d g] (U : Y.Opens)
    (hU : Nonempty {y : Y // y ∈ U}) :
    ∃ y : Y, y ∈ U ∧ ringKrullDim (Y.presheaf.stalk y) = d := by
  obtain ⟨y, hy⟩ := hU
  let X := U.toScheme
  let fU : X ⟶ Spec (.of k) := U.ι ≫ g
  have hOpen : SmoothOfRelativeDimension 0 U.ι := inferInstance
  have hComp : SmoothOfRelativeDimension (0 + d) fU :=
    @smoothOfRelativeDimension_comp 0 d X Y U.ι (Spec (.of k)) g hOpen hSmooth
  have hComp' : SmoothOfRelativeDimension d fU := by
    simpa [fU] using hComp
  obtain ⟨V, hV, hyV, hstandard⟩ :=
    fU.exists_affineOpen_isStandardSmoothOfRelativeDimension d ⟨y, hy⟩
  let _ := fU.hironaka_sectionsAlgebra V
  let q := hV.primeIdealOf ⟨⟨y, hy⟩, hyV⟩
  have hdimOpen : topologicalKrullDim
      (⊤ : TopologicalSpace.Opens (PrimeSpectrum (CommRingCat.of Γ(X, V)))) =
      ((d : ℕ∞) : WithBot ℕ∞) :=
    field_smooth_algebra_nonempty_open_dimension k (CommRingCat.of Γ(X, V)) d
      hstandard ⊤ ⟨q, by simp⟩
  have hdimSpec : topologicalKrullDim (PrimeSpectrum (CommRingCat.of Γ(X, V))) =
      ((d : ℕ∞) : WithBot ℕ∞) := by
    calc
      topologicalKrullDim (PrimeSpectrum (CommRingCat.of Γ(X, V))) =
          topologicalKrullDim (⊤ : TopologicalSpace.Opens
            (PrimeSpectrum (CommRingCat.of Γ(X, V)))) := by
        exact ((Homeomorph.setCongr (TopologicalSpace.Opens.coe_top
          (α := PrimeSpectrum (CommRingCat.of Γ(X, V))))).trans
          (Homeomorph.Set.univ (PrimeSpectrum (CommRingCat.of Γ(X, V))))).isHomeomorph.topologicalKrullDim_eq.symm
      _ = ((d : ℕ∞) : WithBot ℕ∞) := hdimOpen
  have hdimV : topologicalKrullDim V.toScheme = ((d : ℕ∞) : WithBot ℕ∞) := by
    calc
      topologicalKrullDim V.toScheme =
      topologicalKrullDim (PrimeSpectrum (CommRingCat.of Γ(X, V))) :=
        hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
      _ = ((d : ℕ∞) : WithBot ℕ∞) := hdimSpec
  let T := {y : Y // y ∈ U}
  let hQS : QuasiSober T := U.isOpenEmbedding'.quasiSober
  let hPreorder : Preorder T := (specializationOrder T).toPreorder
  have hdimLower : (d : WithBot ℕ∞) ≤ topologicalKrullDim T := by
    change (d : WithBot ℕ∞) ≤ topologicalKrullDim X
    calc
      (d : WithBot ℕ∞) = topologicalKrullDim V.toScheme := by exact_mod_cast hdimV.symm
      _ ≤ topologicalKrullDim X := V.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have htop : (d : WithBot ℕ∞) ≤ topologicalKrullDim T := by
    exact hdimLower
  have hkrull : d ≤ @Order.krullDim T hPreorder := by
    rw [← topologicalKrullDim_eq_krullDim T]
    exact htop
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hkrull
  let x : T := l.head
  have hcoheightLower : (d : ℕ∞) ≤ @Order.coheight T hPreorder x := by
    rw [← hl]
    exact Order.length_le_coheight_head
  have hopen := @Topology.IsOpenEmbedding.coheight_eq T Y inferInstance inferInstance
    inferInstance inferInstance hQS inferInstance x Subtype.val U.isOpenEmbedding'
  have hcoheightUpper : ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) ≤ d := by
    have hring := smooth_stalk_dimension_bound (g := g) (d := d)
      (hSmooth := hSmooth) x.1
    rw [ringKrullDim_stalk_eq_coheight x.1] at hring
    have hopen' : ((Order.coheight (x : Y) : ℕ∞) : WithBot ℕ∞) =
        ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) :=
      congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hopen
    rw [← hopen']
    exact hring
  have hcoheight : @Order.coheight T hPreorder x = d := by
    apply le_antisymm
    · exact_mod_cast hcoheightUpper
    · exact_mod_cast hcoheightLower
  refine ⟨x.1, x.2, ?_⟩
  rw [ringKrullDim_stalk_eq_coheight]
  have hopen' : ((Order.coheight (x : Y) : ℕ∞) : WithBot ℕ∞) =
      ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) :=
    congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hopen
  rw [hopen']
  exact_mod_cast hcoheight

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions.smooth_open_krull_dimension.topological_dimension_from_stalk_dimensions"]
theorem topological_dimension_from_stalk_dimensions
    {Y : Scheme.{u}} (U : Y.Opens) (d : ℕ)
    (hupper : ∀ y : Y, y ∈ U → ringKrullDim (Y.presheaf.stalk y) ≤ d)
    (hpoint : ∃ y : Y, y ∈ U ∧ ringKrullDim (Y.presheaf.stalk y) = d) :
    topologicalKrullDim {y : Y // y ∈ U} = (d : WithBot ℕ∞) := by
  let T := {y : Y // y ∈ U}
  let hQS : QuasiSober T := U.isOpenEmbedding'.quasiSober
  let hPreorder : Preorder T := (specializationOrder T).toPreorder
  have hdim : topologicalKrullDim T = ⨆ x : T,
      ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) := by
    change Order.krullDim (TopologicalSpace.IrreducibleCloseds T) = _
    calc
      _ = Order.krullDim T := topologicalKrullDim_eq_krullDim T
      _ = ⨆ x : T, ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) :=
        @Order.krullDim_eq_iSup_coheight T hPreorder
  have hcoheight : ∀ x : T,
      ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    intro x
    have hopen := @Topology.IsOpenEmbedding.coheight_eq T Y inferInstance inferInstance
      inferInstance inferInstance hQS inferInstance x Subtype.val U.isOpenEmbedding'
    have hring := hupper x.1 x.2
    rw [ringKrullDim_stalk_eq_coheight (x : Y)] at hring
    have hopen' : ((Order.coheight (x : Y) : ℕ∞) : WithBot ℕ∞) =
        ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) :=
      congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hopen
    rw [← hopen']
    exact hring
  obtain ⟨y, hy, hpoint⟩ := hpoint
  let x : T := ⟨y, hy⟩
  have hx : ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
    have hopen := @Topology.IsOpenEmbedding.coheight_eq T Y inferInstance inferInstance
      inferInstance inferInstance hQS inferInstance x Subtype.val U.isOpenEmbedding'
    have hring : ((Order.coheight y : ℕ∞) : WithBot ℕ∞) = (d : WithBot ℕ∞) := by
      rw [← ringKrullDim_stalk_eq_coheight y]
      exact hpoint
    have hopen' : ((Order.coheight y : ℕ∞) : WithBot ℕ∞) =
        ((@Order.coheight T hPreorder x : ℕ∞) : WithBot ℕ∞) :=
      congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hopen
    rw [← hopen']
    exact hring
  rw [hdim]
  apply le_antisymm
  · apply iSup_le
    intro z
    exact_mod_cast hcoheight z
  · exact le_iSup_of_le x (by simp [hx])



@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.blowup_dimensions
    {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [ConnectedSpace X] [IsGrothendieckProjective f]
    (n r : ℕ) [SmoothOfRelativeDimension n f]
    (hXdim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (Z : X.IdealSheafData) [ConnectedSpace Z.subscheme] [Nonempty Z.subscheme]
    [SmoothOfRelativeDimension (n - r) (Z.subschemeι ≫ f)]
    (hZdim : topologicalKrullDim Z.subscheme = ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    (∀ U : Z.blowUp.Opens,
      Nonempty {x : Z.blowUp // x ∈ U} →
        topologicalKrullDim {x : Z.blowUp // x ∈ U} = (n : WithBot ℕ∞)) ∧
      (∀ V : Z.exceptionalDivisor.subscheme.Opens,
        Nonempty {x : Z.exceptionalDivisor.subscheme // x ∈ V} →
          topologicalKrullDim {x : Z.exceptionalDivisor.subscheme // x ∈ V} =
            ((n - 1 : ℕ) : WithBot ℕ∞)) := by
  have _hXdim := hXdim
  have _hZdim := hZdim
  have _hr := hr
  have _hIsBlowUp : IsBlowUp Z Z.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isBlowUp Z
  have _hExceptionalPullback :
      Z.exceptionalDivisor.subscheme ≅ pullback Z.blowUpπ Z.subschemeι :=
    Z.comapIso Z.blowUpπ
  have hBlowUpSmooth : SmoothOfRelativeDimension n (Z.blowUpπ ≫ f) :=
    smoothOfRelativeDimension_blowUpπ_comp f n r Z hrn
  have hExceptionalSmooth : SmoothOfRelativeDimension (n - 1)
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ f) :=
    smoothOfRelativeDimension_exceptional f n r Z hrn
  constructor
  · intro U hU
    have : Nonempty U.toScheme := hU
    have : SmoothOfRelativeDimension n (U.ι ≫ Z.blowUpπ ≫ f) := by
      simpa using @smoothOfRelativeDimension_comp 0 n U.toScheme Z.blowUp U.ι (Spec (.of ℂ))
        (Z.blowUpπ ≫ f) inferInstance hBlowUpSmooth
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (U.ι ≫ Z.blowUpπ ≫ f)
  · intro V hV
    have : Nonempty V.toScheme := hV
    have : SmoothOfRelativeDimension (n - 1)
        (V.ι ≫ Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ f) := by
      simpa using @smoothOfRelativeDimension_comp 0 (n - 1) V.toScheme
        Z.exceptionalDivisor.subscheme V.ι (Spec (.of ℂ))
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ f) inferInstance hExceptionalSmooth
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (V.ι ≫ Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ f)
