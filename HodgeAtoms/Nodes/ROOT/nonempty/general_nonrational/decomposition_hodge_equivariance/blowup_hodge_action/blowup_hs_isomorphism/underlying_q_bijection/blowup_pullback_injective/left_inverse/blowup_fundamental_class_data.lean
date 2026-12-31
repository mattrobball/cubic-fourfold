module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Hironaka.Scheme.Snc.RelativeDimensionConstant
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Properties


public section

open CategoryTheory

namespace HodgeAtoms

/-- The analytic blowup map is a map of compact oriented manifolds of equal real
dimension and carries the rational fundamental class of the source to that of the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective.left_inverse.blowup_fundamental_class_data"]
theorem blowup_fundamental_class_data
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X) (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :
    ∃ d : ℕ,
      ∃ hBT2 : T2Space (AlgebraicGeometry.ComplexPoint B),
      ∃ hXT2 : T2Space (AlgebraicGeometry.ComplexPoint X),
      ∃ hBChart : ChartedSpace (Fin (2 * d) → ℝ) (AlgebraicGeometry.ComplexPoint B),
      ∃ hXChart : ChartedSpace (Fin (2 * d) → ℝ) (AlgebraicGeometry.ComplexPoint X),
      ∃ hBCompact : CompactSpace (AlgebraicGeometry.ComplexPoint B),
      ∃ hXCompact : CompactSpace (AlgebraicGeometry.ComplexPoint X),
        letI := hBT2
        letI := hXT2
        letI := hBChart
        letI := hXChart
        letI := hBCompact
        letI := hXCompact
        ∃ oB : TauCeti.HomologicalOrientation (AlgebraicGeometry.ComplexPoint B)
          (Fin (2 * d) → ℝ) (2 * d),
        ∃ oX : TauCeti.HomologicalOrientation (AlgebraicGeometry.ComplexPoint X)
          (Fin (2 * d) → ℝ) (2 * d),
          AlgebraicTopology.Singular.homologyMap ℚ (2 * d)
              (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ))
              (coefficientFundamentalClass ℚ (2 * d) (AlgebraicGeometry.ComplexPoint B) oB) =
            coefficientFundamentalClass ℚ (2 * d) (AlgebraicGeometry.ComplexPoint X) oX := by
  classical
  have hXnonempty : Nonempty X.left := by
    obtain ⟨x, _hx⟩ := hXconnected.nonempty
    exact ⟨x⟩
  have hXpre : PreconnectedSpace X.left := ⟨hXconnected.isPreconnected⟩
  obtain ⟨d, hXd⟩ :=
    @AlgebraicGeometry.exists_smoothOfRelativeDimension_of_preconnectedSpace
      ℂ inferInstance X.left inferInstance X.hom hXsmooth hXpre hXnonempty
  let Bl : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
    CategoryTheory.Over.mk (I.blowUpπ ≫ X.hom)
  have hBld : AlgebraicGeometry.SmoothOfRelativeDimension d Bl.hom := by
    dsimp only [Bl]
    exact @AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp_of_smooth
      ℂ inferInstance X.left inferInstance X.hom d hXd I hZsmooth
  have hBlproj : AlgebraicGeometry.IsProjective Bl.hom :=
    (@blowup_projectivity X hXprojective I).2
  have hcanon : AlgebraicGeometry.IsBlowUp I I.blowUpπ :=
    AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp I
  obtain ⟨e, he, -⟩ := AlgebraicGeometry.IsBlowUp.exists_iso hblowup hcanon
  have hhom : B.hom = e.hom ≫ Bl.hom := by
    calc
      B.hom = φ.left ≫ X.hom := φ.w.symm
      _ = (e.hom ≫ I.blowUpπ) ≫ X.hom := by rw [he]
      _ = e.hom ≫ I.blowUpπ ≫ X.hom := by rw [Category.assoc]
      _ = e.hom ≫ Bl.hom := by
        dsimp [Bl]
  have hBd : AlgebraicGeometry.SmoothOfRelativeDimension d B.hom := by
    have : AlgebraicGeometry.SmoothOfRelativeDimension d Bl.hom := hBld
    have : AlgebraicGeometry.IsOpenImmersion e.hom := inferInstance
    have : AlgebraicGeometry.Etale e.hom := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 e.hom := inferInstance
    have hsum : AlgebraicGeometry.SmoothOfRelativeDimension (0 + d) (e.hom ≫ Bl.hom) :=
      inferInstance
    rw [hhom, ← Nat.zero_add d]
    exact hsum
  have hBproj : AlgebraicGeometry.IsProjective B.hom := by
    obtain ⟨P⟩ := hBlproj.nonempty_presentation
    have : AlgebraicGeometry.IsClosedImmersion P.immersion := P.isClosedImmersion
    have : AlgebraicGeometry.IsClosedImmersion (e.hom ≫ P.immersion) := inferInstance
    refine ⟨⟨⟨P.ambientDimension, e.hom ≫ P.immersion, ?_⟩⟩⟩
    rw [Category.assoc, P.immersion_toBase, ← hhom]
  have : AlgebraicGeometry.SmoothOfRelativeDimension d X.hom := hXd
  have : AlgebraicGeometry.SmoothOfRelativeDimension d B.hom := hBd
  have : AlgebraicGeometry.IsProjective X.hom := hXprojective
  have : AlgebraicGeometry.IsProjective B.hom := hBproj
  have hXT2 : T2Space (AlgebraicGeometry.ComplexPoint X) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := X)
  have hBT2 : T2Space (AlgebraicGeometry.ComplexPoint B) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := B)
  have hXCompact : CompactSpace (AlgebraicGeometry.ComplexPoint X) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := X)
  have hBCompact : CompactSpace (AlgebraicGeometry.ComplexPoint B) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := B)
  have := hXT2
  have := hBT2
  have := hXCompact
  have := hBCompact
  obtain ⟨hXChart, oX, -⟩ :=
    complexChartTauOrientation d (AlgebraicGeometry.ComplexPoint X)
  obtain ⟨hBChart, oB, -⟩ :=
    complexChartTauOrientation d (AlgebraicGeometry.ComplexPoint B)
  let := hXChart
  let := hBChart
  have hXint : AlgebraicGeometry.IsIntegral X.left := by
    have : AlgebraicGeometry.Smooth X.hom := hXsmooth
    have : ConnectedSpace X.left :=
      { toPreconnectedSpace := hXpre, toNonempty := hXnonempty }
    have : AlgebraicGeometry.IsReduced X.left := isReduced_of_smooth X.hom
    have : IrreducibleSpace X.left := irreducibleSpace_of_smooth_connectedSpace X.hom
    exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced (X := X.left)
  have : AlgebraicGeometry.IsIntegral X.left := hXint
  have : AlgebraicGeometry.Smooth X.hom := hXsmooth
  have hNoeth : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  have hQS : QuasiSeparatedSpace X.left :=
    @AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace X.left
      hNoeth.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X.left := hQS
  have hConn : ConnectedSpace (AlgebraicGeometry.ComplexPoint X) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace X
  have : ConnectedSpace (AlgebraicGeometry.ComplexPoint X) := hConn
  have hXdim_eq : topologicalKrullDim X.left = (d : WithBot ℕ∞) := by
    have : Nonempty X.left := hXnonempty
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  have hsupp_ne : (I.support : Set X.left) ≠ Set.univ := by
    intro hsupp
    have hsurj : Function.Surjective I.subschemeι := by
      rw [← Set.range_eq_univ, I.range_subschemeι, hsupp]
    have hemb : Topology.IsEmbedding I.subschemeι :=
      I.subschemeι.isClosedEmbedding.isEmbedding
    have hZdim : topologicalKrullDim I.subscheme = topologicalKrullDim X.left :=
      (hemb.toHomeomorphOfSurjective hsurj).isHomeomorph.topologicalKrullDim_eq
    have heq : (d : WithBot ℕ∞) = (d : WithBot ℕ∞) + (r : WithBot ℕ∞) := by
      calc (d : WithBot ℕ∞) = topologicalKrullDim X.left := hXdim_eq.symm
        _ = topologicalKrullDim I.subscheme + r := hcodim
        _ = (d : WithBot ℕ∞) + r := by rw [hZdim, hXdim_eq]
    have heq' : (d : ℕ) = d + r := by
      exact_mod_cast heq
    omega
  have hcompl_nonempty : ((I.support : Set X.left)ᶜ).Nonempty :=
    Set.nonempty_compl.mpr hsupp_ne
  have hJac : JacobsonSpace X.left :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x₀, hx₀_compl, hx₀_closed⟩ :=
    nonempty_inter_closedPoints hcompl_nonempty I.support.isClosed.isOpen_compl.isLocallyClosed
  let p := (AlgebraicGeometry.pointEquivClosedPoint X.hom).symm ⟨x₀, hx₀_closed⟩
  let y : AlgebraicGeometry.ComplexPoint X := CategoryTheory.Over.homMk p.1 p.2
  have hy_und : y.underlying = x₀ := by
    change p.1 (IsLocalRing.closedPoint ℂ) = x₀
    have hp := AlgebraicGeometry.pointEquivClosedPoint_apply_coe X.hom p
    simpa [p] using hp.symm
  have hy : y.underlying ∉ I.support := by
    rw [hy_und]
    exact hx₀_compl
  let U : X.left.Opens := I.support.compl
  let V : B.left.Opens := (TopologicalSpace.Opens.map φ.left.base).obj U
  have hπ_iso : IsIso (AlgebraicGeometry.morphismRestrict I.blowUpπ U) :=
    AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have he_res_iso : IsIso (AlgebraicGeometry.morphismRestrict e.hom
      ((TopologicalSpace.Opens.map I.blowUpπ.base).obj U)) := by
    let W : I.blowUp.Opens := (TopologicalSpace.Opens.map I.blowUpπ.base).obj U
    let W' : B.left.Opens := (TopologicalSpace.Opens.map e.hom.base).obj W
    let f_res : W'.toScheme ⟶ W.toScheme := AlgebraicGeometry.morphismRestrict e.hom W
    have hrange : Set.range (W.ι ≫ e.inv) ⊆ Set.range W'.ι := by
      rintro _ ⟨w, rfl⟩
      rw [AlgebraicGeometry.Scheme.Opens.range_ι]
      change e.hom ((W.ι ≫ e.inv) w) ∈ W
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, Category.assoc, e.inv_hom_id, Category.comp_id]
      exact w.2
    let g_res : W.toScheme ⟶ W'.toScheme :=
      AlgebraicGeometry.IsOpenImmersion.lift W'.ι (W.ι ≫ e.inv) hrange
    have hg_fac : g_res ≫ W'.ι = W.ι ≫ e.inv :=
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
    have hf_fac : f_res ≫ W.ι = W'.ι ≫ e.hom :=
      AlgebraicGeometry.morphismRestrict_ι e.hom W
    refine ⟨⟨g_res, ?_, ?_⟩⟩
    · rw [← cancel_mono W'.ι, Category.assoc, hg_fac, ← Category.assoc, hf_fac,
        Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono W.ι, Category.assoc, hf_fac, ← Category.assoc, hg_fac,
        Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]
  have hφ_res_iso : IsIso (AlgebraicGeometry.morphismRestrict φ.left U) := by
    have haux : ∀ (g : B.left ⟶ X.left), g = e.hom ≫ I.blowUpπ →
        IsIso (AlgebraicGeometry.morphismRestrict g U) := by
      rintro _ rfl
      rw [AlgebraicGeometry.morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ he_res_iso hπ_iso
    exact haux φ.left he.symm
  let ψ : AlgebraicGeometry.ComplexPoint.openScheme B V ≅
      AlgebraicGeometry.ComplexPoint.openScheme X U :=
    CategoryTheory.Over.isoMk (asIso (AlgebraicGeometry.morphismRestrict φ.left U)) (by
      change AlgebraicGeometry.morphismRestrict φ.left U ≫ (U.ι ≫ X.hom) = V.ι ≫ B.hom
      rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, φ.w])
  have hsq : ψ.hom ≫ AlgebraicGeometry.ComplexPoint.openInclusion X U =
      AlgebraicGeometry.ComplexPoint.openInclusion B V ≫ φ := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact AlgebraicGeometry.morphismRestrict_ι φ.left U
  let f := AlgebraicGeometry.Point.continuousMap φ
  have hyU : y ∈ AlgebraicGeometry.Point.overOpen U := hy
  let yU : AlgebraicGeometry.ComplexPoint (AlgebraicGeometry.ComplexPoint.openScheme X U) :=
    (AlgebraicGeometry.ComplexPoint.openHomeomorph X U).symm ⟨y, hyU⟩
  let xV : AlgebraicGeometry.ComplexPoint (AlgebraicGeometry.ComplexPoint.openScheme B V) :=
    AlgebraicGeometry.Point.map ψ.inv yU
  let x : AlgebraicGeometry.ComplexPoint B :=
    AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion B V) xV
  have hxy : f x = y := by
    change AlgebraicGeometry.Point.map φ
      (AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion B V) xV) = y
    rw [← AlgebraicGeometry.Point.map_comp_apply, ← hsq, AlgebraicGeometry.Point.map_comp_apply]
    have hψ : AlgebraicGeometry.Point.map ψ.hom xV = yU := by
      dsimp [xV]
      rw [← AlgebraicGeometry.Point.map_comp_apply, ψ.inv_hom_id, AlgebraicGeometry.Point.map_id]
    rw [hψ]
    exact congrArg Subtype.val ((AlgebraicGeometry.ComplexPoint.openHomeomorph X U).apply_symm_apply ⟨y, hyU⟩)
  have hfib : f ⁻¹' {y} = {x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hzV : z ∈ AlgebraicGeometry.Point.overOpen V := by
        rw [← AlgebraicGeometry.Point.mem_overOpen_map_iff φ z U]
        change f z ∈ AlgebraicGeometry.Point.overOpen U
        rw [hz]
        exact hyU
      let zV := (AlgebraicGeometry.ComplexPoint.openHomeomorph B V).symm ⟨z, hzV⟩
      have hzV_eq : AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion B V) zV = z :=
        congrArg Subtype.val ((AlgebraicGeometry.ComplexPoint.openHomeomorph B V).apply_symm_apply ⟨z, hzV⟩)
      have hmap_eq : AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion X U)
          (AlgebraicGeometry.Point.map ψ.hom zV) =
          AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion X U) yU := by
        rw [← AlgebraicGeometry.Point.map_comp_apply, hsq, AlgebraicGeometry.Point.map_comp_apply,
          hzV_eq]
        change f z = _
        rw [hz]
        exact (congrArg Subtype.val
          ((AlgebraicGeometry.ComplexPoint.openHomeomorph X U).apply_symm_apply ⟨y, hyU⟩)).symm
      have hψ_eq : AlgebraicGeometry.Point.map ψ.hom zV = yU :=
        (AlgebraicGeometry.ComplexPoint.isOpenEmbedding_map_open X U).injective hmap_eq
      have hzV_xV : zV = xV := by
        dsimp [xV]
        rw [← hψ_eq, ← AlgebraicGeometry.Point.map_comp_apply, ψ.hom_inv_id,
          AlgebraicGeometry.Point.map_id]
      rw [← hzV_eq, hzV_xV]
    · intro hz
      rw [hz]
      exact hxy
  let s : Set (AlgebraicGeometry.ComplexPoint B) := AlgebraicGeometry.Point.overOpen V
  have hxs : x ∈ s := (AlgebraicGeometry.ComplexPoint.openHomeomorph B V xV).2
  have hs_open : IsOpen s := AlgebraicGeometry.Point.isOpen_overOpen V
  have hloc : IsLocalHomeomorphOn f s := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro z hz
    refine ⟨s, hs_open.mem_nhds hz, ?_⟩
    have hcomp : s.domRestrict f =
        (AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion X U)) ∘
          (AlgebraicGeometry.Point.isoMapHomeomorph ψ) ∘
          (AlgebraicGeometry.ComplexPoint.openHomeomorph B V).symm := by
      funext w
      change AlgebraicGeometry.Point.map φ w.1 =
        AlgebraicGeometry.Point.map (AlgebraicGeometry.ComplexPoint.openInclusion X U)
          (AlgebraicGeometry.Point.map ψ.hom
            ((AlgebraicGeometry.ComplexPoint.openHomeomorph B V).symm w))
      rw [← AlgebraicGeometry.Point.map_comp_apply, hsq, AlgebraicGeometry.Point.map_comp_apply]
      congr 1
      exact (congrArg Subtype.val
        ((AlgebraicGeometry.ComplexPoint.openHomeomorph B V).apply_symm_apply w)).symm
    rw [hcomp]
    exact (AlgebraicGeometry.ComplexPoint.isOpenEmbedding_map_open X U).comp
      ((AlgebraicGeometry.Point.isoMapHomeomorph ψ).isOpenEmbedding.comp
        (AlgebraicGeometry.ComplexPoint.openHomeomorph B V).symm.isOpenEmbedding)
  have hfib' : f ⁻¹' {f x} = {x} := by
    dsimp [f]
    rw [hxy]
    exact hfib
  have hproper : IsProperMap f := f.continuous.isProperMap
  have hdeg :
      oB.degree oX (Module.finrank_fin_fun ℝ) f = 1 ∨
        oB.degree oX (Module.finrank_fin_fun ℝ) f = -1 :=
    oB.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oX
      (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) hproper hfib' hloc hxs
  have hbridge
      (oX' : TauCeti.HomologicalOrientation (AlgebraicGeometry.ComplexPoint X)
        (Fin (2 * d) → ℝ) (2 * d))
      (himg : oB.mapFundamentalClass (Module.finrank_fin_fun ℝ) f =
        oX'.fundamentalClass (Module.finrank_fin_fun ℝ)) :
      AlgebraicTopology.Singular.homologyMap ℚ (2 * d) (TopCat.ofHom f)
          (coefficientFundamentalClass ℚ (2 * d) (AlgebraicGeometry.ComplexPoint B) oB) =
        coefficientFundamentalClass ℚ (2 * d) (AlgebraicGeometry.ComplexPoint X) oX' := by
    let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
    let coeff := (generalChainCoefficientChange.1 ρ).2.2.2.1
    have hcoeffNat {X Y : TopCat.{0}} (g : X ⟶ Y) (j : ℕ)
        (c : AlgebraicTopology.Singular.Homology ℤ X j) :
        coeff Y j (AlgebraicTopology.Singular.homologyMap ℤ j g c) =
          AlgebraicTopology.Singular.homologyMap ℚ j g (coeff X j c) :=
      (generalChainCoefficientChange.2.1 ρ).2.2.2.2.2.2.2.2.2.2.2.2.1 X Y g j c
    let n := 2 * d
    let uB := TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint B)) n
    let uX := TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint X)) n
    have hnat : AlgebraicTopology.Singular.homologyMap ℤ n (TopCat.ofHom f)
          (uB.hom (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
        uX.hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom
            (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
      have h := TauCeti.homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom f) n
      exact (ConcreteCategory.congr_hom h
        (oB.fundamentalClass (Module.finrank_fin_fun ℝ))).symm
    have hmap : AlgebraicTopology.Singular.homologyMap ℤ n (TopCat.ofHom f)
          (uB.hom (oB.fundamentalClass (Module.finrank_fin_fun ℝ))) =
        uX.hom (oX'.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
      rw [hnat, ← TauCeti.HomologicalOrientation.mapFundamentalClass_def, himg]
    rw [show coefficientFundamentalClass ℚ n (AlgebraicGeometry.ComplexPoint B) oB =
        coeff (TopCat.of (AlgebraicGeometry.ComplexPoint B)) n
          (uB.hom (oB.fundamentalClass (Module.finrank_fin_fun ℝ)))
        from coefficientFundamentalClass_value ℚ n _ oB,
      show coefficientFundamentalClass ℚ n (AlgebraicGeometry.ComplexPoint X) oX' =
        coeff (TopCat.of (AlgebraicGeometry.ComplexPoint X)) n
          (uX.hom (oX'.fundamentalClass (Module.finrank_fin_fun ℝ)))
        from coefficientFundamentalClass_value ℚ n _ oX',
      ← hcoeffNat (TopCat.ofHom f) n
        (uB.hom (oB.fundamentalClass (Module.finrank_fin_fun ℝ))), hmap]
  rcases hdeg with h1 | hm1
  · refine ⟨d, hBT2, hXT2, hBChart, hXChart, hBCompact, hXCompact, oB, oX,
      hbridge oX ?_⟩
    rw [oB.mapFundamentalClass_eq_degree_smul oX (Module.finrank_fin_fun ℝ)
      (Module.finrank_fin_fun ℝ) f, h1, one_zsmul]
  · refine ⟨d, hBT2, hXT2, hBChart, hXChart, hBCompact, hXCompact, oB, -oX,
      hbridge (-oX) ?_⟩
    rw [oB.mapFundamentalClass_eq_degree_smul oX (Module.finrank_fin_fun ℝ)
      (Module.finrank_fin_fun ℝ) f, hm1, neg_one_zsmul]
    exact (oX.fundamentalClass_neg (Module.finrank_fin_fun ℝ)).symm

end HodgeAtoms
