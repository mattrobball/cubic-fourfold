module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.Smooth.BlowUpSmooth
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.SpecialFiberComponentDimension
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Normal

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The blow-up of an integral locally noetherian scheme with factorial local rings, along a
centre which is not the whole space, has connected fibres (Zariski's connectedness theorem). -/
private theorem isConnected_preimage_blowUpπ {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    (I : Y.IdealSheafData) [IsIntegral I.blowUp] (hI : (I.support.compl : Set Y).Nonempty)
    (y : Y) : _root_.IsConnected (I.blowUpπ ⁻¹' {y}) := by
  have : TauCeti.AlgebraicGeometry.IsNormalScheme Y :=
    ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  have : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  have hiso : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hgen : ∀ (Z : Scheme.{0}) [IsIntegral Z] (z : Z), z ∈ genericPoints Z →
      ∀ W : Z.Opens, (W : Set Z).Nonempty → z ∈ W := by
    intro Z _ z hz W hW
    have hmem : closure ({z} : Set Z) ∈ irreducibleComponents Z := hz
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hmem
    obtain ⟨w, hw, hwz⟩ := (dense_iff_closure_eq.mpr hmem).inter_open_nonempty W W.isOpen hW
    rw [Set.mem_singleton_iff] at hwz
    exact hwz ▸ hw
  have hpre : (I.blowUpπ ⁻¹ᵁ I.support.compl : Set I.blowUp).Nonempty := by
    obtain ⟨u, hu⟩ := hI
    obtain ⟨x, -⟩ := (I.blowUpπ ∣_ I.support.compl).surjective ⟨u, hu⟩
    exact ⟨x.1, x.2⟩
  have hbir : Stacks.AlgebraicGeometry.IsBirational I.blowUpπ :=
    Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict I.blowUpπ I.support.compl
      hiso (fun x hx => hgen I.blowUp x hx _ hpre) (fun z hz => hgen Y z hz _ hI)
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hVne : Nonempty (I.blowUpπ ⁻¹ᵁ V) := by
    obtain ⟨u, huV, hu⟩ := nonempty_preirreducible_inter V.isOpen I.support.compl.isOpen
      ⟨y, hyV⟩ hI
    obtain ⟨x, hx⟩ := (I.blowUpπ ∣_ I.support.compl).surjective ⟨u, hu⟩
    have hx' : I.blowUpπ x.1 = u := by
      rw [← morphismRestrict_base_coe, hx]
    exact ⟨⟨x.1, show I.blowUpπ x.1 ∈ V from hx' ▸ huV⟩⟩
  have : IsIntegral (I.blowUpπ ⁻¹ᵁ V).toScheme :=
    isIntegral_of_isOpenImmersion (I.blowUpπ ⁻¹ᵁ V).ι
  have : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  have : Stacks.IsNormalDomain Γ(Y, V) :=
    ⟨inferInstance,
      TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hV⟩
  have hebir : Stacks.AlgebraicGeometry.IsBirational hV.isoSpec.hom :=
    Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict hV.isoSpec.hom ⊤
      inferInstance (fun _ _ => trivial) (fun _ _ => trivial)
  have hmod : Stacks.AlgebraicGeometry.IsModification
      ((I.blowUpπ ∣_ V) ≫ hV.isoSpec.hom) :=
    ⟨(hbir.morphismRestrict V).comp hebir, inferInstance, inferInstance⟩
  have hsq : IsPullback (𝟙 _) (I.blowUpπ ∣_ V) ((I.blowUpπ ∣_ V) ≫ hV.isoSpec.hom)
      hV.isoSpec.hom := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have : GeometricallyConnected (I.blowUpπ ∣_ V) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hsq
      hmod.geometricallyConnected
  have hfib := (I.blowUpπ ∣_ V).isConnected_preimage_singleton ⟨y, hyV⟩
  have himg : (I.blowUpπ ⁻¹ᵁ V).ι '' ((I.blowUpπ ∣_ V) ⁻¹' {⟨y, hyV⟩}) =
      I.blowUpπ ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      have hx'' : (I.blowUpπ ∣_ V) x' = ⟨y, hyV⟩ := hx'
      exact (morphismRestrict_base_coe I.blowUpπ V x').symm.trans (congrArg Subtype.val hx'')
    · intro hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      have hxV : x ∈ I.blowUpπ ⁻¹ᵁ V := show I.blowUpπ x ∈ V from hx ▸ hyV
      refine ⟨⟨x, hxV⟩, Subtype.ext ?_, rfl⟩
      exact (morphismRestrict_base_coe I.blowUpπ V ⟨x, hxV⟩).trans hx
  rw [← himg]
  exact hfib.image _ (I.blowUpπ ⁻¹ᵁ V).ι.continuous.continuousOn

/-- For a smooth integral separated complex scheme of finite type, the kernel of restriction away
from the exceptional divisor is generated by its line-bundle class. -/
@[blueprint "blowup_picard_exceptional_kernel"]
theorem blowupPicardExceptionalKernel
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) [IsIntegral Y] [IsSeparated sY]
    [LocallyOfFiniteType sY] [QuasiCompact sY] (n r : ℕ)
    [SmoothOfRelativeDimension n sY]
    (I : Y.IdealSheafData)
    (_hZ : SmoothConnectedClosedSubvariety sY I.subschemeι
      (I.subschemeι ≫ sY))
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ sY)]
    (_hr : 2 ≤ r) (_hrn : r ≤ n)
    (A : LineBundleClass I.blowUp)
    (hA : LineBundleClass.pullback
      (I.blowUpπ ⁻¹ᵁ I.support.compl).ι A = 1) :
    ∃ a : ℤ, A = LineBundleClass.mk
      («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
        I.exceptionalDivisor
        ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
          (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))) ^ a := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have hZconn : ConnectedSpace I.subscheme := by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := _hZ
    exact h
  have hsupp : I.support ≠ ⊤ := by
    intro h
    have hbot : I = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.mp h
    have : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).mpr hbot
    have : SmoothOfRelativeDimension (0 + n) (I.subschemeι ≫ sY) := inferInstance
    have := SmoothOfRelativeDimension.eq_of_nonempty (I.subschemeι ≫ sY)
      (n := 0 + n) (m := n - r)
    omega
  have hcompl : (I.support.compl : Set Y).Nonempty := by
    rw [TopologicalSpace.Closeds.coe_compl, Set.nonempty_compl]
    exact fun h => hsupp (SetLike.coe_injective h)
  have : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
  have : SmoothOfRelativeDimension n (I.blowUpπ ≫ sY) :=
    smoothOfRelativeDimension_blowUpπ_comp sY n r I _hrn
  have : Smooth (I.blowUpπ ≫ sY) := SmoothOfRelativeDimension.smooth n _
  have : IsLocallyNoetherian I.blowUp :=
    LocallyOfFiniteType.isLocallyNoetherian (I.blowUpπ ≫ sY)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have : CompactSpace I.blowUp := QuasiCompact.compactSpace_of_compactSpace I.blowUpπ
  have : IsNoetherian I.blowUp := {}
  have : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) := fun y =>
    have := isRegularLocalRing_stalk_of_smooth_complex (n := n) sY y
    (regularLocalRing_isUFD _).2
  have : ∀ x : I.blowUp, UniqueFactorizationMonoid (I.blowUp.presheaf.stalk x) := fun x =>
    have := isRegularLocalRing_stalk_of_smooth_complex (n := n) (I.blowUpπ ≫ sY) x
    (regularLocalRing_isUFD _).2
  have : IsIntegral I.blowUp :=
    Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
      (Scheme.BlowUpSequence.cons Y I (Scheme.BlowUpSequence.nil I.blowUp))
      (fun i => by
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
        subst i
        exact hsupp)
  have hfib := isConnected_preimage_blowUpπ I hcompl
  have hsupE : I.exceptionalDivisor.support =
      I.support.preimage I.blowUpπ.continuous := by
    change (I.comap I.blowUpπ).support = _
    exact Scheme.IdealSheafData.support_comap I I.blowUpπ
  have hEconn : _root_.IsConnected (I.exceptionalDivisor.support : Set I.blowUp) := by
    have hZ : _root_.IsConnected (I.support : Set Y) := by
      rw [← I.range_subschemeι]
      exact isConnected_range I.subschemeι.continuous
    have hq : Topology.IsCoinducing I.blowUpπ :=
      (IsClosedMap.isQuotientMap I.blowUpπ.isClosedMap I.blowUpπ.continuous
        fun y => (hfib y).nonempty).isCoinducing
    rw [hsupE]
    exact hq.isConnected_preimage_of_isClosed hfib I.support.isClosed hZ
  have : ConnectedSpace I.exceptionalDivisor.subscheme := by
    rw [← I.exceptionalDivisor.range_subschemeι] at hEconn
    let e := I.exceptionalDivisor.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
    have : ConnectedSpace (Set.range I.exceptionalDivisor.subschemeι) :=
      isConnected_iff_connectedSpace.mp hEconn
    exact e.symm.surjective.connectedSpace e.symm.continuous
  have : Smooth (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ sY) := by
    change Smooth ((I.comap I.blowUpπ).subschemeι ≫ I.blowUpπ ≫ sY)
    exact smooth_exceptional sY n r I _hrn
  have : IsLocallyNoetherian I.exceptionalDivisor.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ sY)
  have : ∀ x : I.exceptionalDivisor.subscheme,
      IsRegularLocalRing (I.exceptionalDivisor.subscheme.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ sY)
  have : IsIntegral I.exceptionalDivisor.subscheme :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk _
  have hE : I.exceptionalDivisor.IsEffectiveCartier := by
    apply (Scheme.IdealSheafData.isEffectiveCartier_iff I.exceptionalDivisor).mpr
    intro x
    obtain ⟨U, hx, a, ha, hUa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I) x
    exact ⟨U, hx, a, (isRegular_iff_mem_nonZeroDivisors.mpr ha).isSMulRegular, hUa⟩
  have hopen : (I.exceptionalDivisor.support.compl : I.blowUp.Opens) =
      I.blowUpπ ⁻¹ᵁ I.support.compl := by
    rw [hsupE]
    rfl
  have hA' : LineBundleClass.pullback
      (Scheme.Opens.ι (X := I.blowUp) I.exceptionalDivisor.support.compl) A = 1 := by
    rw [hopen]
    exact hA
  obtain ⟨a, ha⟩ := (hE.pullback_compl_eq_one_iff A).mp hA'
  exact ⟨a, by rw [effectiveCartierDivisorInvertibleSheaf_class _ _ hE]; exact ha.symm⟩

end HodgeAtoms
