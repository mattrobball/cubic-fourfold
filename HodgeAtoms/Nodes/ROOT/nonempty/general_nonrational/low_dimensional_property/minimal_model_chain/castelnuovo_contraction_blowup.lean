module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Blowup
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.LocalContraction
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

/-- A contraction of an exceptional curve of the first kind on a connected smooth scheme over a
perfect field, which is an isomorphism away from a closed target point `q` with scheme-theoretic
fibre the exceptional curve, has integral smooth target of relative dimension two (with `q` regular
of dimension two) and is isomorphic over the target to the blowup at `q`. -/
@[blueprint "castelnuovo_contraction_blowup"]
theorem HodgeAtoms.castelnuovo_contraction_blowup
    {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (E : X.IdealSheafData) (hE : (AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind E))
    (π : X ⟶ Y) [ConnectedSpace X] [Smooth (π ≫ f)] [IsContraction π]
    (q : Y) (hq : IsClosed ({q} : Set Y))
    (hF : (Y.fromSpecResidueField q).ker.comap π = E)
    (hU : (Y.fromSpecResidueField q).ker.support.compl ≤ π.isoLocus) :
    AlgebraicGeometry.IsIntegral Y ∧
    IsRegularLocalRing (Y.presheaf.stalk q) ∧
    ringKrullDim (Y.presheaf.stalk q) = 2 ∧
    SmoothOfRelativeDimension 2 f ∧
    ∃ e : X ≅
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
          Y (Y.fromSpecResidueField q).ker).1,
      e.hom ≫
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
          Y (Y.fromSpecResidueField q).ker).2.1 = π := by
  let I : Y.IdealSheafData := (Y.fromSpecResidueField q).ker
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (π ≫ f)
  -- Regularity and dimension 2 at the contracted closed point `q` (TauCeti 0C2K/0C2L).
  obtain ⟨hregq, hdimq⟩ := hE.isRegularLocalRing_stalk_and_ringKrullDim_eq_two π hq hF hU
  -- `π` is proper and scheme-theoretically dominant, hence surjective.
  have hdom : IsDominant π := inferInstance
  have hsurj : Surjective π :=
    ⟨fun y => by
      have hcl : IsClosed (Set.range π) := π.isClosedMap.isClosed_range
      have huniv : Set.range π = Set.univ := hcl.closure_eq ▸ hdom.denseRange.closure_eq
      change y ∈ Set.range π
      rw [huniv]
      trivial⟩
  -- Every stalk of `X` is regular, hence `X` is integral and reduced.
  have hregX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
    fun x => isRegularLocalRing_stalk_of_smooth (π ≫ f) x
  have : AlgebraicGeometry.IsIntegral X := isIntegral_of_connected_of_isRegularLocalRing_stalk X
  -- The support of `I = ker (Spec κ(q) ⟶ Y)` is `{q}`.
  have hIsupp : (I.support : Set Y) = {q} := by
    change ((Y.fromSpecResidueField q).ker.support : Set Y) = {q}
    rw [AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
      Scheme.range_fromSpecResidueField,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hq.closure_eq
  -- Every stalk of `Y` is regular: at `q` by `hregq`, and off `q` via `π.isoLocus`.
  have hregY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := fun y => by
    by_cases hyq : y = q
    · exact hyq ▸ hregq
    · have hyI : y ∈ I.support.compl := by
        change y ∉ (I.support : Set Y)
        rw [hIsupp]
        exact hyq
      have hyU : y ∈ π.isoLocus := hU hyI
      obtain ⟨x, rfl⟩ := hsurj.surj y
      exact (isRegularLocalRing_stalk_iff_of_isIso_morphismRestrict π π.isoLocus hyU).mp (hregX x)
  have : TauCeti.AlgebraicGeometry.IsRegular Y := ⟨hregY⟩
  have : ConnectedSpace Y := hsurj.surj.connectedSpace π.continuous
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_of_connected_of_isRegularLocalRing_stalk Y
  -- Smoothness of relative dimension 2 over the perfect field `k`.
  have : Smooth f := f.smooth_of_isRegularLocalRing_stalk
  have hd : ringKrullDim (Y.presheaf.stalk q) = topologicalKrullDim Y :=
    ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed f hq
  have hSmooth2 : SmoothOfRelativeDimension 2 f :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq f (hd.symm.trans hdimq)
  -- `π` is a modification: `π.isoLocus` is a nonempty open (since `η_X ∉ E`), hence dense.
  have hη : genericPoint X ∉ (E.support : Set X) :=
    hE.isEffectiveCartier.genericPoint_notMem_support
  have hU_ne : (π.isoLocus : Set Y).Nonempty := by
    refine ⟨π (genericPoint X), hU ?_⟩
    change π (genericPoint X) ∉ (I.support : Set Y)
    intro hmem
    refine hη ?_
    rw [← hF, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    exact hmem
  have hU_dense : Dense (π.isoLocus : Set Y) :=
    π.isoLocus.isOpen.dense hU_ne
  have hpreU_ne : (π ⁻¹ᵁ π.isoLocus : Set X).Nonempty := by
    obtain ⟨y, hy⟩ := hU_ne
    obtain ⟨x, rfl⟩ := hsurj.surj y
    exact ⟨x, hy⟩
  have hpreU_dense : Dense (π ⁻¹ᵁ π.isoLocus : Set X) :=
    (π ⁻¹ᵁ π.isoLocus).isOpen.dense hpreU_ne
  have : IsModification π := ⟨⟨π.isoLocus, hU_dense, hpreU_dense, inferInstance⟩⟩
  -- The TauCeti blowup of `Y` at `q` is regular, hence normal, so `I.blowupLift` is an iso.
  have : TauCeti.AlgebraicGeometry.IsRegular I.blowup := Scheme.isRegular_blowup_ker_fromSpecResidueField hq hdimq
  have hCart : (I.comap π).IsEffectiveCartier := hF.symm ▸ hE.isEffectiveCartier
  have : IsIso (I.blowupLift π hCart) := hE.isIso_blowupLift π hF hU
  -- Bridge TauCeti's `I.blowup` to Hironaka's `I.blowUp` via the universal property `IsBlowUp`.
  have hCart_iff : ∀ {T : Scheme.{u}} (J : T.IdealSheafData),
      J.IsEffectiveCartier ↔ J.IsInvertible := fun {T} J => by
    constructor
    · intro h x
      obtain ⟨U, hx, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff J).mp h x
      exact ⟨U, hx, a,
        isRegular_iff_mem_nonZeroDivisors.mp
          ((Commute.isRegular_iff (Commute.all _)).mpr ha.isLeftRegular),
        hUa⟩
    · intro h
      rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
      intro x
      obtain ⟨U, hx, a, ha, hUa⟩ := h x
      exact ⟨U, hx, a,
        ((Commute.isRegular_iff (Commute.all _)).mp
          (isRegular_iff_mem_nonZeroDivisors.mpr ha)).isSMulRegular,
        hUa⟩
  have hIsBlowUp : IsBlowUp I I.blowupToBase :=
    { admissible := (hCart_iff _).mp I.isEffectiveCartier_comap_blowupToBase
      existsUnique_lift := fun {T} g hg =>
        I.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier ((hCart_iff _).mpr hg) }
  have hHir : IsBlowUp I I.blowUpπ := Scheme.IdealSheafData.blowUp.isBlowUp I
  obtain ⟨u, hu⟩ := hHir.exists_lift I.blowupToBase hIsBlowUp.admissible
  obtain ⟨v, hv⟩ := hIsBlowUp.exists_lift I.blowUpπ hHir.admissible
  let e₂ : I.blowup ≅ I.blowUp :=
    { hom := u
      inv := v
      hom_inv_id := hIsBlowUp.hom_ext I.blowupToBase hIsBlowUp.admissible (u ≫ v) (𝟙 _)
        (by rw [Category.assoc, hv, hu]) (Category.id_comp _)
      inv_hom_id := hHir.hom_ext I.blowUpπ hHir.admissible (v ≫ u) (𝟙 _)
        (by rw [Category.assoc, hu, hv]) (Category.id_comp _) }
  refine ⟨inferInstance, hregq, hdimq, hSmooth2, asIso (I.blowupLift π hCart) ≪≫ e₂, ?_⟩
  change (I.blowupLift π hCart ≫ u) ≫ I.blowUpπ = π
  rw [Category.assoc, hu, I.blowupLift_blowupToBase]
