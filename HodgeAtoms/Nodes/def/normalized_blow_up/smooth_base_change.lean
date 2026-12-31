module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import Hironaka.Scheme.BlowUp.BlowUpMap
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.Topology.Noetherian.GenericPointsDenseOpenLocallyFinite

/-!
# Normalized blow-ups commute with smooth base change
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HodgeAtoms

universe u

/-- A scheme with a dense open subset whose subscheme is irreducible is irreducible. -/
private theorem irreducibleSpace_of_dense_opens {P : Scheme.{u}} (O : P.Opens)
    (hO : Dense (O : Set P)) [IrreducibleSpace O.toScheme] : IrreducibleSpace P := by
  have h1 : IsIrreducible (O : Set P) := by
    have h2 := (IrreducibleSpace.isIrreducible_univ O.toScheme).image O.ι
      O.ι.continuous.continuousOn
    rwa [Set.image_univ, Scheme.Opens.range_ι] at h2
  have h3 := h1.closure
  rw [hO.closure_eq] at h3
  have h4 : PreirreducibleSpace P := ⟨h3.isPreirreducible⟩
  exact ⟨⟨h1.nonempty.some⟩⟩

/-- A dense open subset contains the generic points of the irreducible components of a space with
finitely many irreducible components. -/
private theorem mem_of_dense_of_mem_genericPoints {T : Scheme.{u}} [IrreducibleSpace T] {O : T.Opens}
    (hO : Dense (O : Set T)) {x : T} (hx : x ∈ genericPoints T) : x ∈ O := by
  refine Stacks.TopologicalSpace.mem_of_mem_genericPoints_of_dense_of_locallyFinite ?_ O.isOpen hO hx
  have : Finite (irreducibleComponents T) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  exact locallyFinite_of_finite _

/-- Let `f : X' ⟶ X` be a normalized blow-up of a normal integral scheme along `I` and let
`k : V ⟶ X` be a smooth morphism from an integral scheme. Then the base change of `f` along `k` is a
normalized blow-up along the pullback of `I`. -/
theorem IsNormalizedBlowUp.of_isPullback {X X' V P : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [Stacks.AlgebraicGeometry.IsNormal X] [AlgebraicGeometry.IsIntegral V] {I : X.IdealSheafData}
    {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) {k : V ⟶ X} [Smooth k] {a : P ⟶ X'} {g : P ⟶ V}
    (h : IsPullback a g f k) : IsNormalizedBlowUp (I.comap k) g := by
  have hB := hf.isIntegral_blowUp
  have hXn : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
    ⟨Stacks.AlgebraicGeometry.IsNormal.stalk_isDomain,
      Stacks.AlgebraicGeometry.IsNormal.stalk_normal⟩
  let U : X.Opens := I.support.compl
  have hfU : IsIso (f ∣_ U) := hf.isIso_restrict U fun x hx => hx
  obtain ⟨hint, hcl, ν, hν, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  obtain ⟨x₀, hx₀⟩ := hf.exists_notMem_support
  have hX'n : Stacks.AlgebraicGeometry.IsNormal X' := ⟨fun _ => inferInstance, hcl⟩
  have ha : Smooth a := MorphismProperty.of_isPullback h.flip ‹Smooth k›
  have hPn : Stacks.AlgebraicGeometry.IsNormal P := Stacks.AlgebraicGeometry.isNormal_of_smooth a
  -- over the complement of the support
  let UV : V.Opens := k ⁻¹ᵁ U
  have hgU : IsIso (g ∣_ UV) := Stacks.isIso_morphismRestrict_of_isPullback h U
  have hdense : Dense ((g ⁻¹ᵁ UV : P.Opens) : Set P) := by
    have h1 : Dense ((f ⁻¹ᵁ U : X'.Opens) : Set X') :=
      (f ⁻¹ᵁ U).isOpen.dense ⟨x₀, hx₀⟩
    have h2 := h1.preimage a.isOpenMap
    have h3 : (g ⁻¹ᵁ UV : P.Opens) = a ⁻¹ᵁ f ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
    rw [h3]
    exact h2
  have hUV : (UV : Set V).Nonempty := by
    have h1 : (Set.range k).Nonempty := Set.range_nonempty _
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := nonempty_preirreducible_inter k.isOpenMap.isOpen_range U.isOpen h1
      ⟨f x₀, hx₀⟩
    exact ⟨v, hv⟩
  have hUVi : AlgebraicGeometry.IsIntegral UV.toScheme := by
    have : Nonempty UV.toScheme := hUV.to_subtype
    exact isIntegral_of_isOpenImmersion UV.ι
  have hOi : AlgebraicGeometry.IsIntegral (g ⁻¹ᵁ UV).toScheme := by
    have : Nonempty (g ⁻¹ᵁ UV).toScheme := by
      obtain ⟨v⟩ := hUV.to_subtype
      exact ⟨(inv (g ∣_ UV)) ⟨v, v.2⟩⟩
    exact isIntegral_of_isOpenImmersion (g ∣_ UV)
  have hPirr : IrreducibleSpace P := irreducibleSpace_of_dense_opens _ hdense
  have hPr : AlgebraicGeometry.IsReduced P := inferInstance
  have hPint : AlgebraicGeometry.IsIntegral P :=
    (isIntegral_iff_irreducibleSpace_and_isReduced P).2 ⟨hPirr, hPr⟩
  -- the morphism to the blow-up
  have hq := isPullback_blowUpMap k I
  have hw : (a ≫ ν) ≫ I.blowUpπ = g ≫ k := by rw [Category.assoc, hfac, h.w]
  let ν' : P ⟶ (I.comap k).blowUp := hq.lift (a ≫ ν) g hw
  have hν'π : ν' ≫ (I.comap k).blowUpπ = g := hq.lift_snd _ _ _
  have hν'f : ν' ≫ k.blowUpMap I = a ≫ ν := hq.lift_fst _ _ _
  have hsq : IsPullback a ν' ν (k.blowUpMap I) := by
    refine IsPullback.of_bot (v₂₁ := (I.comap k).blowUpπ) (v₂₂ := I.blowUpπ) (h₃₁ := k) ?_
      hν'f.symm hq
    rw [hν'π, hfac]
    exact h
  have hν' : IsIntegralHom ν' := MorphismProperty.of_isPullback hsq hν
  have hνU : IsIso (ν ∣_ I.blowUpπ ⁻¹ᵁ U) := by
    have hπ : IsIso (I.blowUpπ ∣_ U) :=
      Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
    have h1 : IsIso ((ν ∣_ I.blowUpπ ⁻¹ᵁ U) ≫ (I.blowUpπ ∣_ U)) := by
      rw [← morphismRestrict_comp]
      subst hfac
      exact hfU
    exact IsIso.of_isIso_comp_right _ (I.blowUpπ ∣_ U)
  have hm : Smooth (k.blowUpMap I) := MorphismProperty.of_isPullback hq.flip ‹Smooth k›
  let D : (I.comap k).blowUp.Opens := k.blowUpMap I ⁻¹ᵁ I.blowUpπ ⁻¹ᵁ U
  have hν'D : IsIso (ν' ∣_ D) := Stacks.isIso_morphismRestrict_of_isPullback hsq _
  have hDd : Dense (D : Set (I.comap k).blowUp) := by
    refine Dense.preimage ?_ (k.blowUpMap I).isOpenMap
    refine (I.blowUpπ ⁻¹ᵁ U).isOpen.dense ⟨ν x₀, ?_⟩
    change I.blowUpπ (ν x₀) ∈ U
    rw [← Scheme.Hom.comp_apply, hfac]
    exact hx₀
  have hνDd : Dense ((ν' ⁻¹ᵁ D : P.Opens) : Set P) := by
    have h1 : (ν' ⁻¹ᵁ D : P.Opens) = g ⁻¹ᵁ UV := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        Category.assoc, hq.w, ← Category.assoc, hν'π]
    rw [h1]
    exact hdense
  have hBirr : IrreducibleSpace (I.comap k).blowUp := by
    have : Nonempty (I.comap k).blowUp := hPirr.toNonempty.map ν'
    have : Nonempty (ν' ⁻¹ᵁ D).toScheme := (hνDd.nonempty).to_subtype
    have : AlgebraicGeometry.IsIntegral D.toScheme := by
      have : Nonempty D.toScheme := (hDd.nonempty).to_subtype
      have : AlgebraicGeometry.IsIntegral (ν' ⁻¹ᵁ D).toScheme :=
        isIntegral_of_isOpenImmersion (ν' ⁻¹ᵁ D).ι
      exact isIntegral_of_isOpenImmersion (inv (ν' ∣_ D))
    exact irreducibleSpace_of_dense_opens D hDd
  refine (isNormalizedBlowUp_iff _ _).2 ⟨hPint, hPn.stalk_normal, ν', hν', ?_, hν'π⟩
  exact Stacks.AlgebraicGeometry.isBirational_of_isIso_morphismRestrict ν' D hν'D
    (fun x hx => mem_of_dense_of_mem_genericPoints hνDd hx)
    (fun y hy => mem_of_dense_of_mem_genericPoints hDd hy)

end HodgeAtoms
