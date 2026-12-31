module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.affine_residue_structure_euler_characteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.proper_connected_reduced_curve_h0_unit_isomorphism
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Fibers
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationInjective.GaloisGenericFibreModel
import StacksFrontier.AlgebraicGeometry.Morphisms.FieldPointPurelyInseparable

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

section PbModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (M : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
  [M.IsProper]

/-- The structure morphism of a proper at-worst-nodal model of the projective line has
geometrically connected fibres: this is the second conclusion of Stacks Tag 0AY8
(`Stacks.SteinFactorization.geometricallyConnected_of_isNormal`), whose hypotheses are
properness, a normal integral base `Spec R`, a reduced total space (from nodality), every
generic point of the total space lying over the generic point of `Spec R` (flatness), and
`H⁰` of the generic fibre being the constants (the generic fibre is `ℙ¹_K`). -/
private theorem pbModel_geometricallyConnected
    (hnodal : AtWorstNodalOfRelativeDimensionOne M.toBase) :
    GeometricallyConnected M.toBase := by
  haveI : AlgebraicGeometry.IsReduced M.total :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced hnodal
  haveI : Stacks.AlgebraicGeometry.IsNormal (Spec (.of R)) :=
    Stacks.AlgebraicGeometry.isNormal_spec_of_isDiscreteValuationRing R
  apply Stacks.SteinFactorization.geometricallyConnected_of_isNormal
  · intro x hx
    have h := Stacks.AlgebraicGeometry.mem_genericPoints_of_flat M.toBase hx
    rw [genericPoints_eq_singleton] at h
    exact Set.mem_singleton_iff.mp h
  · -- The generic fibre is `ℙ¹_K`, and `H⁰(ℙ¹_K, 𝒪) = K` since `ℙ¹_K` is integral,
    -- universally closed, and has the rational point `[0 : 1]`.
    let e2 : (TauCeti.genericFiber R K M.toBase).left ≅ projectiveLine K :=
      ⟨M.genericFiberIso.hom.left, M.genericFiberIso.inv.left, by simp, by simp⟩
    set e : M.toBase.fiber (genericPoint (Spec (.of R))) ≅ projectiveLine K :=
      (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).symm ≪≫ e2 with he
    have hcomm : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
        M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
          (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := by
      have h2 : M.genericFiberIso.hom.left ≫ (projectiveLine K ↘ Spec (.of K)) =
          (TauCeti.genericFiber R K M.toBase).hom :=
        Over.w M.genericFiberIso.hom
      have h3 : (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).inv ≫
          (TauCeti.genericFiber R K M.toBase).hom =
          M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := by
        apply (cancel_epi (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).hom).mp
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberToSpecResidueField (R := .of R) (K := K)]
        simp [Category.assoc]
      calc e.hom ≫ (projectiveLine K ↘ Spec (.of K))
          = (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).inv ≫
              (TauCeti.genericFiber R K M.toBase).hom := by
            simp only [he, Iso.trans_hom, Iso.symm_hom, Category.assoc]
            rw [h2]
        _ = M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := h3
    haveI : IsIso (projectiveLine K ↘ Spec (.of K)).appTop :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (appTop_bijective_of_section (projectiveLine.infinitySection_over K))
    haveI : IsIso e.inv.appTop := by
      refine ⟨⟨e.hom.appTop, ?_, ?_⟩⟩ <;>
        simp only [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Iso.hom_inv_id,
          Scheme.Hom.id_appTop]
    have hnat : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
        (Scheme.ΓSpecIso A).hom ≫ φ =
          (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso B).hom := by
      intro A B φ
      ext a
      simp [Scheme.Hom.appTop]
    have hcomp : IsIso (((Scheme.ΓSpecIso ((Spec (.of R)).residueField
        (genericPoint (Spec (.of R))))).inv ≫
        (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))).appTop) ≫
        e.inv.appTop) := by
      have h2 : e.inv ≫ M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) =
          (projectiveLine K ↘ Spec (.of K)) ≫
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom := by
        apply (cancel_epi e.hom).mp
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        rw [hcomm]
        simp [Category.assoc]
      have hspecmap : (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom =
          Spec.map (AlgebraicGeometry.Spec.homEquiv
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom) := by
        simp [AlgebraicGeometry.Spec.homEquiv]
      haveI : IsIso (AlgebraicGeometry.Spec.homEquiv
          (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom) := by
        have h5 : AlgebraicGeometry.Spec.homEquiv
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
            AlgebraicGeometry.Spec.homEquiv
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv =
            𝟙 _ := by
          have hmap : Spec.map (AlgebraicGeometry.Spec.homEquiv
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
              AlgebraicGeometry.Spec.homEquiv
                (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv) =
              Spec.map (𝟙 _) := by
            rw [Spec.map_comp]
            simp [AlgebraicGeometry.Spec.homEquiv]
          exact AlgebraicGeometry.Spec.map_inj.mp hmap
        have h6 : AlgebraicGeometry.Spec.homEquiv
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv ≫
            AlgebraicGeometry.Spec.homEquiv
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom =
            𝟙 _ := by
          have hmap : Spec.map (AlgebraicGeometry.Spec.homEquiv
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv ≫
              AlgebraicGeometry.Spec.homEquiv
                (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom) =
              Spec.map (𝟙 _) := by
            rw [Spec.map_comp]
            simp [AlgebraicGeometry.Spec.homEquiv]
          exact AlgebraicGeometry.Spec.map_inj.mp hmap
        exact ⟨⟨AlgebraicGeometry.Spec.homEquiv
          (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv, h5, h6⟩⟩
      have key : (((Scheme.ΓSpecIso ((Spec (.of R)).residueField
              (genericPoint (Spec (.of R))))).inv ≫
            (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))).appTop) ≫
            e.inv.appTop) =
          AlgebraicGeometry.Spec.homEquiv
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
            (Scheme.ΓSpecIso (.of K)).inv ≫
            (projectiveLine K ↘ Spec (.of K)).appTop := by
        calc (((Scheme.ΓSpecIso ((Spec (.of R)).residueField
                (genericPoint (Spec (.of R))))).inv ≫
              (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))).appTop) ≫
              e.inv.appTop)
            = (Scheme.ΓSpecIso ((Spec (.of R)).residueField
                (genericPoint (Spec (.of R))))).inv ≫
              (e.inv ≫ M.toBase.fiberToSpecResidueField
                (genericPoint (Spec (.of R)))).appTop := by
              rw [Category.assoc, ← Scheme.Hom.comp_appTop]
          _ = (Scheme.ΓSpecIso ((Spec (.of R)).residueField
                (genericPoint (Spec (.of R))))).inv ≫
              (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom.appTop ≫
              (projectiveLine K ↘ Spec (.of K)).appTop := by
              rw [h2, Scheme.Hom.comp_appTop]
          _ = AlgebraicGeometry.Spec.homEquiv
                (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
              (Scheme.ΓSpecIso (.of K)).inv ≫
              (projectiveLine K ↘ Spec (.of K)).appTop := by
              have h4 : (Scheme.ΓSpecIso ((Spec (.of R)).residueField
                    (genericPoint (Spec (.of R))))).inv ≫
                  (Spec.map (AlgebraicGeometry.Spec.homEquiv
                    (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom)).appTop =
                  AlgebraicGeometry.Spec.homEquiv
                    (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
                    (Scheme.ΓSpecIso (.of K)).inv := by
                have h3 := hnat (AlgebraicGeometry.Spec.homEquiv
                  (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom)
                calc (Scheme.ΓSpecIso ((Spec (.of R)).residueField
                      (genericPoint (Spec (.of R))))).inv ≫
                    (Spec.map (AlgebraicGeometry.Spec.homEquiv
                      (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom)).appTop
                    = (Scheme.ΓSpecIso ((Spec (.of R)).residueField
                        (genericPoint (Spec (.of R))))).inv ≫
                      (Spec.map (AlgebraicGeometry.Spec.homEquiv
                        (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom)).appTop ≫
                      (Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv := by
                      simp [Category.assoc]
                  _ = AlgebraicGeometry.Spec.homEquiv
                      (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom ≫
                      (Scheme.ΓSpecIso (.of K)).inv := by
                      rw [← Category.assoc
                        (Scheme.Hom.appTop (Spec.map (AlgebraicGeometry.Spec.homEquiv
                          (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom)))
                        (Scheme.ΓSpecIso (.of K)).hom (Scheme.ΓSpecIso (.of K)).inv, ← h3]
                      simp only [Category.assoc]
                      exact Iso.inv_hom_id_assoc _ _
              have h4' := h4
              rw [← hspecmap] at h4'
              rw [← Category.assoc, h4', Category.assoc]
      rw [key]
      infer_instance
    haveI := hcomp
    exact IsIso.of_isIso_comp_right _ e.inv.appTop

/-- The pullback of the unit sheaf along a fibre inclusion is the trivial sheaf of the
fibre. -/
private noncomputable def pbModel_pullbackUnitIsoTrivial (t : Spec (.of R)) :
    ((Scheme.Modules.pullback (M.toBase.fiberι t)).obj
      (SheafOfModules.unit M.total.ringCatSheaf)) ≅
      (InvertibleSheaf.trivial (M.toBase.fiber t)).obj :=
  (Scheme.Modules.pullback (M.toBase.fiberι t)).mapIso
      (InvertibleSheaf.trivialObjIsoUnit M.total).symm ≪≫
    InvertibleSheaf.pullbackTrivialObjIso _

/-- The projective line over a field has `h⁰ = 1` and `h¹ = 0` for its structure sheaf. -/
private theorem pbModel_projectiveLine_finrank :
    Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (projectiveLine K)).obj 0) = 1 ∧
      Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (projectiveLine K)).obj 1) = 0 := by
  haveI : FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (projectiveLine K)).obj 1) :=
    HodgeAtoms.finiteDimensional_cohomology_of_isProper K _ _ 1
  have hg1 : Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (projectiveLine K)).obj 1) = 0 := by
    rw [← Scheme.genus_def]
    exact TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero K
  have h1 := TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus K
    (s := projectiveLine.infinitySection K) (projectiveLine.infinitySection_over K)
  rw [TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero] at h1
  rw [Scheme.Modules.eulerCharBelow_two] at h1
  refine ⟨?_, hg1⟩
  rw [hg1] at h1
  have hz : ((Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (projectiveLine K)).obj 0) : ℕ) : ℤ) = 1 := by
    omega
  exact_mod_cast hz

/-- Cohomology dimensions of the structure sheaf of the generic fibre of `M` agree with
those of `ℙ¹_K`, through the identification of the generic fibre with `ℙ¹_K`. -/
private theorem pbModel_generic_finrank (i : ℕ) :
    letI : (M.toBase.fiber (genericPoint (Spec (.of R)))).Over
      (Spec (.of ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))))) :=
    ⟨M.toBase.fiberToSpecResidueField _⟩
    Module.finrank ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (M.toBase.fiber (genericPoint (Spec (.of R))))).obj i) =
      Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (projectiveLine K)).obj i) := by
  letI : (M.toBase.fiber (genericPoint (Spec (.of R)))).Over
      (Spec (.of ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))))) :=
    ⟨M.toBase.fiberToSpecResidueField _⟩
  haveI : QuasiCompact (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))) :=
    inferInstanceAs (QuasiCompact (pullback.snd M.toBase _))
  haveI : QuasiSeparated (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))) :=
    inferInstanceAs (QuasiSeparated (pullback.snd M.toBase _))
  haveI : CompactSpace (M.toBase.fiber (genericPoint (Spec (.of R)))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))))
  haveI : QuasiSeparatedSpace (M.toBase.fiber (genericPoint (Spec (.of R)))) :=
    quasiSeparatedSpace_of_quasiSeparated
      (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))))
  letI : Algebra ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) K :=
    (AlgebraicGeometry.Spec.homEquiv
      (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom).hom.toAlgebra
  have hmap : (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) K)) := by
    have h1 : Spec.map (AlgebraicGeometry.Spec.homEquiv
        (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom) =
        (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom := by
      simp [AlgebraicGeometry.Spec.homEquiv]
    rw [← h1]
    congr 1
  let e2 : (TauCeti.genericFiber R K M.toBase).left ≅ projectiveLine K :=
    ⟨M.genericFiberIso.hom.left, M.genericFiberIso.inv.left, by simp, by simp⟩
  set e : M.toBase.fiber (genericPoint (Spec (.of R))) ≅ projectiveLine K :=
    (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).symm ≪≫ e2 with he
  have hcomm : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) =
      M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
        (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := by
    have h2 : M.genericFiberIso.hom.left ≫ (projectiveLine K ↘ Spec (.of K)) =
        (TauCeti.genericFiber R K M.toBase).hom :=
      Over.w M.genericFiberIso.hom
    have h3 : (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).inv ≫
        (TauCeti.genericFiber R K M.toBase).hom =
        M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
          (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := by
      apply (cancel_epi (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).hom).mp
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberToSpecResidueField (R := .of R) (K := K)]
      simp [Category.assoc]
    calc e.hom ≫ (projectiveLine K ↘ Spec (.of K))
        = (TauCeti.genericFiberIsoFiberGenericPoint (R := .of R) (K := K) M.toBase).inv ≫
            (TauCeti.genericFiber R K M.toBase).hom := by
          simp only [he, Iso.trans_hom, Iso.symm_hom, Category.assoc]
          rw [h2]
      _ = M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))) ≫
            (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).inv := h3
  have H0 : IsPullback e.inv (projectiveLine K ↘ Spec (.of K))
      (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))))
      (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom := by
    have h := IsPullback.of_hasPullback
      (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))))
      (TauCeti.specFractionRingIsoResidueFieldGenericPoint (.of R) K).hom
    refine h.of_iso (asIso (pullback.fst _ _) ≪≫ e) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [Category.assoc]
    · simp only [Iso.trans_hom, CategoryTheory.asIso_hom, Category.assoc, Iso.refl_hom, Category.comp_id]
      rw [hcomm, ← Category.assoc, pullback.condition]
      simp [Category.assoc]
    · simp
    · simp
  have H : IsPullback e.inv (projectiveLine K ↘ Spec (.of K))
      (M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R))))
      (Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) K))) :=
    hmap ▸ H0
  have hfin : Module.finrank K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback e.inv).obj
            (InvertibleSheaf.trivial
              (M.toBase.fiber (genericPoint (Spec (.of R))))).obj) i) =
      Module.finrank ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial
            (M.toBase.fiber (genericPoint (Spec (.of R))))).obj i) :=
    TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback
      (k := ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))) (K := K)
      (X := M.toBase.fiber (genericPoint (Spec (.of R)))) (Y := projectiveLine K)
      (g := e.inv) H _ i
  rw [Scheme.Modules.finrank_cohomology_congr K
    (InvertibleSheaf.pullbackTrivialObjIso e.inv) i] at hfin
  exact hfin.symm

/-- Every residue fibre of `M` has `h⁰ = 1` for its structure sheaf: at the generic point
this is the projective line computation, and at any other point it is the identification
of `H⁰` with the constants for a connected reduced proper curve, transported from an
algebraic closure of the residue field. -/
private theorem pbModel_fiber_finrank_zero [PrestableFamily M.toBase]
    (hnodal : AtWorstNodalOfRelativeDimensionOne M.toBase) (t : Spec (.of R)) :
    letI : (M.toBase.fiber t).Over (Spec (.of ((Spec (.of R)).residueField t))) :=
      ⟨M.toBase.fiberToSpecResidueField t⟩
    Module.finrank ((Spec (.of R)).residueField t)
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (M.toBase.fiberι t)).obj
            (SheafOfModules.unit M.total.ringCatSheaf)) 0) = 1 := by
  letI : (M.toBase.fiber t).Over (Spec (.of ((Spec (.of R)).residueField t))) :=
    ⟨M.toBase.fiberToSpecResidueField t⟩
  by_cases ht : t = genericPoint (Spec (.of R))
  · subst ht
    calc Module.finrank ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback
              (M.toBase.fiberι (genericPoint (Spec (.of R))))).obj
              (SheafOfModules.unit M.total.ringCatSheaf)) 0)
        = Module.finrank ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (InvertibleSheaf.trivial
                (M.toBase.fiber (genericPoint (Spec (.of R))))).obj 0) :=
          Scheme.Modules.finrank_cohomology_congr _
            (pbModel_pullbackUnitIsoTrivial M _) 0
      _ = Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial (projectiveLine K)).obj 0) :=
          pbModel_generic_finrank M 0
      _ = 1 := pbModel_projectiveLine_finrank.1
  · -- Base change the fibre to an algebraic closure of its residue field.
    obtain ⟨L, _, _, _⟩ : ∃ (L : Type u) (_ : Field L)
        (_ : Algebra ((Spec (.of R)).residueField t) L), IsAlgClosed L :=
      ⟨AlgebraicClosure ((Spec (.of R)).residueField t), inferInstance, inferInstance, inferInstance⟩
    set sK : Spec (.of L) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of R)).residueField t) L)) ≫
        (Spec (.of R)).fromSpecResidueField t with hsK
    set D := pullback M.toBase sK with hD
    haveI : QuasiCompact (M.toBase.fiberToSpecResidueField
        t) :=
      inferInstanceAs (QuasiCompact (pullback.snd M.toBase _))
    haveI : QuasiSeparated (M.toBase.fiberToSpecResidueField
        t) :=
      inferInstanceAs (QuasiSeparated (pullback.snd M.toBase _))
    haveI : CompactSpace (M.toBase.fiber t) :=
      QuasiCompact.compactSpace_of_compactSpace (M.toBase.fiberToSpecResidueField t)
    haveI : QuasiSeparatedSpace (M.toBase.fiber t) :=
      quasiSeparatedSpace_of_quasiSeparated (M.toBase.fiberToSpecResidueField t)
    letI : D.Over (Spec (.of L)) := ⟨pullback.snd M.toBase sK⟩
    haveI : IsProper (D ↘ Spec (.of L)) :=
      inferInstanceAs (IsProper (pullback.snd M.toBase sK))
    haveI : ConnectedSpace D :=
      GeometricallyConnected.connectedSpace_of_subsingleton
        (f := pullback.snd M.toBase sK)
    have hnodal_s : AtWorstNodalOfRelativeDimensionOne (pullback.snd M.toBase sK) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hnodal
    haveI : AlgebraicGeometry.IsReduced D := hnodal_s.isReduced
    have hpure : TauCeti.IsPureDimensional 1 ↥D := by
      haveI : TauCeti.AlgebraicGeometry.PureRelativeDimension 1
          (pullback.snd M.toBase sK) :=
        TauCeti.AlgebraicGeometry.PureRelativeDimension.of_isPullback
          (IsPullback.of_hasPullback _ _)
      have h := TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_preimage
        (d := 1) (f := pullback.snd M.toBase sK) (IsLocalRing.closedPoint L)
      exact h.homeomorph ((Homeomorph.setCongr (Set.eq_univ_of_forall
        (fun x => Subsingleton.elim (α := ↥(Spec (.of L))) _ _))).trans (Homeomorph.Set.univ _))
    have hfinL : Module.finrank L
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial D).obj 0) = 1 := by
      have hbij := HodgeAtoms.proper_connected_reduced_curve_h0_unit_isomorphism
        L D hpure
      have hsurj : Function.Surjective (Scheme.Modules.baseRingToGlobalSections
          L D) := by
        have h1 : Function.Bijective
            ((Scheme.Modules.cohomologyZeroBaseLinearEquiv L D
              (SheafOfModules.unit D.ringCatSheaf)).symm) :=
          EquivLike.bijective _
        have h2 := (Function.Bijective.of_comp_iff' h1
          (Scheme.Modules.baseRingToGlobalSections L D)).mp hbij
        exact h2.surjective
      exact TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one_of_surjective
        L hsurj
    let g : D ⟶ M.toBase.fiber (t) :=
      pullback.lift (pullback.fst M.toBase sK)
        (pullback.snd M.toBase sK ≫
          Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of R)).residueField t) L))) (by
        rw [pullback.condition, Category.assoc]
        rfl)
    have hg1 : g ≫ M.toBase.fiberι (t) =
        pullback.fst M.toBase sK := pullback.lift_fst _ _ _
    have hg2 : g ≫ M.toBase.fiberToSpecResidueField (t) =
        pullback.snd M.toBase sK ≫
          Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of R)).residueField t) L)) :=
      pullback.lift_snd _ _ _
    have H : IsPullback g (pullback.snd M.toBase sK)
        (M.toBase.fiberToSpecResidueField (t))
        (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of R)).residueField t) L))) := by
      have h2 : IsPullback (pullback.fst M.toBase
          ((Spec (.of R)).fromSpecResidueField t))
          (pullback.snd M.toBase
            ((Spec (.of R)).fromSpecResidueField t))
          M.toBase ((Spec (.of R)).fromSpecResidueField t) :=
        IsPullback.of_hasPullback _ _
      have houter : IsPullback (g ≫ pullback.fst M.toBase
          ((Spec (.of R)).fromSpecResidueField t))
          (pullback.snd M.toBase sK) M.toBase
          (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of R)).residueField t) L)) ≫
            (Spec (.of R)).fromSpecResidueField t) := by
        rw [show g ≫ pullback.fst M.toBase ((Spec (.of R)).fromSpecResidueField t) =
          pullback.fst M.toBase sK from hg1]
        exact IsPullback.of_hasPullback _ _
      exact (IsPullback.paste_horiz_iff h2 hg2).mp houter
    calc Module.finrank ((Spec (.of R)).residueField t)
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback (M.toBase.fiberι t)).obj
              (SheafOfModules.unit M.total.ringCatSheaf)) 0)
        = Module.finrank ((Spec (.of R)).residueField t)
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 0) :=
          Scheme.Modules.finrank_cohomology_congr _
            (pbModel_pullbackUnitIsoTrivial M t) 0
      _ = Module.finrank L
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback g).obj
                (InvertibleSheaf.trivial (M.toBase.fiber t)).obj) 0) :=
          (TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback
            (k := (Spec (.of R)).residueField t) (K := L) (X := M.toBase.fiber t) (Y := D)
            (g := g) H _ 0).symm
      _ = Module.finrank L
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              (InvertibleSheaf.trivial D).obj 0) :=
          Scheme.Modules.finrank_cohomology_congr _
            (InvertibleSheaf.pullbackTrivialObjIso g) 0
      _ = 1 := hfinL

/-- Every residue fibre of `M` has vanishing `H¹` of its structure sheaf: the Euler
characteristic of the fibres is constant (the generic fibre being `ℙ¹_K` gives the constant
value `1`), and `h⁰ = 1` on every fibre, so `h¹ = 0`. -/
private theorem pbModel_fiber_subsingleton_one [PrestableFamily M.toBase]
    (hnodal : AtWorstNodalOfRelativeDimensionOne M.toBase) (t : Spec (.of R)) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (M.toBase.fiberι t)).obj
        (SheafOfModules.unit M.total.ringCatSheaf)) 1) := by
  haveI : TauCeti.AlgebraicGeometry.FamilyOfCurves M.toBase := inferInstance
  letI : (M.toBase.fiber (genericPoint (Spec (.of R)))).Over
      (Spec (.of ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))))) :=
    ⟨M.toBase.fiberToSpecResidueField (genericPoint (Spec (.of R)))⟩
  have hη : Scheme.Modules.eulerCharBelow
      ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
      (M.toBase.fiber (genericPoint (Spec (.of R))))
      (InvertibleSheaf.trivial (M.toBase.fiber (genericPoint (Spec (.of R))))).obj 2 = 1 := by
    rw [Scheme.Modules.eulerCharBelow_two, pbModel_generic_finrank M 0,
      pbModel_generic_finrank M 1, pbModel_projectiveLine_finrank.1,
      pbModel_projectiveLine_finrank.2]
    norm_num
  letI : (M.toBase.fiber t).Over (Spec (.of ((Spec (.of R)).residueField t))) :=
    ⟨M.toBase.fiberToSpecResidueField t⟩
  have ht : Scheme.Modules.eulerCharBelow ((Spec (.of R)).residueField t)
      (M.toBase.fiber t) (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 2 = 1 := by
    have h := IsLocallyConstant.apply_eq_of_preconnectedSpace
      (HodgeAtoms.HilbertGraph.affineResidue_structureEulerCharacteristic_locallyConstant
        M.toBase) t (genericPoint (Spec (.of R)))
    rw [← hη]
    exact h
  haveI : IsProper ((M.toBase.fiber t) ↘ Spec (.of ((Spec (.of R)).residueField t))) :=
    inferInstanceAs (IsProper (pullback.snd M.toBase
      ((Spec (.of R)).fromSpecResidueField t)))
  have h0 : Module.finrank ((Spec (.of R)).residueField t)
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 0) = 1 :=
    (Scheme.Modules.finrank_cohomology_congr _
      (pbModel_pullbackUnitIsoTrivial M t) 0).symm.trans
      (pbModel_fiber_finrank_zero M hnodal t)
  have h1fin : Module.finrank ((Spec (.of R)).residueField t)
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 1) = 0 := by
    rw [Scheme.Modules.eulerCharBelow_two, h0] at ht
    omega
  haveI : FiniteDimensional ((Spec (.of R)).residueField t)
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 1) :=
    HodgeAtoms.finiteDimensional_cohomology_of_isProper _ _ _ 1
  have hsub : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (M.toBase.fiber t)).obj 1) :=
    (Module.finrank_eq_zero_iff_of_free _ _).mp h1fin
  exact (Scheme.Modules.subsingleton_cohomology_congr
    (pbModel_pullbackUnitIsoTrivial M t) 1).mpr hsub

/-- `M` has genus zero once every residue fibre has vanishing `H¹`: a geometric point of
`Spec R` factors through the residue field at its image point, and vanishing of `H¹` is
preserved and reflected under that faithfully flat field extension. -/
private theorem pbModel_genusZero [PrestableFamily M.toBase]
    (h : ∀ t : Spec (.of R), Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (M.toBase.fiberι t)).obj
          (SheafOfModules.unit M.total.ringCatSheaf)) 1)) :
    GenusZero M.toBase := by
  intro L _ _ s
  letI : (M.toBase.fiber (s (IsLocalRing.closedPoint L))).Over
      (Spec (.of ((Spec (.of R)).residueField (s (IsLocalRing.closedPoint L))))) :=
    ⟨M.toBase.fiberToSpecResidueField _⟩
  haveI : QuasiCompact (M.toBase.fiberToSpecResidueField
      (s (IsLocalRing.closedPoint L))) :=
    inferInstanceAs (QuasiCompact (pullback.snd M.toBase _))
  haveI : QuasiSeparated (M.toBase.fiberToSpecResidueField
      (s (IsLocalRing.closedPoint L))) :=
    inferInstanceAs (QuasiSeparated (pullback.snd M.toBase _))
  haveI : CompactSpace (M.toBase.fiber (s (IsLocalRing.closedPoint L))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (M.toBase.fiberToSpecResidueField _)
  haveI : QuasiSeparatedSpace (M.toBase.fiber (s (IsLocalRing.closedPoint L))) :=
    quasiSeparatedSpace_of_quasiSeparated
      (M.toBase.fiberToSpecResidueField _)
  obtain ⟨a, ha⟩ := Stacks.AlgebraicGeometry.exists_specMap_fromSpecResidueField_eq
    (α := s) (x := s (IsLocalRing.closedPoint L)) rfl
  letI : Algebra ((Spec (.of R)).residueField (s (IsLocalRing.closedPoint L))) L :=
    a.hom.toAlgebra
  have hmap : Spec.map a =
      Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (.of R)).residueField (s (IsLocalRing.closedPoint L))) L)) := by
    congr 1
  let g : pullback M.toBase s ⟶ M.toBase.fiber (s (IsLocalRing.closedPoint L)) :=
    pullback.lift (pullback.fst M.toBase s) (pullback.snd M.toBase s ≫ Spec.map a) (by
      calc pullback.fst M.toBase s ≫ M.toBase
          = pullback.snd M.toBase s ≫ s := pullback.condition
        _ = pullback.snd M.toBase s ≫ Spec.map a ≫
            (Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L)) := by
            rw [ha]
        _ = (pullback.snd M.toBase s ≫ Spec.map a) ≫
            (Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L)) :=
          (Category.assoc _ _ _).symm)
  have hg1 : g ≫ pullback.fst M.toBase
      ((Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))) =
      pullback.fst M.toBase s := pullback.lift_fst _ _ _
  have hg2 : g ≫ M.toBase.fiberToSpecResidueField (s (IsLocalRing.closedPoint L)) =
      pullback.snd M.toBase s ≫ Spec.map a := pullback.lift_snd _ _ _
  have H : IsPullback g (pullback.snd M.toBase s)
      (M.toBase.fiberToSpecResidueField (s (IsLocalRing.closedPoint L)))
      (Spec.map a) := by
    have h2 : IsPullback (pullback.fst M.toBase
        ((Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))))
        (pullback.snd M.toBase ((Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))))
        M.toBase ((Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))) :=
      IsPullback.of_hasPullback _ _
    have houter : IsPullback (g ≫ pullback.fst M.toBase
        ((Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))))
        (pullback.snd M.toBase s) M.toBase
        (Spec.map a ≫ (Spec (.of R)).fromSpecResidueField (s (IsLocalRing.closedPoint L))) := by
      rw [hg1, ha]
      exact IsPullback.of_hasPullback _ _
    exact (IsPullback.paste_horiz_iff h2 hg2).mp houter
  have H' : IsPullback g (pullback.snd M.toBase s)
      (M.toBase.fiberToSpecResidueField (s (IsLocalRing.closedPoint L)))
      (Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (.of R)).residueField (s (IsLocalRing.closedPoint L))) L))) :=
    hmap ▸ H
  letI : (pullback M.toBase s).Over (Spec (.of L)) := ⟨pullback.snd M.toBase s⟩
  have hsub := (TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback
    (R := ((Spec (.of R)).residueField (s (IsLocalRing.closedPoint L)))) (R' := L)
    (X := M.toBase.fiber (s (IsLocalRing.closedPoint L))) (Y := pullback M.toBase s)
    (g := g) H' (SheafOfModules.unit (M.toBase.fiber (s (IsLocalRing.closedPoint L))).ringCatSheaf)
    1).mpr ((Scheme.Modules.subsingleton_cohomology_congr
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso
        (M.toBase.fiberι (s (IsLocalRing.closedPoint L)))) 1).mp (h _))
  refine (Scheme.Modules.subsingleton_cohomology_congr
    ((Scheme.Modules.pullbackComp g
      (M.toBase.fiberι (s (IsLocalRing.closedPoint L)))).app
        (SheafOfModules.unit M.total.ringCatSheaf) ≪≫
      eqToIso (congrArg (fun h => (Scheme.Modules.pullback h).obj
        (SheafOfModules.unit M.total.ringCatSheaf)) hg1) ≪≫
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso
        (pullback.fst M.toBase s)) 1).mp ?_
  exact (Scheme.Modules.subsingleton_cohomology_congr
    ((Scheme.Modules.pullback g).mapIso
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso
        (M.toBase.fiberι (s (IsLocalRing.closedPoint L))))) 1).mpr hsub

end PbModel

/-- A proper at-worst-nodal model of the projective line over a discrete valuation ring is a
prestable family of genus zero: its special fibre is a geometrically connected nodal curve of
arithmetic genus zero, the genus being constant in the flat proper family with generic fibre
`ℙ¹_K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_model_prestable"]
theorem projectiveLineModelPrestableGenusZero {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : TauCeti.Model R K (projectiveLine K) (projectiveLine K ↘ Spec (.of K)))
    [M.IsProper] (hnodal : AtWorstNodalOfRelativeDimensionOne M.toBase) :
    PrestableFamily M.toBase ∧ GenusZero M.toBase := by
  haveI : AlgebraicGeometry.IsReduced M.total :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced hnodal
  haveI : Stacks.AlgebraicGeometry.IsNormal (Spec (.of R)) :=
    Stacks.AlgebraicGeometry.isNormal_spec_of_isDiscreteValuationRing R
  have hgeo := pbModel_geometricallyConnected M hnodal
  have hpres : PrestableFamily M.toBase :=
    { toIsProper := inferInstance, toGeometricallyConnected := hgeo,
      atWorstNodalOfRelativeDimensionOne := hnodal }
  haveI := hpres
  exact ⟨hpres, pbModel_genusZero M (fun t => by
    letI : (M.toBase.fiber t).Over (Spec (.of ((Spec (.of R)).residueField t))) :=
      ⟨M.toBase.fiberToSpecResidueField t⟩
    exact pbModel_fiber_subsingleton_one M hnodal t)⟩

end HodgeAtoms.Stack



