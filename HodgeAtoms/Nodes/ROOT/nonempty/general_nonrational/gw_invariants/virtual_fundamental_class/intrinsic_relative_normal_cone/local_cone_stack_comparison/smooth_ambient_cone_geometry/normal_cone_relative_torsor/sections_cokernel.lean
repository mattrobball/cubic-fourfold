module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import StacksFrontier.AlgebraicGeometry.Thickenings.PicardSequence
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleSectionsBaseChange

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

/-- On every open of `P`, the absolute differential map `tq` kills the pullback of functions from
`P` along a smooth morphism `q : P' ⟶ P`, assuming this holds on all affine charts in the form of
`hB3`. -/
theorem tq_app_d_q_app_eq_zero
    {P P' : Scheme.{0}} (q : P' ⟶ P) (Ωq : P'.Modules)
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (hB3 : ∀ (V : P.affineOpens) (Q : P'.affineOpens) (hVQ : Q.1 ≤ q ⁻¹ᵁ V.1),
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
      ∃ ε : Γ(Ωq, Q.1) ≃ₗ[Γ(P', Q.1)] KaehlerDifferential Γ(P, V.1) Γ(P', Q.1),
        ∀ b : Γ(P', Q.1),
          ε (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d b)) =
            KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b)
    (W : P.Opens) (a : Γ(P, W)) :
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    tq.app (q ⁻¹ᵁ W) ((P'.universalDerivation (ULift.{0} ℤ)).d (q.app W a)) = 0 := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  refine TopCat.Presheaf.IsSheaf.section_ext (F := Ωq.presheaf) Ωq.isSheaf ?_
  intro y hy
  change q y ∈ W at hy
  obtain ⟨_, ⟨Vopen, hVaff, rfl⟩, hqV, hVW⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open hy W.2
  let V : P.affineOpens := ⟨Vopen, hVaff⟩
  obtain ⟨_, ⟨Qopen, hQaff, rfl⟩, hyQ, hQV⟩ :=
    P'.isBasis_affineOpens.exists_subset_of_mem_open
      (show y ∈ q ⁻¹ᵁ V.1 from hqV) (q ⁻¹ᵁ V.1).2
  let Q : P'.affineOpens := ⟨Qopen, hQaff⟩
  have hVQ : Q.1 ≤ q ⁻¹ᵁ V.1 := hQV
  have hQW : Q.1 ≤ q ⁻¹ᵁ W := hQV.trans (q.preimage_mono hVW)
  refine ⟨Q.1, hQW, hyQ, ?_⟩
  rw [map_zero]
  rw [← Scheme.Modules.Hom.naturality_apply tq (homOfLE hQW)
    ((P'.universalDerivation (ULift.{0} ℤ)).d (q.app W a))]
  have hdmap : (P'.relativeDifferentials (ULift.{0} ℤ)).presheaf.map (homOfLE hQW).op
        ((P'.universalDerivation (ULift.{0} ℤ)).d (q.app W a)) =
      (P'.universalDerivation (ULift.{0} ℤ)).d
        (P'.presheaf.map (homOfLE hQW).op (q.app W a)) := by
    exact ((P'.universalDerivation (ULift.{0} ℤ)).d_map
      (X := op (q ⁻¹ᵁ W)) (Y := (op Q.1 : (P'.Opens)ᵒᵖ))
      (homOfLE hQW).op (q.app W a)).symm
  rw [hdmap]
  have hq_restrict :
      P'.presheaf.map (homOfLE hQW).op (q.app W a) =
        q.appLE V.1 Q.1 hVQ (P.presheaf.map (homOfLE hVW).op a) := by
    have hmap := Scheme.Hom.map_appLE (f := q) (e := hVQ) (i := (homOfLE hVW).op)
    have h1 := congrArg
      (fun f : Γ(P, W) ⟶ Γ(P', Q.1) => f.hom a) hmap
    rw [CommRingCat.comp_apply] at h1
    simp only [AlgebraicGeometry.Scheme.Hom.appLE] at h1
    exact h1.symm
  rw [hq_restrict]
  letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
  obtain ⟨ε, hε⟩ := hB3 V Q hVQ
  refine ε.injective ?_
  rw [hε (q.appLE V.1 Q.1 hVQ (P.presheaf.map (homOfLE hVW).op a)), map_zero]
  have hbmap :
      (algebraMap Γ(P, V.1) Γ(P', Q.1)) (P.presheaf.map (homOfLE hVW).op a) =
        q.appLE V.1 Q.1 hVQ (P.presheaf.map (homOfLE hVW).op a) := by
    rw [RingHom.algebraMap_toAlgebra]
  rw [← hbmap]
  exact (KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1)).map_algebraMap _

/-- If the absolute derivation `tq` kills pullbacks from `P` on every open, then the map `θ`
built from the ordinary conormal differential and `tq` is killed by the conormal square map. -/
theorem conormalSquareMap_comp_theta_eq_zero
    {P P' U U' : Scheme.{0}} (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] (eq : i' ≫ q = h ≫ i)
    (Ωq : P'.Modules)
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (θ : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ωq)
    (hθ : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      θ = (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose ≫
        (Scheme.Modules.pullback i').map tq)
    (hB4 : ∀ (W : P.Opens) (a : Γ(P, W)),
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      tq.app (q ⁻¹ᵁ W) ((P'.universalDerivation (ULift.{0} ℤ)).d (q.app W a)) = 0) :
    conormalSquareMap eq ≫ θ = 0 := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  refine HodgeAtoms.conormalPullback_hom_ext
    (φ := conormalSquareMap eq ≫ θ) (ψ := 0) ?_
  intro V g
  have ha : Scheme.Modules.Hom.app i.ker.sheafι V g ∈ i.ker.sections V :=
    Scheme.IdealSheafData.sheafι_app_mem i.ker V g
  have hle : i.ker.comap q ≤ i'.ker :=
    Scheme.IdealSheafData.comap_le_ker_of_le_ker eq le_rfl
  have hmem' : q.app V (Scheme.Modules.Hom.app i.ker.sheafι V g) ∈
      i'.ker.sections (q ⁻¹ᵁ V) :=
    Scheme.IdealSheafData.sections_mono hle (q ⁻¹ᵁ V)
      (Scheme.IdealSheafData.app_mem_sections_comap i.ker q ha)
  let g' := i'.ker.sectionMk (q.app V (Scheme.Modules.Hom.app i.ker.sheafι V g)) hmem'
  have hg : Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V) g' =
      q.appLE V (q ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V g) := by
    dsimp only [g']
    rw [Scheme.IdealSheafData.sheafι_app_sectionMk, Scheme.Hom.appLE_eq_app]
  have heq : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (q ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage h i V, ← eq, Scheme.Hom.comp_preimage i' q V]
  change Scheme.Modules.Hom.app θ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
    (Scheme.Modules.Hom.app (conormalSquareMap eq) (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
          (i.pullbackSections i.ker.sheaf V g)))) = 0
  rw [HodgeAtoms.conormalSquareMap_app_class eq V (q ⁻¹ᵁ V) le_rfl g g' hg heq.le]
  let y2 : Γ(i'.conormal.obj, i' ⁻¹ᵁ (q ⁻¹ᵁ V)) :=
    Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ (q ⁻¹ᵁ V))
      (i'.pullbackSections i'.ker.sheaf (q ⁻¹ᵁ V) g')
  have hy1 :
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (i'.pullbackSectionsLE i'.ker.sheaf (q ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) heq.le g') =
      (Scheme.Modules.presheaf i'.conormal.obj).map (eqToHom heq).op y2 := by
    dsimp only [y2]
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    rw [show homOfLE heq.le = eqToHom heq from Subsingleton.elim _ _]
    exact Scheme.Modules.Hom.naturality_apply i'.conormalObjIsoPullbackKer.inv (eqToHom heq)
      (i'.pullbackSections i'.ker.sheaf (q ⁻¹ᵁ V) g')
  rw [hy1]
  rw [Scheme.Modules.Hom.naturality_apply θ (eqToHom heq) y2]
  have hzero2 : Scheme.Modules.Hom.app θ (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) y2 = 0 := by
    dsimp only [y2]
    rw [hθ]
    change (ConcreteCategory.hom (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullback i').map tq) (i' ⁻¹ᵁ (q ⁻¹ᵁ V))))
      ((ConcreteCategory.hom (Scheme.Modules.Hom.app
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose
        (i' ⁻¹ᵁ (q ⁻¹ᵁ V))))
        ((ConcreteCategory.hom (Scheme.Modules.Hom.app
          i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ (q ⁻¹ᵁ V))))
          (i'.pullbackSections i'.ker.sheaf (q ⁻¹ᵁ V) g'))) = 0
    rw [HodgeAtoms.Stack.ordinaryConormalDifferential_app_pullbackSections
      (R := CommRingCat.of (ULift.{0} ℤ)) i' (q ⁻¹ᵁ V) g']
    rw [Scheme.Hom.pullbackSections_naturality (g := i')
      (M := P'.relativeDifferentials (ULift.{0} ℤ)) (U := q ⁻¹ᵁ V) (N := Ωq) tq
        ((P'.universalDerivation (ULift.{0} ℤ)).d
          (Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V) g'))]
    rw [hg, Scheme.Hom.appLE_eq_app,
      hB4 V (Scheme.Modules.Hom.app i.ker.sheafι V g), map_zero]
  rw [hzero2, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On one affine chart, `θ` is surjective and every kernel section lifts along the conormal
square map. -/
theorem local_theta_surjective_and_ker_lift
    {P P' U U' : Scheme.{0}} (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] (eq : i' ≫ q = h ≫ i)
    (Ωq : P'.Modules) [Ωq.IsQuasicoherent]
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (θ : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ωq)
    (hθ : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      θ = (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose ≫
        (Scheme.Modules.pullback i').map tq)
    (V : P.affineOpens) (Q : P'.affineOpens) (hVQ : Q.1 ≤ q ⁻¹ᵁ V.1)
    (ε : letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
      Γ(Ωq, Q.1) ≃ₗ[Γ(P', Q.1)] KaehlerDifferential Γ(P, V.1) Γ(P', Q.1))
    (hε : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
      ∀ b : Γ(P', Q.1),
        ε (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d b)) =
          KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b) :
    Function.Surjective (fun s : Γ(i'.conormal.obj, i' ⁻¹ᵁ Q.1) =>
        Scheme.Modules.Hom.app θ (i' ⁻¹ᵁ Q.1) s) ∧
      ∀ y : Γ(i'.conormal.obj, i' ⁻¹ᵁ Q.1),
        Scheme.Modules.Hom.app θ (i' ⁻¹ᵁ Q.1) y = 0 →
        ∃ s : Γ((Scheme.Modules.pullback h).obj i.conormal.obj, i' ⁻¹ᵁ Q.1),
          Scheme.Modules.Hom.app (conormalSquareMap eq) (i' ⁻¹ᵁ Q.1) s = y := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
  let O : U'.Opens := i' ⁻¹ᵁ Q.1
  have hVaff : IsAffineOpen V.1 := V.2
  have hQaff : IsAffineOpen Q.1 := Q.2
  letI : Module Γ(U', O) Γ(i'.conormal.obj, O) :=
    inferInstanceAs (Module Γ(U', O) Γ((i'.conormal.obj : U'.Modules), O))
  have hOV : IsAffineOpen (i ⁻¹ᵁ V.1) := hVaff.preimage i
  have hOQ : IsAffineOpen O := hQaff.preimage i'
  have hO : O ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V.1) := by
    change i' ⁻¹ᵁ Q.1 ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V.1)
    rw [← Scheme.Hom.comp_preimage h i V.1, ← eq, Scheme.Hom.comp_preimage i' q V.1]
    exact i'.preimage_mono hVQ
  letI : Algebra Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1) := (i.app V.1).hom.toAlgebra
  letI : Algebra Γ(P', Q.1) Γ(U', O) := (i'.app Q.1).hom.toAlgebra
  letI : Algebra Γ(U, i ⁻¹ᵁ V.1) Γ(U', O) := (h.appLE (i ⁻¹ᵁ V.1) O hO).hom.toAlgebra
  letI : Algebra Γ(P, V.1) Γ(U', O) :=
    (q.appLE V.1 Q.1 hVQ ≫ i'.app Q.1).hom.toAlgebra
  haveI : IsScalarTower Γ(P, V.1) Γ(P', Q.1) Γ(U', O) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAC : i.app V.1 ≫ h.appLE (i ⁻¹ᵁ V.1) O hO =
      q.appLE V.1 Q.1 hVQ ≫ i'.app Q.1 := by
    rw [Scheme.Hom.app_eq_appLE (f := i) (U := V.1),
      Scheme.Hom.app_eq_appLE (f := i') (U := Q.1)]
    rw [Scheme.Hom.appLE_comp_appLE (f := h) (g := i)]
    rw [Scheme.Hom.appLE_comp_appLE (f := i') (g := q)]
    exact Scheme.Hom.congr_appLE (h ≫ i) eq.symm V.1 O _ _
  haveI : IsScalarTower Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1) Γ(U', O) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      have h := congrArg (fun f : Γ(P, V.1) ⟶ Γ(U', O) => f.hom a) hAC
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
      exact h.symm)
  have hC : Function.Surjective (algebraMap Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Stacks.Thickenings.app_surjective_of_isClosedImmersion i inferInstance V
  have hB : Function.Surjective (algebraMap Γ(P', Q.1) Γ(U', O)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Stacks.Thickenings.app_surjective_of_isClosedImmersion i' inferInstance Q
  haveI : Algebra.FormallyEtale Γ(U, i ⁻¹ᵁ V.1) Γ(U', O) := by
    haveI : TauCeti.AlgebraicGeometry.FormallyEtale h :=
      TauCeti.AlgebraicGeometry.FormallyEtale.of_etale h
    exact Scheme.Hom.formallyEtale_appLE h hOV hOQ hO
  let I : Ideal Γ(P, V.1) := RingHom.ker (algebraMap Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1))
  let J : Ideal Γ(P', Q.1) := RingHom.ker (algebraMap Γ(P', Q.1) Γ(U', O))
  have hI_mem : ∀ a : Γ(P, V.1), a ∈ I ↔ a ∈ i.ker.sections V.1 := by
    intro a
    change a ∈ RingHom.ker (algebraMap Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1)) ↔ _
    rw [Scheme.IdealSheafData.sections_eq_ideal i.ker V, Scheme.Hom.ker_apply i V,
      RingHom.algebraMap_toAlgebra]
  have hJ_mem : ∀ j : Γ(P', Q.1), j ∈ J ↔ j ∈ i'.ker.sections Q.1 := by
    intro j
    change j ∈ RingHom.ker (algebraMap Γ(P', Q.1) Γ(U', O)) ↔ _
    rw [Scheme.IdealSheafData.sections_eq_ideal i'.ker Q, Scheme.Hom.ker_apply i' Q,
      RingHom.algebraMap_toAlgebra]
  let cl (j : Γ(P', Q.1)) (hj : j ∈ J) : Γ(i'.conormal.obj, O) :=
    Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv O
      (i'.pullbackSections i'.ker.sheaf Q.1
        (i'.ker.sectionMk j ((hJ_mem j).mp hj)))
  have hcl_add : ∀ (j₁ j₂ : Γ(P', Q.1)) (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J),
      cl (j₁ + j₂) (J.add_mem hj₁ hj₂) = cl j₁ hj₁ + cl j₂ hj₂ := by
    intro j₁ j₂ hj₁ hj₂
    dsimp only [cl]
    have hsec : i'.ker.sectionMk (j₁ + j₂) ((hJ_mem (j₁ + j₂)).mp (J.add_mem hj₁ hj₂)) =
        i'.ker.sectionMk j₁ ((hJ_mem j₁).mp hj₁) +
          i'.ker.sectionMk j₂ ((hJ_mem j₂).mp hj₂) := by
      rw [Scheme.IdealSheafData.sectionMk_add]
    rw [hsec]
    simp only [map_add]
  have hcl_smul : ∀ (b j : Γ(P', Q.1)) (hj : j ∈ J),
      cl (b * j) (J.mul_mem_left b hj) =
        algebraMap Γ(P', Q.1) Γ(U', O) b • cl j hj := by
    intro b j hj
    dsimp only [cl]
    have hsec : i'.ker.sectionMk (b * j) ((hJ_mem (b * j)).mp (J.mul_mem_left b hj)) =
        b • i'.ker.sectionMk j ((hJ_mem j).mp hj) := by
      rw [Scheme.IdealSheafData.smul_sectionMk]
    rw [hsec, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    rfl
  have hcl_zero : cl 0 J.zero_mem = 0 := by
    dsimp only [cl]
    have hsec : i'.ker.sectionMk 0 ((hJ_mem 0).mp J.zero_mem) = 0 := by
      apply i'.ker.sheafι_app_injective Q.1
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
      simp
    rw [hsec]
    simp
  let S : Ideal Γ(P', Q.1) :=
    { carrier := { j | ∃ (hj : j ∈ J),
        ∃ s : Γ((Scheme.Modules.pullback h).obj i.conormal.obj, O),
          Scheme.Modules.Hom.app (conormalSquareMap eq) O s = cl j hj }
      add_mem' := by
        rintro j₁ j₂ ⟨hj₁, s₁, hs₁⟩ ⟨hj₂, s₂, hs₂⟩
        refine ⟨J.add_mem hj₁ hj₂, s₁ + s₂, ?_⟩
        rw [map_add, hs₁, hs₂, hcl_add j₁ j₂ hj₁ hj₂]
      zero_mem' := by
        refine ⟨J.zero_mem, 0, ?_⟩
        rw [map_zero, hcl_zero]
      smul_mem' := by
        rintro b j ⟨hj, s, hs⟩
        refine ⟨J.mul_mem_left b hj, (algebraMap Γ(P', Q.1) Γ(U', O) b) • s, ?_⟩
        rw [Scheme.Modules.Hom.app_smul, hs]
        change (algebraMap Γ(P', Q.1) Γ(U', O) b) • cl j hj =
          cl (b * j) (J.mul_mem_left b hj)
        rw [hcl_smul b j hj]
    }
  have hJ2_le : J ^ 2 ≤ S := by
    rw [pow_two, Ideal.mul_le]
    intro r hr q hq
    refine ⟨J.mul_mem_left r hq, 0, ?_⟩
    rw [map_zero, hcl_smul r q hq]
    have hr0 : algebraMap Γ(P', Q.1) Γ(U', O) r = 0 := hr
    rw [hr0, zero_smul]
  have hI_le : I.map (algebraMap Γ(P, V.1) Γ(P', Q.1)) ≤ S := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have ha' : a ∈ i.ker.sections V.1 := (hI_mem a).mp ha
    let g := i.ker.sectionMk a ha'
    have hgval : Scheme.Modules.Hom.app i.ker.sheafι V.1 g = a :=
      Scheme.IdealSheafData.sheafι_app_sectionMk i.ker a ha'
    let b : Γ(P', Q.1) := algebraMap Γ(P, V.1) Γ(P', Q.1) a
    have hbJ : b ∈ J := by
      change algebraMap Γ(P', Q.1) Γ(U', O) b = 0
      have h1 : algebraMap Γ(P', Q.1) Γ(U', O) b =
          algebraMap Γ(P, V.1) Γ(U', O) a := by
        rw [show b = algebraMap Γ(P, V.1) Γ(P', Q.1) a from rfl]
        exact (IsScalarTower.algebraMap_apply Γ(P, V.1) Γ(P', Q.1) Γ(U', O) a).symm
      rw [h1, IsScalarTower.algebraMap_apply Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1) Γ(U', O) a]
      have ha0 : algebraMap Γ(P, V.1) Γ(U, i ⁻¹ᵁ V.1) a = 0 := ha
      rw [ha0, map_zero]
    let g' := i'.ker.sectionMk b ((hJ_mem b).mp hbJ)
    have hg : Scheme.Modules.Hom.app i'.ker.sheafι Q.1 g' =
        q.appLE V.1 Q.1 hVQ (Scheme.Modules.Hom.app i.ker.sheafι V.1 g) := by
      dsimp only [g', g, b]
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk,
        Scheme.IdealSheafData.sheafι_app_sectionMk]
      rw [RingHom.algebraMap_toAlgebra]
    refine ⟨hbJ, h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V.1) O hO
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V.1)
        (i.pullbackSections i.ker.sheaf V.1 g)), ?_⟩
    dsimp only [cl]
    rw [HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE eq V.1 Q.1 hVQ g g' hg O hO le_rfl]
    rw [Scheme.Hom.pullbackSectionsLE_self]
  have hsup_le : J ^ 2 ⊔ I.map (algebraMap Γ(P, V.1) Γ(P', Q.1)) ≤ S :=
    sup_le hJ2_le hI_le
  have hsimple : ∀ w : TensorProduct Γ(P', Q.1) Γ(U', O) Γ(i'.ker.sheaf, Q.1),
      ∃ t : Γ(i'.ker.sheaf, Q.1), w = (1 : Γ(U', O)) ⊗ₜ[Γ(P', Q.1)] t := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c t =>
      obtain ⟨b, rfl⟩ := hB c
      refine ⟨b • t, ?_⟩
      have hb1 : b • (1 : Γ(U', O)) = algebraMap Γ(P', Q.1) Γ(U', O) b := by
        rw [Algebra.smul_def, mul_one]
      have hsm := TensorProduct.smul_tmul (R := Γ(P', Q.1)) (R' := Γ(P', Q.1))
        b (1 : Γ(U', O)) t
      rw [← hb1]
      exact hsm
    | add x y hx hy =>
      obtain ⟨t₁, rfl⟩ := hx
      obtain ⟨t₂, rfl⟩ := hy
      exact ⟨t₁ + t₂, (TensorProduct.tmul_add (1 : Γ(U', O)) t₁ t₂).symm⟩
  have hpull_surj : Function.Surjective (i'.pullbackSections i'.ker.sheaf Q.1) := by
    intro z
    obtain ⟨w, hw⟩ := (i'.pullbackSectionsEquiv i'.ker.sheaf hQaff hOQ).surjective z
    obtain ⟨t, ht⟩ := hsimple w
    refine ⟨t, ?_⟩
    rw [← hw, ht, Scheme.Hom.pullbackSectionsEquiv_one_tmul]
  have hsurj_cl : ∀ y : Γ(i'.conormal.obj, O),
      ∃ (j : Γ(P', Q.1)) (hj : j ∈ J), cl j hj = y := by
    intro y
    let z : Γ((Scheme.Modules.pullback i').obj i'.ker.sheaf, O) :=
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom O y
    obtain ⟨t, ht⟩ := hpull_surj z
    refine ⟨Scheme.Modules.Hom.app i'.ker.sheafι Q.1 t,
      (hJ_mem _).mpr (Scheme.IdealSheafData.sheafι_app_mem i'.ker Q.1 t), ?_⟩
    dsimp only [cl]
    rw [Scheme.IdealSheafData.sectionMk_sheafι_app, ht]
    simpa only [Scheme.Modules.sectionsLinearEquiv_apply,
      Scheme.Modules.sectionsLinearEquiv_symm_apply] using
      (Scheme.Modules.sectionsLinearEquiv i'.conormalObjIsoPullbackKer O).symm_apply_apply y
  let eΩ : TensorProduct Γ(P', Q.1) Γ(U', O)
        (KaehlerDifferential Γ(P, V.1) Γ(P', Q.1)) ≃ₗ[Γ(U', O)]
      Γ((Scheme.Modules.pullback i').obj Ωq, O) :=
    (LinearEquiv.baseChange Γ(P', Q.1) Γ(U', O)
      (KaehlerDifferential Γ(P, V.1) Γ(P', Q.1)) Γ(Ωq, Q.1) ε.symm).trans
      (i'.pullbackSectionsEquiv Ωq hQaff hOQ)
  have htheta_cl : ∀ (j : Γ(P', Q.1)) (hj : j ∈ J),
      Scheme.Modules.Hom.app θ O (cl j hj) =
        eΩ ((1 : Γ(U', O)) ⊗ₜ[Γ(P', Q.1)]
          KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) j) := by
    intro j hj
    have hθcl : Scheme.Modules.Hom.app θ O (cl j hj) =
        i'.pullbackSections Ωq Q.1
          (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d j)) := by
      dsimp only [cl]
      rw [hθ]
      change (ConcreteCategory.hom (Scheme.Modules.Hom.app
          ((Scheme.Modules.pullback i').map tq) O))
        ((ConcreteCategory.hom (Scheme.Modules.Hom.app
          (ExistsUnique.exists
            (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose O))
          ((ConcreteCategory.hom (Scheme.Modules.Hom.app
            i'.conormalObjIsoPullbackKer.inv O))
            (i'.pullbackSections i'.ker.sheaf Q.1
              (i'.ker.sectionMk j ((hJ_mem j).mp hj))))) = _
      rw [HodgeAtoms.Stack.ordinaryConormalDifferential_app_pullbackSections
        (R := CommRingCat.of (ULift.{0} ℤ)) i' Q.1
        (i'.ker.sectionMk j ((hJ_mem j).mp hj))]
      rw [Scheme.Hom.pullbackSections_naturality (g := i')
        (M := P'.relativeDifferentials (ULift.{0} ℤ)) (U := Q.1) (N := Ωq) tq
          ((P'.universalDerivation (ULift.{0} ℤ)).d
            (Scheme.Modules.Hom.app i'.ker.sheafι Q.1
              (i'.ker.sectionMk j ((hJ_mem j).mp hj))))]
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
    rw [hθcl]
    dsimp only [eΩ]
    change i'.pullbackSections Ωq Q.1
        (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d j)) =
      (i'.pullbackSectionsEquiv Ωq hQaff hOQ)
        ((LinearEquiv.baseChange Γ(P', Q.1) Γ(U', O)
          (KaehlerDifferential Γ(P, V.1) Γ(P', Q.1)) Γ(Ωq, Q.1) ε.symm)
          ((1 : Γ(U', O)) ⊗ₜ[Γ(P', Q.1)]
            KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) j))
    rw [LinearEquiv.baseChange_tmul, Scheme.Hom.pullbackSectionsEquiv_one_tmul,
      ← hε j, LinearEquiv.symm_apply_apply]
  have hsurj_theta : Function.Surjective
      (fun s : Γ(i'.conormal.obj, O) => Scheme.Modules.Hom.app θ O s) := by
    intro z
    obtain ⟨j, hj, hDj⟩ := HodgeAtoms.exists_ker_tmul_D_eq
      (A := Γ(P, V.1)) (B := Γ(P', Q.1)) (C := Γ(U, i ⁻¹ᵁ V.1))
      (C' := Γ(U', O)) hC hB (eΩ.symm z)
    have hjJ : j ∈ J := by
      change algebraMap Γ(P', Q.1) Γ(U', O) j = 0
      exact hj
    refine ⟨cl j hjJ, ?_⟩
    change Scheme.Modules.Hom.app θ O (cl j hjJ) = z
    rw [htheta_cl j hjJ, hDj, LinearEquiv.apply_symm_apply]
  have hker_theta : ∀ y : Γ(i'.conormal.obj, O),
      Scheme.Modules.Hom.app θ O y = 0 →
      ∃ s : Γ((Scheme.Modules.pullback h).obj i.conormal.obj, O),
        Scheme.Modules.Hom.app (conormalSquareMap eq) O s = y := by
    intro y hy0
    obtain ⟨j, hj, hcl⟩ := hsurj_cl y
    have hezero : eΩ ((1 : Γ(U', O)) ⊗ₜ[Γ(P', Q.1)]
        KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) j) = 0 := by
      rw [← htheta_cl j hj, hcl, hy0]
    have hzero : (1 : Γ(U', O)) ⊗ₜ[Γ(P', Q.1)]
        KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) j = 0 := by
      refine eΩ.injective ?_
      rw [hezero, map_zero]
    have hmem := HodgeAtoms.mem_sq_sup_map_of_tmul_D_eq_zero
      (A := Γ(P, V.1)) (B := Γ(P', Q.1)) (C := Γ(U, i ⁻¹ᵁ V.1))
      (C' := Γ(U', O)) hC hB j hj hzero
    obtain ⟨hjS, s, hs⟩ := hsup_le hmem
    exact ⟨s, by rw [hs, hcl]⟩
  exact ⟨hsurj_theta, hker_theta⟩

set_option backward.isDefEq.respectTransparency false in
/-- The conormal square map followed by `θ` has `θ` as its cokernel on a smooth ambient
square. -/
theorem cokernel_of_abs_factor_and_affine_equiv
    {P P' U U' : Scheme.{0}} (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] (eq : i' ≫ q = h ≫ i)
    (Ωq : P'.Modules) [Ωq.IsQuasicoherent]
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (θ : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ωq)
    (hθ : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      θ = (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose ≫
        (Scheme.Modules.pullback i').map tq)
    (hB3 : ∀ (V : P.affineOpens) (Q : P'.affineOpens) (hVQ : Q.1 ≤ q ⁻¹ᵁ V.1),
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
      ∃ ε : Γ(Ωq, Q.1) ≃ₗ[Γ(P', Q.1)] KaehlerDifferential Γ(P, V.1) Γ(P', Q.1),
        ∀ b : Γ(P', Q.1),
          ε (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d b)) =
            KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b) :
    ∃ hfθ : conormalSquareMap eq ≫ θ = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ θ hfθ)) := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  have hfθ : conormalSquareMap eq ≫ θ = 0 :=
    conormalSquareMap_comp_theta_eq_zero i i' h q eq Ωq tq θ hθ
      (fun W a => tq_app_d_q_app_eq_zero q Ωq tq hB3 W a)
  let Good : U'.Opens → Prop := fun O =>
    ∃ (V : P.affineOpens) (Q : P'.affineOpens),
      Q.1 ≤ q ⁻¹ᵁ V.1 ∧ O = i' ⁻¹ᵁ Q.1
  have hbasis : ∀ (W : U'.Opens) (x : U'), x ∈ W →
      ∃ V : U'.Opens, V ≤ W ∧ x ∈ V ∧ Good V := by
    intro W x hx
    obtain ⟨V, Q, hVQ, hxQ, hQW⟩ :=
      exists_affineOpens_le_preimage i' q W x hx
    exact ⟨i' ⁻¹ᵁ Q.1, hQW, hxQ, V, Q, hVQ, rfl⟩
  have hsurj : ∀ (O : U'.Opens), Good O →
      Function.Surjective (fun s : Γ(i'.conormal.obj, O) =>
        Scheme.Modules.Hom.app θ O s) := by
    rintro O ⟨V, Q, hVQ, rfl⟩
    obtain ⟨ε, hε⟩ := hB3 V Q hVQ
    exact (local_theta_surjective_and_ker_lift i i' h q eq Ωq tq θ hθ
      V Q hVQ ε hε).1
  have hker : ∀ (O : U'.Opens), Good O →
      ∀ y : Γ(i'.conormal.obj, O),
        Scheme.Modules.Hom.app θ O y = 0 →
        ∃ s : Γ((Scheme.Modules.pullback h).obj i.conormal.obj, O),
          Scheme.Modules.Hom.app (conormalSquareMap eq) O s = y := by
    rintro O ⟨V, Q, hVQ, rfl⟩ y hy
    obtain ⟨ε, hε⟩ := hB3 V Q hVQ
    exact (local_theta_surjective_and_ker_lift i i' h q eq Ωq tq θ hθ
      V Q hVQ ε hε).2 y hy
  exact ⟨hfθ, (epi_and_cokernel_of_local_on_basis (conormalSquareMap eq) θ hfθ
    Good hbasis hsurj hker).2.2⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
