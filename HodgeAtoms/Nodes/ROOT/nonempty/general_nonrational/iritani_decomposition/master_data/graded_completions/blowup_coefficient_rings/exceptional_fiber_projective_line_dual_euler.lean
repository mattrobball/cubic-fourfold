module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_dual_free_rank_two
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.AlgebraicGeometry.AffineScheme

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.BlowupCoefficientRings

/-- Over any field `K`, for **every** isomorphism `a1` over `Spec K` from projective space
`ℙ(Fin 2; Spec K)` (with its structure morphism `ProjectiveSpace.toBase`) to the projective
bundle `P(D)` of the dual `D` of the free rank-two sheaf, the dual of the pullback of the
tautological bundle `𝒪(1)` on `P(D)` along `a1` has Euler degree `-1`. The proof builds one
specific comparison `e` from the TauCeti projective line (standard-basis comparison,
coefficient comparison from `Γ(Spec K, ⊤)` to `K`, and the affine basis comparison for `D`),
proves `e` lies over `Spec K` and that the dual of `e`-pullback of `𝒪(1)` has degree `-1`,
then transports along `e.hom ≫ a1.inv.left`, whose composite with `a1.hom.left` is `e.hom`. -/
@[blueprint "exceptional_fiber_projective_line_dual_euler"]
theorem exceptionalFiberProjectiveLineDualEuler {K : Type} [Field K]
    (a1 : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))) ≅
      Over.mk (exceptionalFiberDualFreeRankTwo K).projectiveBundleπ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback a1.hom.left).obj
        (HodgeAtoms.Stack.schemeTautologicalO1
          ⟨exceptionalFiberDualFreeRankTwo K, inferInstance⟩)).dual) = -1 := by
  classical
  let S : Scheme := Spec (CommRingCat.of K)
  let D : S.Modules := exceptionalFiberDualFreeRankTwo K
  have : D.IsQuasicoherent := inferInstance
  -- A basis of the global sections of `D`, transported from the free basis along
  -- `dualFreeIso` (the pattern of `canonicalProjectiveSpaceBundleComparison`).
  set b : Module.Basis (Fin 2) Γ(S, ⊤) Γ(D, ⊤) := by
    let d := TauCeti.SheafOfModules.dualFreeIso (R := S.sheaf) (Fin 2)
    let ev := (SheafOfModules.evaluation S.ringCatSheaf (op (⊤ : S.Opens))).mapIso d.symm
    let free : S.Modules := SheafOfModules.free (R := S.ringCatSheaf) (Fin 2)
    let freeBasis : Module.Basis (Fin 2) Γ(S, ⊤) Γ(free, ⊤) :=
      TauCeti.SheafOfModules.freeBasis (R := S.sheaf) (Fin 2) (op ⊤)
    let dualSections : Γ(free, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(D, ⊤) := ev.toLinearEquiv
    exact freeBasis.map dualSections
  -- The coefficient comparison `γ : Γ(S, ⊤) ≃+* K`, as an explicit `Proj.mapIso`.
  set γ : Γ(S, ⊤) ≃+* K :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv with hγ
  set E := MvPolynomial.mapEquiv (Fin 2) γ with hE
  set fΓK : MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) K :=
    ⟨E.toRingHom, fun h => (MvPolynomial.IsHomogeneous.map h γ.toRingHom)⟩ with hfΓK
  set gKG : MvPolynomial.homogeneousSubmodule (Fin 2) K →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤) :=
    ⟨E.symm.toRingHom, fun h => (MvPolynomial.IsHomogeneous.map h γ.symm.toRingHom)⟩ with hgKG
  set e2 : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) :=
    Proj.mapIso fΓK gKG E.apply_symm_apply E.symm_apply_apply with he2
  set e1 : TauCeti.AlgebraicGeometry.projectiveLine K ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
    (HodgeAtoms.basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))).symm with he1
  set e3 : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) ≅ D.projectiveBundle :=
    HodgeAtoms.affineBundleBasisComparison S D (Fin 2) b with he3
  set e : TauCeti.AlgebraicGeometry.projectiveLine K ≅ D.projectiveBundle :=
    e1 ≪≫ e2 ≪≫ e3 with hedef
  set O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf D.projectiveBundle :=
    HodgeAtoms.Stack.schemeTautologicalO1 ⟨D, inferInstance⟩ with hO1
  -- Affine step: pullback of `𝒪(1)` along the affine basis comparison is `𝒪(1)` on the
  -- polynomial `Proj` over `Γ(S, ⊤)`.
  obtain ⟨iAff⟩ := HodgeAtoms.affineBundleBasisComparison_pullback_schemeTautologicalO1
    (T := S) D (Fin 2) b
  -- Coefficient step: pullback of `𝒪(1)` along the coefficient comparison.
  have key : ∀ (f : MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) K)
      (g : MvPolynomial.homogeneousSubmodule (Fin 2) K →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤))
      (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f),
      Nonempty ((Scheme.Modules.pullback (Proj.mapIso f g hfg hgf).hom).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
    intro f g hfg hgf
    rw [Proj.mapIso_hom]
    obtain ⟨inv, hinv₁, hinv₂⟩ := Proj.isIso_pullbackTwistingSheafMap f _
      (fun i => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X _ i))
      (AlgebraicGeometry.Proj.iSup_basicOpen_X_eq_top _ _) 1
    exact ⟨⟨_, inv, hinv₁, hinv₂⟩⟩
  have hCoeff : Nonempty ((Scheme.Modules.pullback e2.hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) :=
    key fΓK gKG E.apply_symm_apply E.symm_apply_apply
  obtain ⟨iCoeff⟩ := hCoeff
  -- Basis step in the inverse direction, from `basisProjComparison_pullback_twistingSheaf`.
  obtain ⟨iBasis⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.basisProjComparison_pullback_twistingSheaf
      K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2)) 1
  have hBasisInv : Nonempty ((Scheme.Modules.pullback
        (HodgeAtoms.basisProjComparison K (Fin 2 → K) (Fin 2)
          (Pi.basisFun K (Fin 2))).inv).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1) :=
    ⟨(Scheme.Modules.pullback _).mapIso iBasis.symm ≪≫
      (Scheme.Modules.pullbackComp _ _).app _ ≪≫
      eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj _)
        (Iso.inv_hom_id (HodgeAtoms.basisProjComparison K (Fin 2 → K) (Fin 2)
          (Pi.basisFun K (Fin 2))))) ≪≫
      (Scheme.Modules.pullbackId _).app _⟩
  obtain ⟨iBasisInv⟩ := hBasisInv
  -- Assemble the pullback along the composite `e`.
  have hsplit : (Scheme.Modules.pullback e.hom).obj O1.obj ≅
      (Scheme.Modules.pullback e1.hom).obj ((Scheme.Modules.pullback e2.hom).obj
        ((Scheme.Modules.pullback e3.hom).obj O1.obj)) := by
    have hhom : e.hom = e1.hom ≫ e2.hom ≫ e3.hom := by simp [hedef]
    rw [hhom]
    have step1 : (Scheme.Modules.pullback ((e1.hom ≫ e2.hom) ≫ e3.hom)).obj O1.obj ≅
        (Scheme.Modules.pullback (e1.hom ≫ e2.hom)).obj
          ((Scheme.Modules.pullback e3.hom).obj O1.obj) :=
      ((Scheme.Modules.pullbackComp (e1.hom ≫ e2.hom) e3.hom).app O1.obj).symm
    have step2 : (Scheme.Modules.pullback (e1.hom ≫ e2.hom)).obj
          ((Scheme.Modules.pullback e3.hom).obj O1.obj) ≅
        (Scheme.Modules.pullback e1.hom).obj ((Scheme.Modules.pullback e2.hom).obj
          ((Scheme.Modules.pullback e3.hom).obj O1.obj)) :=
      ((Scheme.Modules.pullbackComp e1.hom e2.hom).app
        ((Scheme.Modules.pullback e3.hom).obj O1.obj)).symm
    exact step1 ≪≫ step2
  -- The degree for the specific comparison `e`.
  have hdeg_e : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj O1).dual) = -1 := by
    set L : TauCeti.AlgebraicGeometry.InvertibleSheaf
        (TauCeti.AlgebraicGeometry.projectiveLine K) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj O1 with hL
    have hLobj : Nonempty (L.obj ≅
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K
          (Fin 2 → K)) 1) :=
      ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e.hom O1) ≪≫
        hsplit ≪≫
        (Scheme.Modules.pullback e1.hom).mapIso
          ((Scheme.Modules.pullback e2.hom).mapIso iAff ≪≫ iCoeff) ≪≫ iBasisInv⟩
    have hdeg1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K L = 1 :=
      (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff K L 1).1 hLobj
    have h := TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_inv K
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk] at h
    simp only [TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at h
    rw [hdeg1] at h
    exact h
  -- Over-`S` equation for the affine step `e3`, from the landed comparison lemma.
  have he3π : e3.hom ≫ D.projectiveBundleπ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) ≫
        (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)).isoSpec.inv ≫
          (⊤ : S.Opens).ι :=
    HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ D (Fin 2) b
  -- The degree-zero coefficient ring hom of `fΓK` is `γ`.
  have hcoeffeq : MvPolynomial.constantCoeff.comp (fΓK.toRingHom.comp MvPolynomial.C) =
      γ.toRingHom := by
    ext x
    simp [hfΓK, hE]
  -- Over-`S` equation for the coefficient step `e2`.
  have he2π : e2.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) Γ(S, ⊤)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom γ.toRingHom) := by
    have h := Proj.map_toSpecCoeff_polynomial fΓK
      (HomogeneousIdeal.irrelevant_le_map_of_surjective fΓK
        (fun y => ⟨gKG y, E.apply_symm_apply y⟩))
    rw [hcoeffeq] at h
    have he2hom : e2.hom = Proj.map fΓK
        (HomogeneousIdeal.irrelevant_le_map_of_surjective fΓK
          (fun y => ⟨gKG y, E.apply_symm_apply y⟩)) :=
      Proj.mapIso_hom _ _ _ _
    rw [he2hom]
    exact h
  -- The top-chart identification composed with `Spec.map γ` is the identity of `S`:
  -- `isoSpec.inv ≫ ι` is `Spec.map` of the inverse `ΓSpecIso`.
  have htopι : (⊤ : S.Opens).ι ≫ S.toSpecΓ =
      (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)).isoSpec.hom := by
    rw [IsAffineOpen.isoSpec_hom]
    exact Scheme.Opens.toSpecΓ_top.symm
  have hγhom : CommRingCat.ofHom γ.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    have h1 : γ.toRingHom = (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom :=
      Iso.commRingCatIsoToRingEquiv_toRingHom _
    rw [h1, CommRingCat.ofHom_hom]
  have hmid : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
      (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)).isoSpec.inv ≫
        (⊤ : S.Opens).ι = 𝟙 S := by
    apply (cancel_mono S.toSpecΓ).mp
    have step : (Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)).isoSpec.inv ≫
          (⊤ : S.Opens).ι) ≫ S.toSpecΓ =
        Spec.map (CommRingCat.ofHom γ.toRingHom) := by
      simp only [Category.assoc]
      rw [htopι, Iso.inv_hom_id, Category.comp_id]
    rw [step, Category.id_comp, hγhom, ← Scheme.isoSpec_Spec_hom]
    exact Scheme.isoSpec_hom _
  -- Over-`S` equation for the basis step `e1`: its inverse-direction `Proj.map` lies over
  -- the coefficient ring because the basis equivalence fixes the scalars.
  set eb := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2)) with heb
  set gSym : MvPolynomial.homogeneousSubmodule (Fin 2) K →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) :=
    ⟨eb.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
        (Pi.basisFun K (Fin 2)) _ _).1
        (by simpa [heb, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩ with hgSymdef
  have hgSymSurj : Function.Surjective gSym :=
    fun y => ⟨eb y, AlgEquiv.symm_apply_apply _ _⟩
  have hgSymIrr : HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) K)).map gSym :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective gSym hgSymSurj
  have he1map : e1.hom = Proj.map gSym hgSymIrr := Proj.mapIso_inv _ _ _ _
  have hR : ∀ r : K, gSym.gradedZeroRingHom
        (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin 2) K 0) r) =
      algebraMap K (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) 0) r := by
    intro r
    apply Subtype.ext
    erw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap]
    exact AlgEquiv.commutes eb.symm r
  have he1TC : e1.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
      TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K) := by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, he1map]
    exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) gSym hgSymIrr hR
  -- The specific comparison `e` lies over `Spec K`.
  have heS : e.hom ≫ D.projectiveBundleπ =
      TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K) := by
    have hhom : e.hom = e1.hom ≫ e2.hom ≫ e3.hom := by simp [hedef]
    rw [hhom]
    simp only [Category.assoc]
    rw [he3π,
      ← Category.assoc e2.hom _
        ((affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top S⟩ : S.affineOpens)).isoSpec.inv ≫
          (⊤ : S.Opens).ι),
      he2π, Category.assoc, hmid, Category.comp_id]
    exact he1TC
  -- Transport along `φ = e.hom ≫ a1.inv.left`; composing with `a1.hom.left` cancels to `e.hom`.
  set φ := e.hom ≫ a1.inv.left with hφdef
  have ha1w : a1.hom.left ≫ D.projectiveBundleπ = ProjectiveSpace.toBase (Fin 2) S := a1.hom.w
  have hφcomp : φ ≫ a1.hom.left = e.hom := by
    rw [hφdef, Category.assoc, ← CategoryTheory.Over.comp_left, Iso.inv_hom_id]
    exact Category.comp_id _
  have hφS : φ ≫ ((Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left ↘
        Spec (CommRingCat.of K)) =
      TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K) := by
    have hbase : ((Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left ↘
        Spec (CommRingCat.of K)) = ProjectiveSpace.toBase (Fin 2) S :=
      CategoryTheory.OverClass.fromOver_over _
    have hinvbase : a1.inv.left ≫ ProjectiveSpace.toBase (Fin 2) S = D.projectiveBundleπ := by
      calc a1.inv.left ≫ ProjectiveSpace.toBase (Fin 2) S
          = a1.inv.left ≫ (a1.hom.left ≫ D.projectiveBundleπ) :=
            congrArg (fun x => a1.inv.left ≫ x) ha1w.symm
        _ = D.projectiveBundleπ := by
            rw [← Category.assoc, ← CategoryTheory.Over.comp_left, Iso.inv_hom_id,
              CategoryTheory.Over.id_left, Category.id_comp]
    rw [hbase, hφdef]
    simp only [Category.assoc]
    rw [hinvbase]
    exact heS
  haveI : IsIso φ := by
    rw [hφdef]
    infer_instance
  set L1 : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback a1.hom.left).obj O1 with hL1
  have hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback φ).obj L1) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj O1) := by
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible _).ι.mapIso
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackCompIsoOfEq hφcomp).app O1)⟩
  have htrans := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso φ hφS
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk L1.dual)
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hmk,
    TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at htrans
  exact htrans.symm.trans hdeg_e

end HodgeAtoms.BlowupCoefficientRings
