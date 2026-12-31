module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.twist_local_frame
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open Opposite
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

namespace HodgeAtoms

private def multByX (k : Fin 6) :
    (Proj.twistingSheaf A (-1 : ℤ) : SheafOfModules (Proj A : Scheme).ringCatSheaf) ⟶
      SheafOfModules.unit (Proj A : Scheme).ringCatSheaf :=
  let hXk : MvPolynomial.X k ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ k)
  let φApp (U : (Proj A).Opens) :
      Γ(Proj.twistingSheaf A (-1 : ℤ), U) →ₗ[Γ(Proj A, U)] Γ(Proj A, U) :=
    (Proj.sectionsLinearEquivTwistingSheafZero A U).symm.toLinearMap.comp
      (Proj.twistingSheaf.mul A U 1 (-1) (Proj.toTwistingSheaf A rfl U ⟨MvPolynomial.X k, hXk⟩))
  have hφApp_val (U : (Proj A).Opens) (s : Γ(Proj.twistingSheaf A (-1 : ℤ), U)) (x : U) :
      let := x.val.isPrime
      ((φApp U s).val x).val =
        Localization.mk (MvPolynomial.X k) (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) *
          s.val x :=
    Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x
  have hφ_nat {U V : (Proj A).Opens} (i : V ⟶ U) (s : Γ(Proj.twistingSheaf A (-1 : ℤ), U)) :
      (Proj A).presheaf.map i.op (φApp U s) =
        φApp V ((Proj.twistingSheaf A (-1 : ℤ)).presheaf.map i.op s) := by
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    exact (hφApp_val U s (i x)).trans
      (hφApp_val V ((Proj.twistingSheaf A (-1 : ℤ)).presheaf.map i.op s) x).symm
  ⟨{ app := fun U =>
       ConcreteCategory.ofHom (C := ModuleCat ((Proj A : Scheme).ringCatSheaf.obj.obj U))
         { toFun := fun s => φApp U.unop s
           map_add' := fun s t => (φApp U.unop).map_add s t
           map_smul' := fun r s => (φApp U.unop).map_smul r s }
     naturality := fun {U V} i => by
       ext s
       exact (hφ_nat i.unop s).symm }⟩

private lemma multByX_val (k : Fin 6) (U : (Proj A).Opens)
    (s : Γ(Proj.twistingSheaf A (-1 : ℤ), U)) (x : U) :
    let := x.val.isPrime
    ((((multByX k).val.app (op U)) s).val x).val =
      Localization.mk (MvPolynomial.X k) (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) *
        s.val x :=
  Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x

private def sigmaProj {X : Scheme} (M : SheafOfModules X.ringCatSheaf) (k : Fin 6) :
    (∐ fun (_ : Fin 6) => M) ⟶ M :=
  Sigma.desc fun l => if l = k then 𝟙 M else 0

private lemma sigmaι_comp_sigmaProj {X : Scheme} (M : SheafOfModules X.ringCatSheaf) (l k : Fin 6) :
    Sigma.ι (fun (_ : Fin 6) => M) l ≫ sigmaProj M k = if l = k then 𝟙 M else 0 :=
  Sigma.ι_comp_desc _ l

private lemma sum_sigmaProj_comp_sigmaι {X : Scheme} (M : SheafOfModules X.ringCatSheaf) :
    ∑ k : Fin 6, sigmaProj M k ≫ Sigma.ι (fun (_ : Fin 6) => M) k =
      𝟙 (∐ fun (_ : Fin 6) => M) := by
  apply Sigma.hom_ext
  intro l
  rw [Preadditive.comp_sum, Category.comp_id]
  have hterm : ∀ k : Fin 6,
      Sigma.ι (fun (_ : Fin 6) => M) l ≫ sigmaProj M k ≫ Sigma.ι (fun (_ : Fin 6) => M) k =
        if k = l then Sigma.ι (fun (_ : Fin 6) => M) l else 0 := by
    intro k
    rw [← Category.assoc, sigmaι_comp_sigmaProj]
    by_cases h : k = l
    · subst h; simp
    · have h' : l ≠ k := fun hc => h hc.symm
      simp [h, h']
  simp [hterm]

private lemma overFunctor_map_sum {X : Scheme} (U : X.Opens)
    {M N : SheafOfModules X.ringCatSheaf} (s : Finset (Fin 6)) (f : Fin 6 → (M ⟶ N)) :
    (SheafOfModules.overFunctor X.ringCatSheaf U).map (∑ k ∈ s, f k) =
      ∑ k ∈ s, (SheafOfModules.overFunctor X.ringCatSheaf U).map (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private def overSigmaIso {X : Scheme} (U : X.Opens) (M : SheafOfModules X.ringCatSheaf) :
    (SheafOfModules.overFunctor X.ringCatSheaf U).obj (∐ fun (_ : Fin 6) => M) ≅
      (∐ fun (_ : Fin 6) => M.over U) := by
  let V := SheafOfModules.overFunctor X.ringCatSheaf U
  let hom : V.obj (∐ fun (_ : Fin 6) => M) ⟶ ∐ fun (_ : Fin 6) => M.over U :=
    ∑ k : Fin 6, V.map (sigmaProj M k) ≫ Sigma.ι (fun (_ : Fin 6) => M.over U) k
  let inv : (∐ fun (_ : Fin 6) => M.over U) ⟶ V.obj (∐ fun (_ : Fin 6) => M) :=
    Sigma.desc fun k => V.map (Sigma.ι (fun (_ : Fin 6) => M) k)
  refine ⟨hom, inv, ?_, ?_⟩
  · dsimp only [hom, inv]
    rw [Preadditive.sum_comp]
    calc ∑ k : Fin 6, (V.map (sigmaProj M k) ≫ Sigma.ι (fun _ : Fin 6 => M.over U) k) ≫
            Sigma.desc (fun k => V.map (Sigma.ι (fun _ : Fin 6 => M) k))
        = ∑ k : Fin 6, V.map (sigmaProj M k ≫ Sigma.ι (fun _ : Fin 6 => M) k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Category.assoc, Sigma.ι_comp_desc, ← V.map_comp]
      _ = V.map (∑ k : Fin 6, sigmaProj M k ≫ Sigma.ι (fun _ : Fin 6 => M) k) :=
            (overFunctor_map_sum U _ _).symm
      _ = 𝟙 _ := by rw [sum_sigmaProj_comp_sigmaι, V.map_id]
  · apply Sigma.hom_ext
    intro l
    dsimp only [inv, hom]
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.comp_id, Preadditive.comp_sum]
    have hterm : ∀ k : Fin 6,
        V.map (Sigma.ι (fun _ : Fin 6 => M) l) ≫ V.map (sigmaProj M k) ≫
            Sigma.ι (fun _ : Fin 6 => M.over U) k =
          if k = l then Sigma.ι (fun _ : Fin 6 => M.over U) l else 0 := by
      intro k
      rw [← Category.assoc, ← V.map_comp, sigmaι_comp_sigmaProj]
      by_cases h : k = l
      · subst h; simp
      · have h' : l ≠ k := fun hc => h hc.symm
        have hzero : V.map (0 : M ⟶ M) = 0 := rfl
        simp [h, h', hzero]
    simp [hterm]

private lemma overSigmaIso_ι {X : Scheme} (U : X.Opens) (M : SheafOfModules X.ringCatSheaf) (k : Fin 6) :
    (SheafOfModules.overFunctor X.ringCatSheaf U).map (Sigma.ι (fun (_ : Fin 6) => M) k) ≫
        (overSigmaIso U M).hom =
      Sigma.ι (fun (_ : Fin 6) => M.over U) k := by
  have h1 : (SheafOfModules.overFunctor X.ringCatSheaf U).map (Sigma.ι (fun _ : Fin 6 => M) k) =
      Sigma.ι (fun _ : Fin 6 => M.over U) k ≫ (overSigmaIso U M).inv := by
    dsimp only [overSigmaIso]
    exact (Sigma.ι_comp_desc
      (fun l : Fin 6 => (SheafOfModules.overFunctor X.ringCatSheaf U).map
        (Sigma.ι (fun _ : Fin 6 => M) l)) k).symm
  rw [h1, Category.assoc, (overSigmaIso U M).inv_hom_id, Category.comp_id]

private lemma evaluation_chart_eq {X : Scheme} (U : X.Opens)
    (M O : SheafOfModules X.ringCatSheaf) (f : (∐ fun (_ : Fin 6) => M) ⟶ O)
    (iOver : (SheafOfModules.overFunctor X.ringCatSheaf U).obj (∐ fun (_ : Fin 6) => M) ≅
      (∐ fun (_ : Fin 6) => M.over U)) :
    ((Scheme.Modules.overEquiv U).functor.mapIso iOver.symm ≪≫
        (Scheme.Modules.overFunctorEquiv U).app (∐ fun (_ : Fin 6) => M)).hom ≫
      (Scheme.Modules.restrictFunctor U.ι).map f ≫
      ((Scheme.Modules.overFunctorEquiv U).app O).inv =
    (Scheme.Modules.overEquiv U).functor.map
      (iOver.inv ≫ (SheafOfModules.overFunctor X.ringCatSheaf U).map f) := by
  have hnat : ((Scheme.Modules.overFunctorEquiv U).app (∐ fun (_ : Fin 6) => M)).hom ≫
        (Scheme.Modules.restrictFunctor U.ι).map f =
      (Scheme.Modules.overEquiv U).functor.map
        ((SheafOfModules.overFunctor X.ringCatSheaf U).map f) ≫
        ((Scheme.Modules.overFunctorEquiv U).app O).hom :=
    ((Scheme.Modules.overFunctorEquiv U).hom.naturality f).symm
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← Category.assoc ((Scheme.Modules.overFunctorEquiv U).app _).hom,
    hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp]

private lemma over_inv_comp_desc {X : Scheme} (U : X.Opens)
    (M O : SheafOfModules X.ringCatSheaf) (fs : Fin 6 → (M ⟶ O))
    (iOver : (SheafOfModules.overFunctor X.ringCatSheaf U).obj (∐ fun (_ : Fin 6) => M) ≅
      (∐ fun (_ : Fin 6) => M.over U))
    (hiOver : ∀ k : Fin 6,
      (SheafOfModules.overFunctor X.ringCatSheaf U).map (Sigma.ι (fun (_ : Fin 6) => M) k) ≫
        iOver.hom = Sigma.ι (fun (_ : Fin 6) => M.over U) k) :
    iOver.inv ≫ (SheafOfModules.overFunctor X.ringCatSheaf U).map (Sigma.desc fs) =
      Sigma.desc fun k => (SheafOfModules.overFunctor X.ringCatSheaf U).map (fs k) := by
  let V := SheafOfModules.overFunctor X.ringCatSheaf U
  apply Sigma.hom_ext
  intro k
  have hk : Sigma.ι (fun (_ : Fin 6) => M.over U) k ≫ iOver.inv =
      V.map (Sigma.ι (fun (_ : Fin 6) => M) k) := by
    rw [← hiOver k, Category.assoc, iOver.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hk, ← V.map_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]

private lemma evaluationMapGlues_aux (P : Scheme) (T : SheafOfModules P.ringCatSheaf)
    (U : Fin 6 → P.Opens) (hcov : (⨆ j : Fin 6, U j) = ⊤)
    (fs : Fin 6 → (T ⟶ SheafOfModules.unit P.ringCatSheaf))
    (chartArrow : ∀ j : Fin 6,
      (Scheme.Modules.overEquiv (U j)).functor.obj (∐ fun (_ : Fin 6) => T.over (U j)) ⟶
        (Scheme.Modules.overEquiv (U j)).functor.obj
          (SheafOfModules.unit (P.ringCatSheaf.over (U j))))
    (hchart : ∀ j : Fin 6,
      (Scheme.Modules.overEquiv (U j)).functor.map
        (Sigma.desc fun k : Fin 6 => (SheafOfModules.overFunctor P.ringCatSheaf (U j)).map (fs k)) =
      chartArrow j) :
    let S : SheafOfModules P.ringCatSheaf := ∐ fun (_ : Fin 6) => T
    let O : SheafOfModules P.ringCatSheaf := SheafOfModules.unit P.ringCatSheaf
    ∃! ε : S ⟶ O,
      ∀ j : Fin 6,
        let E := Scheme.Modules.overEquiv (U j)
        let V := SheafOfModules.overFunctor P.ringCatSheaf (U j)
        ∃ iOver : V.obj S ≅ (∐ fun (_ : Fin 6) => T.over (U j)),
          (∀ k : Fin 6,
            V.map (Sigma.ι (fun (_ : Fin 6) => T) k) ≫ iOver.hom =
              Sigma.ι (fun (_ : Fin 6) => T.over (U j)) k) ∧
          let iEval := E.functor.mapIso iOver.symm ≪≫
            (Scheme.Modules.overFunctorEquiv (U j)).app S
          let iTarget := (Scheme.Modules.overFunctorEquiv (U j)).app O
          iEval.hom ≫ (Scheme.Modules.restrictFunctor (U j).ι).map ε ≫
            iTarget.inv = chartArrow j := by
  intro S O
  let ε : S ⟶ O := Sigma.desc fs
  refine ⟨ε, ?_, ?_⟩
  · intro j
    refine ⟨overSigmaIso (U j) T, overSigmaIso_ι (U j) T, ?_⟩
    exact (evaluation_chart_eq (U j) T O ε (overSigmaIso (U j) T)).trans
      ((congrArg (Scheme.Modules.overEquiv (U j)).functor.map
        (over_inv_comp_desc (U j) T O fs (overSigmaIso (U j) T) (overSigmaIso_ι (U j) T))).trans
        (hchart j))
  · intro ε' hε'
    refine Scheme.Modules.hom_ext_of_iSup_eq_top U hcov fun j => ?_
    let E := Scheme.Modules.overEquiv (U j)
    let V := SheafOfModules.overFunctor P.ringCatSheaf (U j)
    obtain ⟨iOver', hiOver'k, hEq'⟩ := hε' j
    have hE_eq' : E.functor.map (iOver'.inv ≫ V.map ε') = chartArrow j :=
      (evaluation_chart_eq (U j) T O ε' iOver').symm.trans hEq'
    have hE_eq : E.functor.map (iOver'.inv ≫ V.map ε) = chartArrow j :=
      (congrArg E.functor.map (over_inv_comp_desc (U j) T O fs iOver' hiOver'k)).trans (hchart j)
    have hV_eq : V.map ε' = V.map ε :=
      (cancel_epi iOver'.inv).mp (E.functor.map_injective (hE_eq'.trans hE_eq.symm))
    apply (cancel_epi ((Scheme.Modules.overFunctorEquiv (U j)).app S).hom).mp
    have hnat' : ((Scheme.Modules.overFunctorEquiv (U j)).app S).hom ≫
          (Scheme.Modules.restrictFunctor (U j).ι).map ε' =
        E.functor.map (V.map ε') ≫ ((Scheme.Modules.overFunctorEquiv (U j)).app O).hom :=
      ((Scheme.Modules.overFunctorEquiv (U j)).hom.naturality ε').symm
    have hnat : ((Scheme.Modules.overFunctorEquiv (U j)).app S).hom ≫
          (Scheme.Modules.restrictFunctor (U j).ι).map ε =
        E.functor.map (V.map ε) ≫ ((Scheme.Modules.overFunctorEquiv (U j)).app O).hom :=
      ((Scheme.Modules.overFunctorEquiv (U j)).hom.naturality ε).symm
    rw [hnat', hnat, hV_eq]

private lemma multByX_over_component_eq (j k : Fin 6) :
    let P : Scheme := Proj A
    let T : SheafOfModules P.ringCatSheaf := Proj.twistingSheaf A (-1 : ℤ)
    let U := Proj.basicOpen A (MvPolynomial.X j)
    let V := SheafOfModules.overFunctor P.ringCatSheaf U
    let M := SheafOfModules.unit (P.ringCatSheaf.over U)
    let frame : SheafOfModules.free (R := P.ringCatSheaf.over U) PUnit ≅ T.over U :=
      TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
        Proj.twistingSheaf.chartIso (-1 : ℤ) (MvPolynomial.X j)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) j)) U le_rfl
    let awayRatio : HomogeneousLocalization.Away A (MvPolynomial.X j) :=
      if _ : k = j then 1 else
        HomogeneousLocalization.Away.mk A
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) j))
          1 (MvPolynomial.X k)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) k))
    let ratio : P.ringCatSheaf.1.obj (op U) :=
      (Proj.awayToSection A (MvPolynomial.X j)).hom awayRatio
    let restrictedRatio : M.sections :=
      M.val.sectionsMk
        (fun X => (P.ringCatSheaf.1.map (op X.unop.hom)).hom ratio)
        (by
          intro X Y f
          change ((P.ringCatSheaf.1.map (op X.unop.hom) ≫ P.ringCatSheaf.1.map (op f.unop.left)).hom ratio) = _
          rw [← Functor.map_comp]; congr 1)
    V.map (multByX k) = frame.inv ≫ M.freeHomEquiv.symm (fun _ : PUnit => restrictedRatio) := by
  intro P T U V M frame awayRatio ratio restrictedRatio
  have hf : MvPolynomial.X j ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
      (MvPolynomial.isHomogeneous_X (R := ℂ) j)
  have hframe_spec : ∀ (x : U) [Ideal.IsPrime x.1.asHomogeneousIdeal.toIdeal],
      (Scheme.Modules.trivializationGenerator T frame).1 x =
        (Localization.mk 1 ⟨MvPolynomial.X j,
          (Proj.mem_basicOpen A (MvPolynomial.X j) x.1).mp x.2⟩ :
            Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
    intro x _
    let c := Proj.twistingSheaf.chartIso (-1 : ℤ) (MvPolynomial.X j) hf U le_rfl
    have hcoord : Scheme.Modules.trivializationCoordinateIso T frame = c.symm := by
      simp [Scheme.Modules.trivializationCoordinateIso, frame, c]
    have hgen : Scheme.Modules.trivializationGenerator T frame =
        Proj.twistingSheaf.chartGenerator (-1 : ℤ) (MvPolynomial.X j) hf U le_rfl := by
      change (Scheme.Modules.trivializationCoordinateIso T frame).inv.val.app
        (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) = _
      rw [hcoord]
      change c.hom.val.app (op (Over.mk (𝟙 U))) _ = _
      rw [Proj.twistingSheaf.chartIso_hom_app_apply]
      simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]; rfl
    change (Scheme.Modules.trivializationGenerator T frame).1 x = _
    rw [hgen, Proj.twistingSheaf.chartGenerator_apply]
    simp
  apply (cancel_epi frame.hom).mp
  have hR : frame.hom ≫ frame.inv ≫ M.freeHomEquiv.symm (fun _ : PUnit => restrictedRatio) =
      M.freeHomEquiv.symm (fun _ : PUnit => restrictedRatio) := by
    rw [← Category.assoc, frame.hom_inv_id, Category.id_comp]
  refine Eq.trans ?_ hR.symm
  apply M.freeHomEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext ⟨⟩
  apply PresheafOfModules.sections_ext
  intro W
  have hW_le : W.unop.left ≤ U := leOfHom W.unop.hom
  have hgen_eq : Scheme.Modules.trivializationGenerator T frame =
      ((SheafOfModules.ιFree PUnit.unit ≫ frame.hom).val.app (op (Over.mk (𝟙 U)))) (1 : Γ(P, U)) := by
    change ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫ frame.hom).val.app
      (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) = _
    rw [TauCeti.SheafOfModules.freePUnitIsoUnit_inv]
  have hsec_U :
      (M.freeHomEquiv (frame.hom ≫ V.map (multByX k)) PUnit.unit).val W =
        (P.presheaf.map (op W.unop.hom))
          (((multByX k).val.app (op U)) (Scheme.Modules.trivializationGenerator T frame)) := by
    let s := M.freeHomEquiv (frame.hom ≫ V.map (multByX k)) PUnit.unit
    have hnat : s.val W =
        (P.presheaf.map (op W.unop.hom)) (s.val (op (Over.mk (𝟙 U)))) :=
      (s.property (Over.homMk (U := W.unop) (V := Over.mk (𝟙 U))
        W.unop.hom (Category.comp_id _)).op).symm
    refine hnat.trans (congrArg (P.presheaf.map (op W.unop.hom)) ?_)
    rw [hgen_eq]; rfl
  refine hsec_U.trans ?_
  apply Subtype.ext
  funext x
  let xU : U := ⟨x.1, hW_le x.2⟩
  let _ := x.1.isPrime
  apply HomogeneousLocalization.val_injective
  change ((((multByX k).val.app (op U)) (Scheme.Modules.trivializationGenerator T frame)).val xU).val =
    ((ratio).val xU).val
  rw [multByX_val k U (Scheme.Modules.trivializationGenerator T frame) xU, hframe_spec xU]
  let sj : xU.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨MvPolynomial.X j, (Proj.mem_basicOpen A (MvPolynomial.X j) xU.1).mp xU.2⟩
  by_cases hkj : k = j
  · subst hkj
    have haway : awayRatio = 1 := by simp [awayRatio]
    have hratio : ((ratio).val xU).val = 1 := by
      dsimp only [ratio]; rw [haway, map_one]; exact HomogeneousLocalization.val_one
    rw [hratio]
    change Localization.mk (MvPolynomial.X k) 1 * Localization.mk 1 sj = 1
    rw [Localization.mk_mul, mul_one, one_mul]
    exact Localization.mk_self sj
  · have haway : awayRatio = HomogeneousLocalization.Away.mk A
        ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
          (MvPolynomial.isHomogeneous_X (R := ℂ) j))
        1 (MvPolynomial.X k)
        ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
          (MvPolynomial.isHomogeneous_X (R := ℂ) k)) := by simp [awayRatio, hkj]
    have hratio : ((ratio).val xU).val = Localization.mk (MvPolynomial.X k) sj := by
      dsimp only [ratio]; rw [haway]
      refine (Proj.val_awayToSection_mk_apply ..).trans ?_
      apply Localization.mk_eq_mk_iff.2 (Localization.r_of_eq (by simp [sj]))
    rw [hratio]
    change Localization.mk (MvPolynomial.X k) 1 * Localization.mk 1 sj =
      Localization.mk (MvPolynomial.X k) sj
    rw [Localization.mk_mul, mul_one, one_mul]

private lemma multByX_over_eq (j : Fin 6) :
    (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.map
      (Sigma.desc fun k : Fin 6 =>
        (SheafOfModules.overFunctor (Proj A : Scheme).ringCatSheaf
          (Proj.basicOpen A (MvPolynomial.X j))).map (multByX k)) =
    evaluationChartArrow j := by
  exact congrArg (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.map
    (congrArg Sigma.desc (funext fun k => multByX_over_component_eq j k))

/-- The unique global evaluation map whose restrictions to the six standard Proj charts are the
coordinate-ratio rows in the native `O(-1)` frames. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_map_glues"]
theorem evaluationMapGlues :
    let P : Scheme := Proj A
    let T := Proj.twistingSheaf A (-1 : ℤ)
    let S := (∐ fun (_ : Fin 6) => T)
    let O := SheafOfModules.unit P.ringCatSheaf
    ∃! ε : S ⟶ O,
      ∀ j : Fin 6,
        let U := Proj.basicOpen A (MvPolynomial.X j)
        let E := Scheme.Modules.overEquiv U
        let V := SheafOfModules.overFunctor P.ringCatSheaf U
        ∃ iOver : V.obj S ≅ (∐ fun (_ : Fin 6) => T.over U),
          (∀ k : Fin 6,
            V.map (Sigma.ι (fun (_ : Fin 6) => T) k) ≫ iOver.hom =
              Sigma.ι (fun (_ : Fin 6) => T.over U) k) ∧
          let iEval := E.functor.mapIso iOver.symm ≪≫
            (Scheme.Modules.overFunctorEquiv U).app S
          let iTarget := (Scheme.Modules.overFunctorEquiv U).app O
          iEval.hom ≫ (Scheme.Modules.restrictFunctor U.ι).map ε ≫
            iTarget.inv = evaluationChartArrow j :=
  evaluationMapGlues_aux (Proj A) (Proj.twistingSheaf A (-1 : ℤ))
    (fun j => Proj.basicOpen A (MvPolynomial.X j))
    proj_mvPolynomial_iSup_basicOpen_X_eq_top multByX evaluationChartArrow multByX_over_eq

end HodgeAtoms
