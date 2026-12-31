module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_epi
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles
open AlgebraicGeometry.Scheme.Modules (pullbackComp pullbackCongr)

namespace HodgeAtoms.Stack

universe u

/-- A relation satisfied by a line quotient on a test scheme also holds for
the tautological quotient along the resulting lift. -/
theorem projectiveBundle_lift_killing {X T : Scheme.{u}} (s : T ⟶ X)
    (F : QuasicoherentSheaf X) [F.obj.IsQuasicoherent] (L : InvertibleSheaf T)
    (q : (Scheme.Modules.pullback s).obj F.obj ⟶ L.obj) [Epi q] :
    let p := projectiveBundle.projection X F.obj
    ∃ l : T ⟶ ProjectiveBundles.projectiveBundle X F.obj, l ≫ p = s ∧
      ∀ {A : X.Modules} (a : A ⟶ F.obj),
        let v := (Scheme.Modules.pullback l).map ((Scheme.Modules.pullback p).map a ≫ projectiveBundle.universalQuotient X F.obj)
        ((Scheme.Modules.pullback s).map a ≫ q = 0 → v = 0) ∧
        (IsIso ((Scheme.Modules.pullback s).map a ≫ q) → IsIso v) := by
  let D : QuasicoherentSheaf T := ⟨L.obj, inferInstance⟩
  have : D.obj.IsQuasicoherent := D.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T D.obj := L.property
  obtain ⟨φ, hφ, hm, k, hk, _⟩ := projectiveBundleMap_relativeProj_square_epi s F D q
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback s F D φ q hm k hk
  let p := ((gradedSymmetricAlgebra X).obj F).obj.relativeProjToBase
  let r := ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase
  let e : Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback r ≅ Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback k :=
    pullbackComp r s ≪≫ pullbackCongr w.symm ≪≫ (pullbackComp k p).symm
  have he : e.hom.app F.obj ≫ (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient F) ≫ ψ =
      (Scheme.Modules.pullback r).map q ≫ relProjDegreeOneQuotient D := by
    change ((pullbackComp r s).hom.app F.obj ≫
      (pullbackCongr w.symm).hom.app F.obj ≫ (pullbackComp k p).inv.app F.obj) ≫
        (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient F) ≫ ψ = _
    rw [Category.assoc, Category.assoc]
    exact hψ
  have : Epi (relProjDegreeOneQuotient D) := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.epi_universalQuotient T D.obj
  have : Epi ((Scheme.Modules.pullback r).map q ≫ relProjDegreeOneQuotient D) := epi_comp _ _
  have : Epi ((e.hom.app F.obj ≫ (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient F)) ≫ ψ) := by
    rwa [Category.assoc, he]
  have : Epi ψ := epi_of_epi (e.hom.app F.obj ≫ (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient F)) ψ
  have : IsIso ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ψ
  have : IsIso (relProjDegreeOneQuotient D) := by
    rw [relProjDegreeOneQuotient_def]
    exact projectiveBundle.isIso_universalQuotient_of_isInvertible
  let j : T ⟶ ((gradedSymmetricAlgebra T).obj D).obj.relativeProj := (projectiveBundle.rankOne L).inv
  have hj : j ≫ r = 𝟙 T := projectiveBundle.rankOne_inv_projection L
  refine ⟨j ≫ k, ?_, ?_⟩
  · change (j ≫ k) ≫ p = s
    rw [Category.assoc, w, ← Category.assoc, hj, Category.id_comp]
  intro A a
  let m := (Scheme.Modules.pullback p).map a ≫ relProjDegreeOneQuotient F
  have hn : e.hom.app A ≫ (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback p).map a) =
      (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback s).map a) ≫ e.hom.app F.obj := (e.hom.naturality a).symm
  have hc : e.hom.app A ≫ (Scheme.Modules.pullback k).map m ≫ ψ =
      (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback s).map a ≫ q) ≫ relProjDegreeOneQuotient D := by
    dsimp only [m]
    rw [Functor.map_comp, Category.assoc _ _ ψ, ← Category.assoc (e.hom.app A), hn,
      Category.assoc, he, Functor.map_comp, Category.assoc]
  have hm : m = (Scheme.Modules.pullback (projectiveBundle.projection X F.obj)).map a ≫
      projectiveBundle.universalQuotient X F.obj := by
    dsimp only [m]
    rw [relProjDegreeOneQuotient_def]
    rfl
  constructor
  · intro ha
    have hz : (Scheme.Modules.pullback k).map m = 0 := by
      rw [← cancel_mono ψ, ← cancel_epi (e.hom.app A), hc, ha,
        Functor.map_zero, zero_comp, zero_comp, comp_zero]
    rw [hm] at hz
    exact Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp j k _ hz
  · intro ha
    have : IsIso ((Scheme.Modules.pullback k).map m ≫ ψ) := IsIso.of_isIso_fac_left hc
    have : IsIso ((Scheme.Modules.pullback k).map m) := IsIso.of_isIso_comp_right _ ψ
    have hh : IsIso ((Scheme.Modules.pullback (j ≫ k)).map m) := by
      have hn' := (pullbackComp j k).hom.naturality m
      rw [Functor.comp_map] at hn'
      have hm' : IsIso ((Scheme.Modules.pullback j).map ((Scheme.Modules.pullback k).map m)) :=
        Functor.map_isIso _ _
      exact IsIso.of_isIso_fac_left hn'.symm
    rw [hm] at hh
    exact hh

end HodgeAtoms.Stack
