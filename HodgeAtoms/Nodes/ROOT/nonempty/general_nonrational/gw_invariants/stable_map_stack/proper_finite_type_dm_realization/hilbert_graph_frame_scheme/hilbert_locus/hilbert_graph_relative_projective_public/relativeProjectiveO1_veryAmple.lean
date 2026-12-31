module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveO1_chart_twisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierNoPunctualSectionsDegreeZeroProof
import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.AlgebraicFieldExtension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AffineStratification.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.DerivedCategoryOverField.Decomposition

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of Complex)

/-- The degree-one Serre twist on relative projective space over `Spec ℂ` pulls back
to a very ample invertible sheaf on every fibre over a field `K`, where the fibre is a
`K`-scheme by its projection to `Spec K`. -/
@[blueprint "relative_projective_o1_very_ample_fibre"]
theorem isVeryAmple_pullback_relativeProjectiveO1 (e : ℕ) (K : Type 0) [Field K]
    (sq : Spec (.of K) ⟶ Base) :
    @IsVeryAmple K _ (pullback (relativeProjectiveE Base e).hom sq)
      ⟨pullback.snd (relativeProjectiveE Base e).hom sq⟩
      ((InvertibleSheaf.pullback (pullback.fst (relativeProjectiveE Base e).hom sq)).obj
        (relativeProjectiveO1 Base e)) := by
  let E := relativeProjectiveE Base e
  let F := relativeProjectiveCarrier Base e
  let R := Γ(Base, ⊤)
  let bFin : Module.Basis (Fin (e + 1)) R Γ(F, ⊤) :=
    (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf)
      (ULift.{0} (Fin (e + 1))) (op ⊤)).reindex Equiv.ulift
  haveI hF : F.IsQuasicoherent :=
    (QuasicoherentSheaf.free Base (ULift.{0} (Fin (e + 1)))).property
  let chart : Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) ≅ E.left :=
    affineBundleBasisComparison Base F (Fin (e + 1)) bFin
  let i : E.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) := chart.inv
  haveI hImm : IsClosedImmersion i := by
    change IsClosedImmersion chart.inv
    infer_instance
  have hchartQ : chart.hom ≫ E.hom =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) ≫
        Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv :=
    relativeProjectiveO1_chart_hom_comp_projectiveBundleπ e (Fin (e + 1)) bFin
  have hbase : (Scheme.isoSpec Base).inv =
      Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv :=
    Scheme.isoSpec_Spec_inv (.of ℂ)
  have hchartQ' : chart.hom ≫ (E.hom ≫ (Scheme.isoSpec Base).hom) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) := by
    calc chart.hom ≫ (E.hom ≫ (Scheme.isoSpec Base).hom)
        = (chart.hom ≫ E.hom) ≫ (Scheme.isoSpec Base).hom := by
            rw [Category.assoc]
      _ = (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) ≫
              (Scheme.isoSpec Base).inv) ≫ (Scheme.isoSpec Base).hom := by
            rw [hchartQ, ← hbase]
      _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) ≫
            ((Scheme.isoSpec Base).inv ≫ (Scheme.isoSpec Base).hom) := by
            rw [Category.assoc]
      _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) := by
            rw [Iso.inv_hom_id, Category.comp_id]
  have hProjEq : Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) =
      Proj.projToSpec (Fin (e + 1)) R := by
    rw [Proj.toSpecCoeff_def]
    rfl
  have hi : i ≫ Proj.projToSpec (Fin (e + 1)) R =
      E.hom ≫ (Scheme.isoSpec Base).hom := by
    have h1 : chart.hom ≫ (E.hom ≫ (Scheme.isoSpec Base).hom) =
        Proj.projToSpec (Fin (e + 1)) R := by
      rw [hchartQ', hProjEq]
    have h2 := congrArg (fun f => chart.inv ≫ f) h1
    simpa [i, Category.assoc] using h2.symm
  letI : E.left.Over (Spec (.of R)) := ⟨E.hom ≫ (Scheme.isoSpec Base).hom⟩
  let T := pullback E.hom sq
  let p : T ⟶ E.left := pullback.fst E.hom sq
  letI : T.Over (Spec (.of K)) := ⟨pullback.snd E.hom sq⟩
  haveI : Subsingleton Base :=
    show Subsingleton (Spec (CommRingCat.of ℂ)) from inferInstance
  haveI : Nonempty (Spec (.of K)) := by infer_instance
  haveI : Surjective sq := Stacks.Chow.surjective_of_subsingleton sq
  haveI : Nonempty E.left := by
    have hntR : Nontrivial R := by
      refine ⟨1, 0, fun h => ?_⟩
      have h' := congrArg (fun r : R => (Scheme.ΓSpecIso (.of ℂ)).hom r) h
      simp at h'
    have hProjNE : Nonempty (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R)) := by
      letI : Nontrivial R := hntR
      exact Stacks.AlgebraicGeometry.nonempty_proj R e
    obtain ⟨x⟩ := hProjNE
    exact ⟨chart.hom x⟩
  haveI hNE : Nonempty T :=
    Stacks.EtaleCohomology.nonempty_pullback_of_surjective E.hom sq
  have hp : IsPullback p (pullback.snd E.hom sq)
      (E.hom ≫ (Scheme.isoSpec Base).hom) (sq ≫ (Scheme.isoSpec Base).hom) := by
    refine ⟨⟨?_⟩, ⟨Limits.pullbackIsPullbackOfCompMono E.hom sq (Scheme.isoSpec Base).hom⟩⟩
    dsimp [p]
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  let L := (InvertibleSheaf.pullback p).obj (relativeProjectiveO1 Base e)
  have hL : Nonempty (L.obj ≅ (Scheme.Modules.pullback (p ≫ i)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) 1)) := by
    obtain ⟨twistIso⟩ := relativeProjectiveO1_pullback_chart_twisting e (Fin (e + 1)) bFin
    let funcompIso : (Scheme.Modules.pullback chart.hom ⋙ Scheme.Modules.pullback i) ≅ 𝟭 _ :=
      Scheme.Modules.pullbackComp i chart.hom ≪≫
        Scheme.Modules.pullbackCongr (Iso.inv_hom_id chart) ≪≫
        Scheme.Modules.pullbackId E.left
    let η : (relativeProjectiveO1 Base e).obj ≅
        (Scheme.Modules.pullback i).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) 1) :=
      (funcompIso.app (relativeProjectiveO1 Base e).obj).symm ≪≫
        (Scheme.Modules.pullback i).mapIso twistIso
    let η' : (Scheme.Modules.pullback p).obj (relativeProjectiveO1 Base e).obj ≅
        (Scheme.Modules.pullback (p ≫ i)).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) 1) :=
      (Scheme.Modules.pullback p).mapIso η ≪≫
        (Scheme.Modules.pullbackComp p i).app
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) 1)
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj p (relativeProjectiveO1 Base e)) ≪≫ η'⟩
  exact @closedImmersion_proj_baseChange_isVeryAmple R K _ _
    (sq ≫ (Scheme.isoSpec Base).hom) e E.left T
    ⟨E.hom ≫ (Scheme.isoSpec Base).hom⟩ ⟨pullback.snd E.hom sq⟩ hNE
    i hImm hi p hp L hL

end HodgeAtoms.HilbertGraph
