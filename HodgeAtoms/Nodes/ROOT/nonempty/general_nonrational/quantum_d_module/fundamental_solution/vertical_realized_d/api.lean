module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_lift_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_realize_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_d_sections

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- Compatible additive and semilinear section identifications present a quasi-coherent
étale module as the realization of an ordinary module, with its prescribed values. -/
theorem schemeOpenRealization_of_sections {W : Scheme.{0}} (M : W.Modules)
    (E : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent _ E)
    (k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)))
      (hr : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
        E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s))
      (hs : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s) :
    ∃ R : schemeOpenRealization M E, R.sections = k := by
  obtain ⟨e, he⟩ := nativeZariskiLift_iso_directImage_sections (W := W)
    (D := Discrete PUnit.{1}) ((Functor.const _).obj M) ((Functor.const _).obj E)
    (fun _ U => k U) (fun _ _ _ => rfl) (fun _ _ _ i s => hr i s)
    (fun _ U r s => hs U r s)
  obtain ⟨θ, hθ⟩ := nativeRealization_of_directImageIso M E (e.app ⟨PUnit.unit⟩) hE
  exact ⟨⟨θ, e.app ⟨PUnit.unit⟩, hθ, k, he ⟨PUnit.unit⟩⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The small étale differential module is realized from the ordinary one by an
identification carrying ordinary differentials to étale differentials on every open. -/
theorem schemeOpenRealization_differential {W B : Scheme.{0}} (p : W ⟶ B) :
    let D := sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap p)
      (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford W)).structureMap
    ∃ R : schemeOpenRealization (gwCotangentΩ p) D.1,
      ∀ (U : W.Opens) (r : Γ(W, U)),
        R.sections U ((gwUniversalDerivation p).d r) =
          D.2.d (X := op ((opensEtaleObjects W).obj U))
            ((toSheafify _ (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
              ((representedGlobalSectionsEvaluation U.toScheme).symm
                (W.restrictFunctorΓ.inv.app (op U) r))) := by
  intro D
  obtain ⟨k, hd, hr, hs⟩ := schemeDifferential_openSections p
  obtain ⟨R, hR⟩ := schemeOpenRealization_of_sections (schemeDifferentialPair p).1 D.1
    (dmDifferentialPair_isQuasicoherent (schemeStackMap p)
      (schemeStack_isDeligneMumford W) (schemeStack_isDeligneMumford B)) k hr hs
  refine ⟨R, fun U r => ?_⟩
  exact (congrArg (fun K => K U ((schemeDifferentialPair p).2.d r)) hR).trans (hd U r)

end HodgeAtoms.Stack
