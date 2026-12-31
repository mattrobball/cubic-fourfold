module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_residue_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- The dual quotients on two flat charts agree on a common lift of the sections
whenever the ideals agree there. -/
theorem idealResidue_section_pullbackIso {S T C D U : Scheme.{u}}
    (δ : S ⟶ C) (σ : T ⟶ D) (base : T ⟶ S) (lift : T ⟶ U)
    (t : U ⟶ C) (g : U ⟶ D) [Flat t] [Flat g]
    [δ.ker.sheaf.IsFinitePresentation] [σ.ker.sheaf.IsFinitePresentation]
    (ht : lift ≫ t = base ≫ δ) (hg : lift ≫ g = σ)
    (hi : δ.ker.comap t = σ.ker.comap g) :
    Nonempty ((Scheme.Modules.pullback base).obj ((Scheme.Modules.pullback δ).obj
      (cokernel (C := C.Modules) (idealDualSection δ.ker))) ≅
      (Scheme.Modules.pullback σ).obj
        (cokernel (C := D.Modules) (idealDualSection σ.ker))) := by
  let M := cokernel (C := C.Modules) (idealDualSection δ.ker)
  let N := cokernel (C := D.Modules) (idealDualSection σ.ker)
  let e : (Scheme.Modules.pullback t).obj M ≅ (Scheme.Modules.pullback g).obj N :=
    idealResidue_pullbackIso t δ.ker ≪≫
      eqToIso (congrArg (fun I : U.IdealSheafData =>
        cokernel (C := U.Modules) (idealDualSection I)) hi) ≪≫
      (idealResidue_pullbackIso g σ.ker).symm
  exact ⟨(Scheme.Modules.pullbackCompIsoOfCommSq
      (show CommSq base lift δ t from ⟨ht.symm⟩)).app M ≪≫
    (Scheme.Modules.pullback lift).mapIso e ≪≫
    (Scheme.Modules.pullbackComp lift g).app N ≪≫
    (Scheme.Modules.pullbackCongr hg).app N⟩

end HodgeAtoms.Stack
