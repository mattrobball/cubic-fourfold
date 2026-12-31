module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Conormal
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.RingTheory.Regular.Cotangent

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The conormal sheaf of a regular closed immersion is finite locally free. -/
@[blueprint "regular_closed_immersion_conormal_locally_free"]
theorem isFiniteLocallyFree_conormal_of_isRegularClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (h : IsRegularClosedImmersion i) :
    Scheme.Modules.isFiniteLocallyFree Z (Scheme.Hom.conormal i).obj := by
  choose U hzU rs hrs hI using h.2
  have hfree : ∀ z : Z, ∃ I : Type u, Finite I ∧
      Nonempty ((Scheme.Modules.pullback (i.affineChart (U z))).obj (Scheme.Hom.conormal i).obj ≅
        SheafOfModules.free I) := by
    intro z
    have b : Module.Basis (ULift.{u} (Fin (rs z).length))
        (Γ(X, U z) ⧸ i.ker.ideal (U z)) (Ideal.Cotangent (i.ker.ideal (U z))) := by
      rw [← hI z]
      exact (hrs z).cotangentBasis.reindex Equiv.ulift.symm
    obtain ⟨e⟩ := i.nonempty_pullback_conormal_affineChart_iso_free (U z) b
    exact ⟨_, inferInstance,
      ⟨(Scheme.Modules.pullback _).mapIso i.conormalObjIsoPullbackKer ≪≫ e⟩⟩
  refine (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover _).mpr ?_
  exact ⟨Scheme.Cover.mkOfCovers Z _ (fun z => i.affineChart (U z))
    (fun z => ⟨z, (i.mem_range_affineChart_iff (U z)).mpr (hzU z)⟩)
    (fun z => inferInstance), hfree⟩

end HodgeAtoms
