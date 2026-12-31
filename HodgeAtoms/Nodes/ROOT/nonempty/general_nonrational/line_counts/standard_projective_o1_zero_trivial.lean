module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

public section

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The actual homogeneous-fraction Serre twist is trivial on the zero-dimensional projective
space, because its degree-one chart is the entire scheme. -/
@[blueprint "standardProjectiveO1_zero_trivial"]
theorem standardProjectiveO1ZeroTrivializationCheck :
    Nonempty (SheafOfModules.unit (standardProjectiveO1 0).1.left.ringCatSheaf ≅
      (standardProjectiveO1 0).2.obj) := by
  let A := homogeneousSubmodule (Fin 1) ℂ
  let X₀ : Scheme := Proj A
  let f : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
  have hf : f ∈ A 1 :=
    (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℂ 0)
  have hcover := ProjectiveSpace.iSup_U 0 ℂ
  have htop : (⊤ : X₀.Opens) ≤ Proj.basicOpen A f := by
    intro x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge hx)
    have e : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    exact hi
  let M : X₀.Modules := Proj.twistingSheaf A 1
  let F : X₀.Modules := SheafOfModules.unit X₀.ringCatSheaf
  let coordinates (V : X₀.Opens) : Γ(F, V) ≃ₗ[Γ(X₀, V)] Γ(M, V) :=
    (Scheme.Modules.unitSectionsEquiv X₀ V).trans
      (Proj.twistingSheaf.chartSectionsLinearEquiv 1 f hf V (le_top.trans htop))
  have restrict_coordinates {V W : X₀.Opens} (i : W ⟶ V) (z : Γ(F, V)) :
      coordinates W (TopCat.Presheaf.restrictOpen z W i.le) =
        TopCat.Presheaf.restrictOpen (coordinates V z) W i.le := by
    change Proj.twistingSheaf.chartSectionsLinearEquiv 1 f hf W _
        (Scheme.Modules.unitSectionsEquiv X₀ W (TopCat.Presheaf.restrictOpen z W i.le)) = _
    rw [Scheme.Modules.unitSectionsEquiv_res]
    exact (Proj.twistingSheaf.res_chartSectionsLinearEquiv 1 f hf V (le_top.trans htop) i
      (Scheme.Modules.unitSectionsEquiv X₀ V z)).symm
  have e : F ≅ M := by
    refine (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun V => (coordinates V.unop).toModuleIso) ?_)
    intro V W g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact restrict_coordinates g.unop z
  exact ⟨e⟩

end HodgeAtoms
