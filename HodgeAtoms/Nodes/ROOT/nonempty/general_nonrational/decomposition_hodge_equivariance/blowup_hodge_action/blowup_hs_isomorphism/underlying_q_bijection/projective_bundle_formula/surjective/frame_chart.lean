module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.trivialization_of_constant_model

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A local frame gives a local product for the analytic projective bundle. -/
@[blueprint "projectiveBundle_trivialization_of_frame"]
theorem projectiveBundle_trivialization_of_frame {Z : Scheme.{0}} (f : Z ⟶ Spec ↧ℂ)
    (F : Z.Modules) [F.IsQuasicoherent] (hF : Scheme.Modules.isFiniteLocallyFree Z F)
    (s : Point ℂ (Over.mk f)) :
    let p : Over.mk (F.projectiveBundleπ ≫ f) ⟶ Over.mk f := Over.homMk F.projectiveBundleπ rfl
    ∃ V : Set (Point ℂ (Over.mk f)), IsOpen V ∧ s ∈ V ∧
      ∃ e : ↥(Point.continuousMap p ⁻¹' V) ≃ₜ (↥V × ↥(Point.continuousMap p ⁻¹' {s})),
        ∀ y, (e y).1.val = Point.continuousMap p y.val := by
  intro p
  let G : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨F, hF⟩
  obtain ⟨U, hsU, σ, hπ, hfin⟩ := G.exists_generatingSections s.underlying
  let B : U.toScheme.Modules := SheafOfModules.free σ.I
  let A : (Spec ↧ℂ).Modules := SheafOfModules.free σ.I
  have e : (Scheme.Modules.pullback U.ι).obj F ≅ B :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm ≪≫
      ((Scheme.Modules.overEquivFunctorObjFreeIso U σ.I).symm ≪≫
       (Scheme.Modules.overEquiv U).functor.mapIso (asIso σ.π) ≪≫
       (Scheme.Modules.overFunctorEquiv U).app G.obj).symm
  have e₀ : (Scheme.Modules.pullback (U.ι ≫ f)).obj A ≅ B :=
    SheafOfModules.pullbackObjFreeIso (U.ι ≫ f).toRingCatSheafHom σ.I
  have h := Stack.projectiveBundleMap_ofIso_isPullback U.ι F B e
  have h₀ := Stack.projectiveBundleMap_ofIso_isPullback (U.ι ≫ f) A B e₀
  exact trivialization_of_constant_model p s (U := U) hsU _ _ _ _ h h₀

end HodgeAtoms
