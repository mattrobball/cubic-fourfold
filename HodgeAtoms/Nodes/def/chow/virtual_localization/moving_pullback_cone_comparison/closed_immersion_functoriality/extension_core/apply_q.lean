module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.mu_value
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projection_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

theorem coneSpecialization_applyQ {F D : StackInGroupoids.{0}}
    (hF : IsDeligneMumford F) (hD : IsDeligneMumford D) (u : StackInGroupoids.Hom D F)
    (Z : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (O : AlgebraicSpaceEtaleObject D.toSchPseudofunctor)
    (pt : (sectionPairPresheaf u Z hF hD).obj (op O))
    {Y C : DifferentialStackModules F} (α : Y ⟶ C) (t : Y.val.obj (op Z)) :
    let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism u hF hD)
    ∀ {M L N : DifferentialStackModules D}
      (γ : P.obj Y ⟶ M) (q : M ⟶ P.obj C) (μ : P.obj C ⟶ N) (d : M ⟶ L) (b : L ⟶ N),
      γ ≫ q = P.map α → q ≫ μ = d ≫ b →
      ∀ (x : M.val.obj (op O)) (y y' : N.val.obj (op O)),
      γ.val.app (op O) (etaleSectionPullbackPub u hF hD Y Z O pt t) = x →
      b.val.app (op O) (d.val.app (op O) x) = y →
      μ.val.app (op O) (etaleSectionPullbackPub u hF hD C Z O pt (α.val.app (op Z) t)) = y' →
      y = y' := by
  intro P M L N γ q μ d b hγ hq x y y' hx hy hy'
  have he : γ ≫ d ≫ b = P.map α ≫ μ := by rw [← hq, ← Category.assoc, hγ]
  subst y y' x
  rw [etaleSectionPullbackPub_naturality_pub]
  exact congrArg (fun m : P.obj Y ⟶ N => m.val.app (op O)
    (etaleSectionPullbackPub u hF hD Y Z O pt t)) he

end HodgeAtoms.Stack
