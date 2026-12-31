module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.AlgebraicGeometry.Modules.Localization


@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- We say that `k` agrees on affines with `e` when, on every compatible pair of
affine charts, the semilinear map induced by the pullback unit, restriction, and `e`
spans the target sections and induces the chart square for `k`. -/
@[blueprint "HodgeAtoms.Stack.ProjectiveBundleMapAgreesOnAffines"]
def ProjectiveBundleMapAgreesOnAffines {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : T.Modules) (D' : T'.Modules) [D.IsQuasicoherent] [D'.IsQuasicoherent]
    (e : (Scheme.Modules.pullback g).obj D ≅ D')
    (k : D'.projectiveBundle ⟶ D.projectiveBundle) : Prop :=
  ∀ (U : T.affineOpens) (V : T'.affineOpens)
    (hVU : (V : T'.Opens) ≤ g ⁻¹ᵁ (U : T.Opens)),
    ∃ sectionMap : Γ(D, (U : T.Opens)) →ₛₗ[
        (T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom]
        Γ(D', (V : T'.Opens)),
      (∀ s, sectionMap s =
        e.hom.app (V : T'.Opens) (((Scheme.Modules.pullback g).obj D).val.map
          (homOfLE hVU).op (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).app
            (U : T.Opens) s))) ∧
      ∃ hspan : Submodule.span (Γ(T', (V : T'.Opens))) (Set.range sectionMap) = ⊤,
        colimit.ι (projectiveBundleGluingData D').functor V ≫ k =
          affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((T'.presheaf.map (homOfLE hVU).op).hom.comp (g.app (U : T.Opens)).hom))
            sectionMap hspan ≫ colimit.ι (projectiveBundleGluingData D).functor U


end HodgeAtoms.Stack
