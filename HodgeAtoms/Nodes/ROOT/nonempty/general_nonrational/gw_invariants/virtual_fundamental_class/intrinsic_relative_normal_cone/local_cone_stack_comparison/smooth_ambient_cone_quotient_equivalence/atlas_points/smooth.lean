module

public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.representable

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

include X in
/-- `S.atlasTrans` is representable by algebraic spaces with smooth projections. -/
theorem atlas_isSmooth : IsRepresentableWith (HoldsViaSome @Smooth) S.atlasTrans := by
  refine ⟨(schemeStack S.H.left).isGroupoid, S.Z.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨Y, R, hSmooth, -, hSpace, hBase⟩ := S.atlas_exists_spaceRep T t
  let e : yoneda.obj Y.left ≅ R.space := (eqToIso hSpace).symm
  let π : EtalePresentation R.space :=
    ⟨Y.left, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map Y.hom := by
    simpa [π, e] using hBase
  change Smooth (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  exact hSmooth

include X in
/-- `S.atlasTrans` is representable by algebraic spaces with surjective projections. -/
theorem atlas_isSurjective : IsRepresentableWith (HoldsViaSome @Surjective) S.atlasTrans := by
  refine ⟨(schemeStack S.H.left).isGroupoid, S.Z.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨Y, R, -, hSurj, hSpace, hBase⟩ := S.atlas_exists_spaceRep T t
  let e : yoneda.obj Y.left ≅ R.space := (eqToIso hSpace).symm
  let π : EtalePresentation R.space :=
    ⟨Y.left, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map Y.hom := by
    simpa [π, e] using hBase
  change Surjective (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  exact hSurj

include X in
/-- `S.Z.X` is an algebraic stack. -/
theorem Z_isAlgebraicStack : IsAlgebraicStack S.Z.X :=
  SmoothAtlas.isAlgebraicStack S.Z.X
    ⟨S.H.left, S.atlasTrans, S.atlas_isSmooth, S.atlas_isSurjective⟩

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
