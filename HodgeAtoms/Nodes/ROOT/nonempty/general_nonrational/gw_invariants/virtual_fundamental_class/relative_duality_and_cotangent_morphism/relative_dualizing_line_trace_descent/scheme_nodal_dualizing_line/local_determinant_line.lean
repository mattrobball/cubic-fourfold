module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# The local determinant module of a regular immersion

This is the prescribed tensor
`det_d(i* Ω¹_(P/S)) ⊗ Hom(det_(d-1)(I/I²), O_W)`.
The scalar morphism is the adjoint of `p.c` for the existing inverse-image
functor on sheaves of commutative rings. The differential module is the
native module-sheafification of the existing relative differential presheaf
of that scalar morphism. In particular the base scheme remains `S`.

The definition is supplied with the stated relative dimension, positivity, and
conormal-rank data. Invertibility is a subsequent assertion; this declaration
constructs the underlying module sheaf, including `d = 1`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

/-- The determinant tensor formed from the actual relative differentials,
    module pullback, conormal sheaf, and internal dual. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line"]
noncomputable def HodgeAtoms.localDeterminantLine
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (_hsmooth : SmoothOfRelativeDimension d p) (_hpositive : 1 ≤ d)
    (hregular : HodgeAtoms.IsRegularClosedImmersion i)
    (_hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hregular.1)).obj).over U)) : W.Modules :=
  letI : IsClosedImmersion i := hregular.1
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules :=
    (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  ((SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)) ⊗
    (ihom (((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj))).obj
      (𝟙_ W.Modules)
