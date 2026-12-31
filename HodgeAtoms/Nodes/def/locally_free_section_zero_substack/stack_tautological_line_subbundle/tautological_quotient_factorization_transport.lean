module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.module_quotient_square_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A compatible factorization on relative Proj induces one on the scheme projective bundles. -/
@[blueprint "tautological_quotient_factorization_transport"]
theorem tautologicalQuotient_factorization_transport {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (m : (Scheme.Modules.pullback g).obj D.obj ⟶ D'.obj) :
  let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
  let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
  ∀ (a : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
      Scheme.Modules.projectiveBundle (D.obj : T.Modules))
    (w : a ≫ π = π' ≫ g)
    (k : ((gradedSymmetricAlgebra T').obj D').obj.relativeProj ⟶
      ((gradedSymmetricAlgebra T).obj D).obj.relativeProj),
    a ≫ (projectiveBundleIsoRelativeProj D).hom =
      (projectiveBundleIsoRelativeProj D').hom ≫ k →
    let r := ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase
    let s := ((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase
    ∀ (hk : k ≫ r = s ≫ g)
      (ψ : (Scheme.Modules.pullback k).obj
          (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) ⟶
        ((gradedSymmetricAlgebra T').obj D').obj.relativeProjTwistingSheaf 1),
      (Scheme.Modules.pullbackComp s g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hk.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp k r).inv.app D.obj ≫
        (Scheme.Modules.pullback k).map (relProjDegreeOneQuotient D) ≫ ψ =
        (Scheme.Modules.pullback s).map m ≫ relProjDegreeOneQuotient D' →
      ∃ θ : ((InvertibleSheaf.pullback a).obj (schemeTautologicalO1 D)).obj ⟶
          (schemeTautologicalO1 D').obj,
        ((Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
          (Scheme.Modules.pullbackCongr w.symm).hom.app D.obj ≫
          (Scheme.Modules.pullbackComp a π).inv.app D.obj ≫
          (Scheme.Modules.pullback a).map (schemeQuasicoherentDegreeOneQuotient D) ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj a (schemeTautologicalO1 D)).symm) ≫ θ =
          (Scheme.Modules.pullback π').map m ≫ schemeQuasicoherentDegreeOneQuotient D' := by
  intro π π' a w k hf r s hk ψ hψ
  refine (schemeQuasicoherentDegreeOneQuotient_comparison D).elim fun i hi => ?_
  refine (schemeQuasicoherentDegreeOneQuotient_comparison D').elim fun j hj => ?_
  exact @moduleQuotient_square_transport
    (Scheme.Modules.projectiveBundle (D.obj : T.Modules))
    (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules))
    ((gradedSymmetricAlgebra T).obj D).obj.relativeProj
    ((gradedSymmetricAlgebra T').obj D').obj.relativeProj T T' a k g
    (projectiveBundleIsoRelativeProj D).hom (projectiveBundleIsoRelativeProj D').hom
    ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase
    ((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase
    (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))
    (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules))
    (projectiveBundleIsoRelativeProj_toBase D) (projectiveBundleIsoRelativeProj_toBase D')
    hf hk w D.obj D'.obj m
    (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1)
    (((gradedSymmetricAlgebra T').obj D').obj.relativeProjTwistingSheaf 1)
    (schemeTautologicalO1 D).obj (schemeTautologicalO1 D').obj
    (relProjDegreeOneQuotient D) (relProjDegreeOneQuotient D')
    (schemeQuasicoherentDegreeOneQuotient D) (schemeQuasicoherentDegreeOneQuotient D')
    i j hi hj ψ hψ _ (InvertibleSheaf.pullback_obj_obj a (schemeTautologicalO1 D))

end HodgeAtoms.Stack
