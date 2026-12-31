module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The canonical isomorphism `Proj_X(A^(d)) ≅ Proj_X(A)` over `X` obtained by gluing
the isomorphisms over the affine opens of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso"]
noncomputable def relativeProjVeroneseIso {X : Scheme}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d] :
    Over.mk (veroneseGradedAlgebra A d).obj.relativeProjToBase ≅
      Over.mk A.obj.relativeProjToBase := by
  let α : (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor ≅
      A.obj.relativeProjGluingData.functor :=
    NatIso.ofComponents (relativeProjVeroneseChartIso A d)
      (fun i ↦ relativeProjVeroneseChartIso_naturality A d i)
  let e : colimit (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor ≅
      colimit A.obj.relativeProjGluingData.functor :=
    HasColimit.isoOfNatIso α
  refine Over.isoMk (e : (veroneseGradedAlgebra A d).obj.relativeProj ≅ A.obj.relativeProj) ?_
  dsimp only [Over.mk_left, Over.mk_hom]
  let fA : colimit A.obj.relativeProjGluingData.functor ⟶ X := A.obj.relativeProjToBase
  let fV : colimit (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor ⟶ X :=
    (veroneseGradedAlgebra A d).obj.relativeProjToBase
  change e.hom ≫ fA = fV
  refine colimit.hom_ext fun (U : X.AffineZariskiSite) ↦ ?_
  have hι : colimit.ι (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor U ≫ e.hom =
      α.hom.app U ≫ colimit.ι A.obj.relativeProjGluingData.functor U :=
    HasColimit.ι_isoOfNatIso_hom α U
  rw [← Category.assoc, hι, Category.assoc]
  have hA : colimit.ι A.obj.relativeProjGluingData.functor U ≫ fA =
      Proj.toSpecCoeff (A.obj.gradedSectionsGrading U.toOpens) ≫ U.property.fromSpec :=
    A.obj.relativeProjCover_f_relativeProjToBase U
  have hV : colimit.ι (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor U ≫ fV =
      Proj.toSpecCoeff ((veroneseGradedAlgebra A d).obj.gradedSectionsGrading U.toOpens) ≫
        U.property.fromSpec :=
    (veroneseGradedAlgebra A d).obj.relativeProjCover_f_relativeProjToBase U
  change α.hom.app U ≫ (colimit.ι A.obj.relativeProjGluingData.functor U ≫ fA) =
    colimit.ι (veroneseGradedAlgebra A d).obj.relativeProjGluingData.functor U ≫ fV
  rw [hA, hV]
  let chartHom : Proj ((veroneseGradedAlgebra A d).obj.gradedSectionsGrading U.toOpens) ⟶
      Proj (A.obj.gradedSectionsGrading U.toOpens) :=
    (relativeProjVeroneseChartIso A d U).hom
  change chartHom ≫
      (Proj.toSpecCoeff (A.obj.gradedSectionsGrading U.toOpens) ≫ U.property.fromSpec) =
    Proj.toSpecCoeff ((veroneseGradedAlgebra A d).obj.gradedSectionsGrading U.toOpens) ≫
      U.property.fromSpec
  rw [← Category.assoc]
  congr 1
  let 𝒜 := A.obj.gradedSectionsGrading U.toOpens
  let _ : GradedAlgebra (TauCeti.GradedAlgebra.veroneseGrading 𝒜 d) :=
    TauCeti.GradedAlgebra.instGradedAlgebraVeroneseGrading 𝒜 d
  have hchart : chartHom =
      (Proj.mapIso ((veroneseSectionMaps A d).2 U.toOpens) ((veroneseSectionMaps A d).1 U.toOpens)
        (veroneseSectionMaps_inverse A d U.toOpens).1
        (veroneseSectionMaps_inverse A d U.toOpens).2).hom ≫
      (Proj.veroneseIso 𝒜 d).hom := rfl
  rw [hchart, Category.assoc, Proj.veroneseIso_hom_toSpecCoeff, Proj.mapIso_hom]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  change ((veroneseSectionMaps A d).2 U.toOpens).toRingHom
      (algebraMap Γ(X, U.toOpens) _ r) =
    algebraMap Γ(X, U.toOpens) _ r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← map_one ((veroneseSectionMaps A d).2 U.toOpens).toRingHom]
  have h1 : (1 : TauCeti.GradedAlgebra.veronese 𝒜 d) ∈
      TauCeti.GradedAlgebra.veroneseGrading 𝒜 d 0 :=
    SetLike.GradedOne.one_mem
  have hr : r • (1 : TauCeti.GradedAlgebra.veronese 𝒜 d) ∈
      TauCeti.GradedAlgebra.veroneseGrading 𝒜 d 0 :=
    Submodule.smul_mem _ r h1
  unfold veroneseSectionMaps
  dsimp only [RingHom.comp_apply]
  change DirectSum.toSemiring _ _ _ (DirectSum.decompose (TauCeti.GradedAlgebra.veroneseGrading 𝒜 d)
        (r • 1)) =
    r • DirectSum.toSemiring _ _ _ (DirectSum.decompose (TauCeti.GradedAlgebra.veroneseGrading 𝒜 d)
        1)
  rw [DirectSum.decompose_of_mem _ hr, DirectSum.decompose_of_mem _ h1]
  rw [DirectSum.toSemiring_of, DirectSum.toSemiring_of]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [show ((r • (1 : TauCeti.GradedAlgebra.veronese 𝒜 d) :
        TauCeti.GradedAlgebra.veronese 𝒜 d) : ⨁ n, Γ(A.obj.X n, U.toOpens)) =
      r • ((1 : TauCeti.GradedAlgebra.veronese 𝒜 d) : ⨁ n, Γ(A.obj.X n, U.toOpens)) from rfl]
  have hsmul : ∀ {M N : X.Modules} (h : M = N) (x : Γ(M, U.toOpens)),
      (eqToHom h).app U.toOpens (r • x) = r • (eqToHom h).app U.toOpens x := by
    intro M N h x; subst h; rfl
  rw [DirectSum.smul_apply]
  erw [hsmul]
  exact (DirectSum.lof Γ(X, U.toOpens) ℕ
    (fun j ↦ Γ((veroneseGradedAlgebra A d).obj.X j, U.toOpens)) 0).map_smul r _

end HodgeAtoms
