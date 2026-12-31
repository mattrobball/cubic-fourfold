module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
import TauCeti.AlgebraicGeometry.RelativeProj.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The chart Veronese isomorphisms are compatible with restriction to the
affine basic opens of the gluing diagram. -/
@[blueprint "relative_proj_veronese_naturality"]
theorem relativeProjVeroneseChartIso_naturality {X : Scheme}
    (A : GradedQuasicoherentAlgebra X) (d : ℕ) [NeZero d]
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (veroneseGradedAlgebra A d).obj.relativeProjFunctor.map i ≫
        (relativeProjVeroneseChartIso A d V).hom =
      (relativeProjVeroneseChartIso A d U).hom ≫ A.obj.relativeProjFunctor.map i := by
  -- The second Veronese section map commutes with restriction of sections.
  have hcompat : ∀ {W₁ W₂ : X.Opens} (g : W₁ ⟶ W₂),
      (((veroneseGradedAlgebra A d).obj.restrictGradedSectionsGradedHom g).comp
        ((veroneseSectionMaps A d).2 W₂)) =
      (((veroneseSectionMaps A d).2 W₁).comp
        (TauCeti.GradedAlgebra.veroneseMap d (A.obj.restrictGradedSectionsGradedHom g))) := by
    intro W₁ W₂ g
    have key : ∀ w : DirectSum ℕ (fun k ↦
        TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d k),
        (((veroneseGradedAlgebra A d).obj.restrictGradedSectionsGradedHom g).comp
          ((veroneseSectionMaps A d).2 W₂))
            (DirectSum.coeAddMonoidHom
              (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d) w) =
          (((veroneseSectionMaps A d).2 W₁).comp
            (TauCeti.GradedAlgebra.veroneseMap d
              (A.obj.restrictGradedSectionsGradedHom g)))
            (DirectSum.coeAddMonoidHom
              (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d) w) := by
      intro w
      induction w using DirectSum.induction_on with
      | zero => simp
      | of k z =>
        rw [DirectSum.coeAddMonoidHom_of, GradedRingHom.comp_apply, GradedRingHom.comp_apply]
        have h₂ := veroneseSectionMaps_snd_of A d W₂ k z
        have hz'mem : (TauCeti.GradedAlgebra.veroneseMap d
            (A.obj.restrictGradedSectionsGradedHom g)) z.1 ∈
            TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₁) d k :=
          (TauCeti.GradedAlgebra.veroneseMap d
            (A.obj.restrictGradedSectionsGradedHom g)).map_mem z.2
        set z' : TauCeti.GradedAlgebra.veroneseGrading
            (A.obj.gradedSectionsGrading W₁) d k :=
          ⟨(TauCeti.GradedAlgebra.veroneseMap d
            (A.obj.restrictGradedSectionsGradedHom g)) z.1, hz'mem⟩ with hz'def
        have h₁ := veroneseSectionMaps_snd_of A d W₁ k z'
        have hcomp : z'.1.1 (d * k) =
            (A.obj.X (d * k)).presheaf.map g.op (z.1.1 (d * k)) := by
          have hcoe : z'.1.1 = A.obj.restrictGradedSections g z.1.1 :=
            (TauCeti.GradedAlgebra.coe_veroneseMap_apply d
              (A.obj.restrictGradedSectionsGradedHom g) z.1).trans
              (CommMon.restrictGradedSectionsGradedHom_apply A.obj g z.1.1)
          rw [hcoe, CommMon.restrictGradedSections_apply]
        show ((veroneseGradedAlgebra A d).obj.restrictGradedSectionsGradedHom g)
            (((veroneseSectionMaps A d).2 W₂).toRingHom.toFun z.1) =
          ((veroneseSectionMaps A d).2 W₁).toRingHom.toFun z'.1
        rw [h₂, h₁, hcomp, CommMon.restrictGradedSectionsGradedHom_apply]
        erw [CommMon.restrictGradedSections_of]
        exact congrArg (DirectSum.of _ k)
          (veroneseGradedAlgebra_X_presheaf_map_eqToHom_app A d k g (z.1.1 (d * k)))
      | add w₁ w₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
    apply GradedRingHom.ext
    intro x
    have hx := key (DirectSum.decompose
      (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d) x)
    have hdecomp : DirectSum.coeAddMonoidHom
        (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d)
        (DirectSum.decompose
          (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d) x) = x :=
      (DirectSum.decompose
        (TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading W₂) d)).symm_apply_apply x
    rwa [hdecomp] at hx
  -- Naturality of the absolute Veronese isomorphism for the restriction map.
  have hnat := AlgebraicGeometry.Proj.map_veroneseMap_comp_veroneseIso_hom d
    (A.obj.restrictGradedSectionsGradedHom
      ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (A.obj.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
  rw [relativeProjVeroneseChartIso_hom, relativeProjVeroneseChartIso_hom,
    AlgebraicGeometry.Proj.mapIso_hom, AlgebraicGeometry.Proj.mapIso_hom]
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hnat.symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
  exact (AlgebraicGeometry.Proj.map_comp _ _ _ _).symm.trans
    ((AlgebraicGeometry.Proj.map_congr
      (hcompat ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)).symm _ _).trans
      (AlgebraicGeometry.Proj.map_comp _ _ _ _))

end HodgeAtoms
