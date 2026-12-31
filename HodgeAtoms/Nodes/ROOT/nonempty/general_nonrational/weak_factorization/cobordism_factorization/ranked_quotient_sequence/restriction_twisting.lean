module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.twisting_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.pullback_tensorPow_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

namespace HodgeAtoms

/-- The sheaves `i^* 𝒪(d)` on a scheme mapping to a relative `Proj` are the tensor powers of a line
bundle isomorphic to `i^* 𝒪(1)`, compatibly with the unit, with products of homogeneous
coordinates, and with the identification in degree one. -/
@[blueprint "HodgeAtoms.exists_restrictedTwistingSheaf_tensorPow_iso"]
theorem exists_restrictedTwistingSheaf_tensorPow_iso {X Y : Scheme.{0}}
    (A : QuasiCoherentGradedAlgebra Y)
    (h : ∀ U : Y.Opens, IsAffineOpen U →
      ⨆ f : A.obj.gradedSectionsGrading U 1,
        Proj.basicOpen (A.obj.gradedSectionsGrading U) f = ⊤)
    (i : X ⟶ A.obj.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.obj.relativeProjToBase = p)
    (L : X.Modules)
    (e : L ≅ (Scheme.Modules.pullback i).obj (A.obj.relativeProjTwistingSheaf 1)) :
    ∃ tw : ∀ d : ℕ, (Scheme.Modules.pullback i).obj (A.obj.relativeProjTwistingSheaf (d : ℤ)) ≅
        TauCeti.tensorPow L d,
      (∀ W : Y.affineOpens,
        (tw 0).hom.app (p ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A.obj i p hi W.1 0
            (GradedMonoid.GOne.one (A := fun n => Γ(A.obj.X n, W.1)))) =
          (1 : Γ(X, p ⁻¹ᵁ W.1))) ∧
      (∀ (W : Y.affineOpens) (m n : ℕ) (a : Γ(A.obj.X m, W.1)) (b : Γ(A.obj.X n, W.1)),
        (tw (m + n)).hom.app (p ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A.obj i p hi W.1 (m + n)
            (GradedMonoid.GMul.mul (A := fun n => Γ(A.obj.X n, W.1)) a b)) =
          (TauCeti.tensorPowAddIso L n m).hom.app (p ⁻¹ᵁ W.1)
            (tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (U := p ⁻¹ᵁ W.1)
              ((tw m).hom.app (p ⁻¹ᵁ W.1)
                (restrictedProjCoordinateSection A.obj i p hi W.1 m a))
              ((tw n).hom.app (p ⁻¹ᵁ W.1)
                (restrictedProjCoordinateSection A.obj i p hi W.1 n b)))) ∧
      ∀ (W : Y.affineOpens) (a : Γ(A.obj.X 1, W.1))
        (hV : p ⁻¹ᵁ W.1 ≤ i ⁻¹ᵁ (A.obj.relativeProjToBase ⁻¹ᵁ W.1)),
        (tw 1).hom.app (p ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A.obj i p hi W.1 1 a) =
          tmulRight L (L := TauCeti.tensorPow L 0) (U := p ⁻¹ᵁ W.1)
            (1 : Γ(X, p ⁻¹ᵁ W.1))
            (e.inv.app (p ⁻¹ᵁ W.1) (i.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf 1)
              (A.obj.relativeProjToBase ⁻¹ᵁ W.1) (p ⁻¹ᵁ W.1) hV
              ((A.obj.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W.1 a))) := by
  obtain ⟨μ, hμ⟩ := exists_tensorPow_twistingSheaf_coordinates A h
  let M := A.obj.relativeProjTwistingSheaf 1
  let F := Scheme.Modules.pullback i
  let tw : ∀ d : ℕ, F.obj (A.obj.relativeProjTwistingSheaf (d : ℤ)) ≅ TauCeti.tensorPow L d :=
    fun d => F.mapIso (μ d).symm ≪≫ F.mapTensorPowIso M d ≪≫ TauCeti.tensorPowMapIso e.symm d
  refine ⟨tw, ?_⟩
  have key : ∀ W : Y.affineOpens,
      ∃ (hV : p ⁻¹ᵁ W.1 ≤ i ⁻¹ᵁ (A.obj.relativeProjToBase ⁻¹ᵁ W.1)),
        ∀ (d : ℕ) (a : Γ(A.obj.X d, W.1)),
          restrictedProjCoordinateSection A.obj i p hi W.1 d a =
            i.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf (d : ℤ))
              (A.obj.relativeProjToBase ⁻¹ᵁ W.1) (p ⁻¹ᵁ W.1) hV
              ((A.obj.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W.1 a) := by
    intro W
    exact ⟨by rw [← Scheme.Hom.comp_preimage, hi],
      fun d a => restrictedProjCoordinateSection_def A.obj i p hi W.1 d a⟩
  have nat : ∀ (W : Y.affineOpens)
      (hV : p ⁻¹ᵁ W.1 ≤ i ⁻¹ᵁ (A.obj.relativeProjToBase ⁻¹ᵁ W.1)) (d : ℕ)
      (a : Γ(A.obj.X d, W.1)),
      (tw d).hom.app (p ⁻¹ᵁ W.1) (i.pullbackSectionsLE (A.obj.relativeProjTwistingSheaf (d : ℤ))
          (A.obj.relativeProjToBase ⁻¹ᵁ W.1) (p ⁻¹ᵁ W.1) hV
          ((A.obj.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W.1 a)) =
        (TauCeti.tensorPowMap e.inv d).app (p ⁻¹ᵁ W.1) ((F.mapTensorPowIso M d).hom.app (p ⁻¹ᵁ W.1)
          (i.pullbackSectionsLE (TauCeti.tensorPow M d) (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
            (p ⁻¹ᵁ W.1) hV ((μ d).inv.app (A.obj.relativeProjToBase ⁻¹ᵁ W.1)
              ((A.obj.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl).app W.1 a)))) := by
    intro W hV d a
    have htw : (tw d).hom =
        F.map (μ d).inv ≫ (F.mapTensorPowIso M d).hom ≫ TauCeti.tensorPowMap e.inv d := by
      simp only [tw, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, TauCeti.tensorPowMapIso_hom]
    rw [htw]
    refine Eq.trans ?_ (congrArg (fun z => (TauCeti.tensorPowMap e.inv d).app (p ⁻¹ᵁ W.1)
      ((F.mapTensorPowIso M d).hom.app (p ⁻¹ᵁ W.1) z))
      (Scheme.Hom.pullbackSectionsLE_naturality i _ _ _ hV (μ d).inv _))
    rfl
  refine ⟨fun W => ?_, fun W m n a b => ?_, fun W a hV => ?_⟩
  · obtain ⟨hV, hres⟩ := key W
    rw [hres 0]
    refine (nat W hV 0 _).trans ?_
    rw [(hμ W).1]
    exact tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_one i M L e.inv _ _ hV
  · obtain ⟨hV, hres⟩ := key W
    rw [hres (m + n), hres m, hres n]
    refine (nat W hV (m + n) _).trans (Eq.trans ?_ (congrArg₂ (fun s t =>
      (TauCeti.tensorPowAddIso L n m).hom.app (p ⁻¹ᵁ W.1)
        (tmulRight (TauCeti.tensorPow L n) (L := TauCeti.tensorPow L m) (U := p ⁻¹ᵁ W.1) s t))
      (nat W hV m a) (nat W hV n b)).symm)
    rw [(hμ W).2.1 m n a b]
    exact tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_add i M L e.inv _ _ hV m n _ _
  · obtain ⟨_, hres⟩ := key W
    rw [hres 1]
    refine (nat W hV 1 a).trans ?_
    rw [(hμ W).2.2 a]
    exact tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_tmulRight i M L e.inv _ _ hV _

end HodgeAtoms
