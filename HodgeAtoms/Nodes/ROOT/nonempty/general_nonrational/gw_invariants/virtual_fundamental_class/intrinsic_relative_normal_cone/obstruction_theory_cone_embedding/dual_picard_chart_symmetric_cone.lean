module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone
public import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import Oka.AlgebraicGeometry.Modules.CocycleTwist

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- The graded cone algebra of the symmetric algebra of a coherent quasicoherent
sheaf `D` on `U`: its degree-zero component is `𝒪_U`, its degree-one component is
the first symmetric power of `D` (coherent since `D` is), and it is generated in
degree one. -/
def dualPicardChartSymmetricConeAlgebra {U : Scheme.{u}} (D : QuasicoherentSheaf U)
    (hD : SheafOfModules.IsCoherent D.obj) : Cones.GradedConeAlgebra U where
  B := (gradedSymmetricAlgebra U).obj D
  zeroComponent := by
    haveI : IsIso ((ObjectProperty.ι _).map
        (GradedQuasicoherentAlgebra.one ((gradedSymmetricAlgebra U).obj D))) := by
      rw [ObjectProperty.ι_map, GradedQuasicoherentAlgebra.one_hom]
      haveI : IsIso (((gradedSymmetricAlgebra U).obj D).obj.toMon.one) := inferInstance
      let e := asIso (((gradedSymmetricAlgebra U).obj D).obj.toMon.one) ≪≫
        eqToIso (GradedQuasicoherentAlgebra.degree_obj_obj
          ((gradedSymmetricAlgebra U).obj D) 0).symm
      exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    exact isIso_of_reflects_iso
      (GradedQuasicoherentAlgebra.one ((gradedSymmetricAlgebra U).obj D)) (ObjectProperty.ι _)
  oneComponent_coherent := by
    haveI := hD
    rw [gradedSymmetricAlgebra_obj_obj_X]
    exact SheafOfModules.IsCoherent.of_iso (M := D.obj)
      (N := (SheafOfModules.symmetricPower U.sheaf 1).obj D.obj)
      ((SheafOfModules.symmetricPowerOneIso U.sheaf).app D.obj).symm
  generatedInDegreeOne := isGeneratedInDegreeOne_gradedSymmetricAlgebra D

/-- The degree-zero unit of the symmetric cone algebra is an isomorphism, as for
the graded symmetric algebra itself. -/
instance dualPicardChartSymmetricConeAlgebra_isIsoOne {U : Scheme.{u}}
    (D : QuasicoherentSheaf U) (hD : SheafOfModules.IsCoherent D.obj) :
    IsIso (dualPicardChartSymmetricConeAlgebra D hD).B.obj.toMon.one :=
  inferInstanceAs (IsIso (((gradedSymmetricAlgebra U).obj D).obj.toMon.one))

private theorem dualPicardChartSymmetricCone_scalingZero {U : Scheme.{u}}
    (B : HodgeAtoms.Cones.GradedConeAlgebra U) [IsIso B.B.obj.toMon.one] :
    let C := ((MorphismProperty.Over.forget _ _ U).obj
      ((gradedRelativeSpec U).obj (op B.B)).fst)
    let zero : C ⟶ (AffineSpace PUnit.{u + 1} U).asOver U := 0
    (CartesianMonoidalCategory.lift zero (𝟙 C)) ≫ (modObjGradedRelativeSpec B.B).smul =
      Over.homMk (((gradedRelativeSpec U).obj (op B.B)).fst.hom)
        (Category.comp_id _) ≫ gradedRelativeSpecVertex B.B := by
  simp only [gradedRelativeSpec_obj_fst]
  rw [show (modObjGradedRelativeSpec B.B).smul = gradedRelativeSpecSMul B.B from rfl]
  erw [lift_zero_comp_gradedRelativeSpecSMul]
  apply Over.OverMorphism.ext
  simp only [Over.toUnit_left, Over.comp_left, Over.homMk_left]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem dualPicardChartSymmetricCone_bridge {U : Scheme.{u}}
    (D : QuasicoherentSheaf U) (hD : SheafOfModules.IsCoherent D.obj)
    (W : U.AffineZariskiSite) (T : Over U) (hpre : T.hom ⁻¹ᵁ  W.1 = ⊤) :
    let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
      (dualPicardChartSymmetricConeAlgebra D hD).B
    let A : CommMon U.Modules := Q.obj
    letI : A.X.IsQuasicoherent := Q.property
    ∀ (z : T.left ⟶ A.relativeSpecCover.X W)
      (hz : (z ≫ A.relativeSpecCover.f W) ≫ A.relativeSpecToBase = T.hom)
      (s : Γ(A.X, W.1)),
      z.appLE ⊤ (T.hom ⁻¹ᵁ  W.1) (by simp)
          ((Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, W.1))).inv s) =
        (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1)
          ((CommMon.sectionsAlgHom (((relativeSpecHomIso U).hom.app (op Q)).app (op T)
            (Over.homMk (z ≫ A.relativeSpecCover.f W) hz)) W.1) s) := by
  intro Q A z hz s
  haveI : A.X.IsQuasicoherent := Q.property

  set ψz : A ⟶ T.hom.pushforwardStructureAlgebra :=
    ((relativeSpecHomIso U).hom.app (op Q)).app (op T)
      (Over.homMk (z ≫ A.relativeSpecCover.f W) hz) with hψz
  have hlift : CommMon.relativeSpecLift ψz = z ≫ A.relativeSpecCover.f W := by
    have h := congrArg Subtype.val ((A.relativeSpecHomEquiv T.hom).symm_apply_apply
      (⟨z ≫ A.relativeSpecCover.f W, hz⟩ :
        {t : T.left ⟶ A.relativeSpec // t ≫ A.relativeSpecToBase = T.hom}))
    simp only [CommMon.relativeSpecHomEquiv_symm_apply_coe] at h
    have hψz_eq : ψz = A.relativeSpecHomEquiv T.hom ⟨z ≫ A.relativeSpecCover.f W, hz⟩ := by
      rw [hψz, relativeSpecHomIso_hom_app_app]
      exact congrArg (A.relativeSpecHomEquiv T.hom) (Subtype.ext rfl)
    rw [← hψz_eq] at h
    exact h
  have hι2 : (T.hom ⁻¹ᵁ W.1).ι ≫ (z ≫ A.relativeSpecCover.f W) =
      (T.hom ⁻¹ᵁ W.1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
          (CommMon.sectionsAlgHom ψz W.1).toRingHom)) ≫ A.relativeSpecCover.f W := by
    rw [← hlift]
    exact CommMon.ι_relativeSpecLift ψz W
  haveI : IsIso (T.hom ⁻¹ᵁ W.1).ι :=
    hpre ▸ (inferInstanceAs (IsIso (Scheme.topIso T.left).hom) :
      IsIso (⊤ : T.left.Opens).ι)
  have hz2 : (T.hom ⁻¹ᵁ W.1).ι ≫ z =
      (T.hom ⁻¹ᵁ W.1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
          (CommMon.sectionsAlgHom ψz W.1).toRingHom)) :=
    (cancel_mono (A.relativeSpecCover.f W)).mp hι2
  have hz2' : z =
      (inv (T.hom ⁻¹ᵁ W.1).ι ≫ (T.hom ⁻¹ᵁ W.1).toSpecΓ) ≫
        Spec.map (CommRingCat.ofHom
          ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
            (CommMon.sectionsAlgHom ψz W.1).toRingHom)) := by
    have h3 := congrArg (fun f => inv (T.hom ⁻¹ᵁ W.1).ι ≫ f) hz2
    simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h3
    exact h3
  rw [hz2']
  refine (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE
    (inv (T.hom ⁻¹ᵁ W.1).ι ≫ (T.hom ⁻¹ᵁ W.1).toSpecΓ)
    (Spec.map (CommRingCat.ofHom
      ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
        (CommMon.sectionsAlgHom ψz W.1).toRingHom))) ⊤ (T.hom ⁻¹ᵁ W.1) (by simp)) _).trans ?_
  simp only [ConcreteCategory.comp_apply]
  refine (ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE
    (inv (T.hom ⁻¹ᵁ W.1).ι) (T.hom ⁻¹ᵁ W.1).toSpecΓ ⊤ (T.hom ⁻¹ᵁ W.1) (by simp)) _).trans ?_
  simp only [ConcreteCategory.comp_apply]
  have hSpec : (Spec.map (CommRingCat.ofHom
        ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
          (CommMon.sectionsAlgHom ψz W.1).toRingHom))).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, W.1))).inv s) =
    (Scheme.ΓSpecIso (CommRingCat.of Γ(T.left, T.hom ⁻¹ᵁ W.1))).inv
      ((CommRingCat.ofHom
        ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
          (CommMon.sectionsAlgHom ψz W.1).toRingHom)) s) := by
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom
        ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
          (CommMon.sectionsAlgHom ψz W.1).toRingHom))) s
    simp only [ConcreteCategory.comp_apply] at h
    exact h.symm
  refine ((congrArg (fun t => (inv (T.hom ⁻¹ᵁ W.1).ι).appLE ⊤ (T.hom ⁻¹ᵁ W.1) (by simp)
      ((T.hom ⁻¹ᵁ W.1).toSpecΓ.app ⊤ t)) hSpec)).trans ?_
  refine ((congrArg (fun t => (inv (T.hom ⁻¹ᵁ W.1).ι).appLE ⊤ (T.hom ⁻¹ᵁ W.1) (by simp) t)
    (ConcreteCategory.congr_hom (Scheme.Opens.toSpecΓ_appTop (T.hom ⁻¹ᵁ W.1))
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(T.left, T.hom ⁻¹ᵁ W.1))).inv
        ((CommRingCat.ofHom
          ((T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom.comp
            (CommMon.sectionsAlgHom ψz W.1).toRingHom)) s))))).trans ?_
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply, ← Functor.map_comp,
    RingHom.comp_apply, CommRingCat.ofHom_apply, Scheme.Opens.topIso_inv,
    Scheme.Opens.ι_image_top, Functor.map_inv, Scheme.Hom.appLE, Scheme.Hom.inv_appTop,
    Scheme.Opens.ι_appTop]
  haveI : IsIso (T.left.presheaf.map
      (homOfLE (show (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op) := by
    have htop : (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ = ⊤ := by
      rw [Scheme.Opens.ι_image_top]; exact hpre
    rw [htop]
    simp only [homOfLE_refl, Functor.map_id]
    infer_instance
  have hΓ : (Scheme.ΓSpecIso Γ(T.left, T.hom ⁻¹ᵁ W.1)).hom.hom'
      ((Scheme.ΓSpecIso Γ(T.left, T.hom ⁻¹ᵁ W.1)).inv.hom'
        ((CommRingCat.ofHom (CommMon.sectionsAlgHom ψz W.1).toRingHom ≫
          CommRingCat.ofHom
            (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom).hom' s)) =
    ((CommRingCat.ofHom (CommMon.sectionsAlgHom ψz W.1).toRingHom ≫
      CommRingCat.ofHom
        (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom).hom' s) := by
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(T.left, T.hom ⁻¹ᵁ W.1)).inv_hom_id
      ((CommRingCat.ofHom (CommMon.sectionsAlgHom ψz W.1).toRingHom ≫
        CommRingCat.ofHom
          (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom) s)
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  refine ((congrArg (fun t => (T.left.presheaf.map
      (homOfLE (show (T.hom ⁻¹ᵁ W.1) ≤ (inv (T.hom ⁻¹ᵁ W.1).ι) ⁻¹ᵁ ⊤ from by simp)).op).hom'
    (((inv (T.left.presheaf.map
      (homOfLE (show (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op)).hom')
      ((T.left.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (T.hom ⁻¹ᵁ W.1))).op).hom' t)))
    hΓ)).trans ?_
  simp only [CommRingCat.ofHom_apply, RingHom.comp_apply,
    Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    CommMon.sectionsAlgHom_apply, ConcreteCategory.comp_apply]
  apply (Function.LeftInverse.injective
    (f := ConcreteCategory.hom (T.left.presheaf.map (eqToHom hpre.symm).op))
    (g := ConcreteCategory.hom (T.left.presheaf.map (eqToHom hpre).op)) (by
      intro y
      simp [← ConcreteCategory.comp_apply, ← Functor.map_comp]))
  show (ConcreteCategory.hom (T.left.presheaf.map (eqToHom hpre.symm).op))
      ((ConcreteCategory.hom (T.left.presheaf.map _))
        ((ConcreteCategory.hom (inv (T.left.presheaf.map _)))
          ((ConcreteCategory.hom (T.left.presheaf.map _)) _))) =
    (ConcreteCategory.hom (T.left.presheaf.map (eqToHom hpre.symm).op)) _
  simp only [← ConcreteCategory.comp_apply]
  have htop : (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ = ⊤ := by
    rw [Scheme.Opens.ι_image_top]; exact hpre
  haveI : IsIso (homOfLE
      (show (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op :=
    ⟨eqToHom (congrArg Opposite.op htop), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hmorph2 : ((T.left.presheaf.map
        (eqToHom (Scheme.Opens.ι_image_top (T.hom ⁻¹ᵁ W.1))).op ≫
      inv (T.left.presheaf.map
        (homOfLE (show (T.hom ⁻¹ᵁ W.1).ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op)) ≫
    T.left.presheaf.map
      (homOfLE (show (T.hom ⁻¹ᵁ W.1) ≤ (inv (T.hom ⁻¹ᵁ W.1).ι) ⁻¹ᵁ ⊤ from by simp)).op) ≫
    T.left.presheaf.map (eqToHom hpre.symm).op =
      T.left.presheaf.map (eqToHom hpre.symm).op := by
    rw [← Functor.map_inv, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have hx : ((CommRingCat.ofHom (CommMon.sectionsAlgHom ψz W.1).toRingHom ≫
        CommRingCat.ofHom
          (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom).hom' s) =
      (ConcreteCategory.hom (Scheme.Modules.Hom.app ψz.hom.hom W.1)) s := by
    show (ConcreteCategory.hom (CommRingCat.ofHom
        (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1).toRingHom))
        ((ConcreteCategory.hom
          (CommRingCat.ofHom (CommMon.sectionsAlgHom ψz W.1).toRingHom)) s) = _
    simp
  rw [hmorph2, hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem dualPicardChartSymmetricCone_scalingHomogeneous_aux {U : Scheme.{u}}
    (B : GradedQuasicoherentAlgebra U) [IsIso B.obj.toMon.one]
    [((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X.IsQuasicoherent]
    (W : U.AffineZariskiSite) (T : Over U)
    (a : T ⟶ (AffineSpace PUnit.{u + 1} U).asOver U)
    (x : T.left ⟶ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.X W)
    (hx : x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecToBase = T.hom)
    (hpre : T.hom ⁻¹ᵁ W.1 = ⊤)
    (hbridge : ∀ (z : T.left ⟶ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.X W)
      (hz : (z ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecToBase = T.hom)
      (s : Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1)),
      z.appLE ⊤ (T.hom ⁻¹ᵁ W.1) (by simp)
          ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv s) =
        (T.hom.pushforwardStructureAlgebraSectionsRingEquiv W.1)
          ((CommMon.sectionsAlgHom (((relativeSpecHomIso U).hom.app (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B))).app (op T)
            (Over.homMk (z ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hz)) W.1) s)) :
    ∃ y : T.left ⟶ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.X W,
      y ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W =
        (CartesianMonoidalCategory.lift a
          (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hx) ≫
          (modObjGradedRelativeSpec B).smul).left ∧
      ∀ (n : ℕ) (b : Γ(B.obj.X n, W.1)),
        let f := (Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv
          ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b)
        y.appTop f = (AffineSpace.homAsOverEquiv T a PUnit.unit) ^ n * x.appTop f := by
    have hpb := ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).isPullback_relativeSpecCover W
    have h1 : T.hom =
        (x ≫ Spec.map (((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).toSectionsPresheaf.app (op W.1)) ≫ W.property.isoSpec.inv) ≫ W.1.ι := by
      rw [← hx, Category.assoc, ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover_f_relativeSpecToBase]
      rfl
    set y : T.left ⟶ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.X W := hpb.lift
      (x ≫ Spec.map (((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).toSectionsPresheaf.app (op W.1)) ≫ W.property.isoSpec.inv)
      (CartesianMonoidalCategory.lift a
        (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hx) ≫
        gradedRelativeSpecSMul B).left
      (by
        trans T.hom
        · exact h1.symm
        · exact (Over.w _).symm) with hydef
    have hy_eq : y ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W =
        (CartesianMonoidalCategory.lift a
          (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hx) ≫
          gradedRelativeSpecSMul B).left := hpb.lift_snd _ _ _
    refine ⟨y, hy_eq, fun n b => ?_⟩
    set ψx : ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj) ⟶ T.hom.pushforwardStructureAlgebra :=
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecHomEquiv T.hom
        ⟨x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W, hx⟩ with hψx
    set ψy : ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj) ⟶ T.hom.pushforwardStructureAlgebra :=
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecHomEquiv T.hom
        ⟨(CartesianMonoidalCategory.lift a
          (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hx) ≫
          gradedRelativeSpecSMul B).left, by exact Over.w _⟩ with hψy
    have hψy_eq : ψy = GradedQuasicoherentAlgebra.scaleHom B T.hom ψx
        (AffineSpace.homAsOverEquiv T a PUnit.unit) := by
      rw [hψy, hψx, ← relativeSpecHomIso_hom_app_app, relativeSpecHomIso_hom_app_app]
      have h := relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul B a
        (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hx)
      rw [relativeSpecHomIso_hom_app_app, relativeSpecHomIso_hom_app_app] at h
      exact h
    have hz_y : (y ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecToBase = T.hom := by
      rw [hy_eq]; exact Over.w _
    have hz_x : (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecToBase = T.hom := hx
    have hBy := hbridge y hz_y ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b)
    have hBx := hbridge x hz_x ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b)
    have hψz_y : ((relativeSpecHomIso U).hom.app (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B))).app (op T)
        (Over.homMk (y ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hz_y) = ψy := by
      rw [hψy, relativeSpecHomIso_hom_app_app]
      exact congrArg _ (Subtype.ext hy_eq)
    have hψz_x : ((relativeSpecHomIso U).hom.app (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B))).app (op T)
        (Over.homMk (x ≫ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.f W) hz_x) = ψx := by
      rw [hψx, relativeSpecHomIso_hom_app_app]
      rfl
    rw [hψz_y] at hBy
    rw [hψz_x] at hBx
    have key : ∀ (z : T.left ⟶ ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).relativeSpecCover.X W),
        (T.left.presheaf.map (eqToHom hpre).op)
          (z.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b))) =
        z.appLE ⊤ (T.hom ⁻¹ᵁ W.1) (by simp)
          ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b)) := by
      intro z
      have e1 := DFunLike.congr_fun (congrArg ConcreteCategory.hom
        (Scheme.Hom.appLE_map' (f := z) (U := ⊤) (V := z ⁻¹ᵁ ⊤) (V' := ⊤) le_rfl
          (Scheme.Hom.preimage_top z)))
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b))
      have e2 := DFunLike.congr_fun (congrArg ConcreteCategory.hom
        (Scheme.Hom.appLE_map' (f := z) (U := ⊤) (V := T.hom ⁻¹ᵁ W.1) (V' := ⊤) (by simp) hpre))
        ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b))
      simp only [ConcreteCategory.comp_apply] at e1 e2
      erw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, ← e1, ← e2]
      simp [← Functor.map_comp]
    have hinj : Function.Injective (T.left.presheaf.map (eqToHom hpre).op) := by
      intro p q hpq
      have h2 := congrArg (T.left.presheaf.map (eqToHom hpre.symm).op) hpq
      simpa [← Functor.map_comp] using h2
    apply hinj
    change (T.left.presheaf.map (eqToHom hpre).op)
        (y.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b))) =
      (T.left.presheaf.map (eqToHom hpre).op)
        ((AffineSpace.homAsOverEquiv T a PUnit.unit) ^ n *
          x.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ(((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj).X, W.1))).inv ((GradedQuasicoherentAlgebra.ιTotal B n).app W.1 b)))
    rw [map_mul, key, key, hBy, hBx]
    have hcomp : ((GradedQuasicoherentAlgebra.ιTotal B n) ≫ ψy.hom.hom).app W.1 b =
        ((GradedQuasicoherentAlgebra.ιTotal B n) ≫ ψx.hom.hom ≫
          (Scheme.Modules.pushforward T.hom).map
            (Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules)
              ((AffineSpace.homAsOverEquiv T a PUnit.unit) ^ n))).app W.1 b :=
      by
        rw [hψy_eq]
        exact congrFun (congrArg (fun f => f.app W.1)
          (GradedQuasicoherentAlgebra.ιTotal_scaleHom B T.hom ψx
            (AffineSpace.homAsOverEquiv T a PUnit.unit) n)) b
    rw [CommMon.sectionsAlgHom_apply, CommMon.sectionsAlgHom_apply]
    erw [← Scheme.Modules.Hom.comp_app_apply, hcomp]
    simp only [Scheme.Modules.Hom.comp_app_apply, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.globalSectionsSmul_app,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
      Scheme.Modules.smul_apply, smul_eq_mul, map_pow]
    erw [Scheme.Modules.globalSectionsSmul_app]
    erw [Scheme.Modules.smul_apply]
    simp only [smul_eq_mul, ← map_pow]
    congr 1

private theorem dualPicardChartSymmetricCone_scalingHomogeneous {U : Scheme.{u}}
    (D : QuasicoherentSheaf U) (hD : SheafOfModules.IsCoherent D.obj) :
    let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
      (dualPicardChartSymmetricConeAlgebra D hD).B
    let A : CommMon U.Modules := Q.obj
    letI : A.X.IsQuasicoherent := Q.property
    ∀ (W : U.AffineZariskiSite) (T : Over U)
      (a : T ⟶ (AffineSpace PUnit.{u + 1} U).asOver U)
      (x : T.left ⟶ A.relativeSpecCover.X W)
      (hx : x ≫ A.relativeSpecCover.f W ≫ A.relativeSpecToBase = T.hom),
      let xOver : T ⟶ Over.mk A.relativeSpecToBase :=
        Over.homMk (x ≫ A.relativeSpecCover.f W) <| (Category.assoc _ _ _).trans hx
      ∃ y : T.left ⟶ A.relativeSpecCover.X W,
        y ≫ A.relativeSpecCover.f W =
          (CartesianMonoidalCategory.lift a xOver ≫
            (modObjGradedRelativeSpec (dualPicardChartSymmetricConeAlgebra D hD).B).smul).left ∧
        ∀ (n : ℕ) (b : Γ((dualPicardChartSymmetricConeAlgebra D hD).B.obj.X n, W.1)),
          let f := (Scheme.ΓSpecIso (CommRingCat.of Γ(A.X, W.1))).inv
            ((GradedQuasicoherentAlgebra.ιTotal
              (dualPicardChartSymmetricConeAlgebra D hD).B n).app W.1 b)
          y.appTop f = (AffineSpace.homAsOverEquiv T a PUnit.unit) ^ n * x.appTop f := by
  intro Q A W T a x hx
  have h1 : T.hom =
      (x ≫ Spec.map (A.toSectionsPresheaf.app (op W.1)) ≫ W.property.isoSpec.inv) ≫ W.1.ι := by
    rw [← hx, Category.assoc, A.relativeSpecCover_f_relativeSpecToBase]
    rfl
  have hpre : T.hom ⁻¹ᵁ W.1 = ⊤ := by
    rw [h1, Scheme.Hom.comp_preimage]
    have hιp : W.1.ι ⁻¹ᵁ W.1 = ⊤ := by
      ext ⟨y, hy⟩
      simp [hy]
    rw [hιp]
    simp
  haveI : A.X.IsQuasicoherent := Q.property
  exact dualPicardChartSymmetricCone_scalingHomogeneous_aux
    (dualPicardChartSymmetricConeAlgebra D hD).B W T a x hx hpre
    (dualPicardChartSymmetricCone_bridge D hD W T hpre)

/-- The cone structure on the relative spectrum of the symmetric algebra of `D`:
the vertex is the contraction vertex of the graded relative spectrum and the
scaling is the contraction action of the affine line. -/
def dualPicardChartSymmetricCone {U : Scheme.{u}} (D : QuasicoherentSheaf U)
    (hD : SheafOfModules.IsCoherent D.obj) :
    Cones.Cone U (dualPicardChartSymmetricConeAlgebra D hD) where
  vertex := gradedRelativeSpecVertex (dualPicardChartSymmetricConeAlgebra D hD).B
  scaling := modObjGradedRelativeSpec _
  scaling_zero := dualPicardChartSymmetricCone_scalingZero (dualPicardChartSymmetricConeAlgebra D hD)
  scaling_homogeneous := dualPicardChartSymmetricCone_scalingHomogeneous D hD

/-- The underlying graded algebra of the symmetric cone algebra of `D` is the graded
symmetric algebra of `D`. -/
theorem dualPicardChartSymmetricConeAlgebra_B {U : Scheme.{u}} (D : QuasicoherentSheaf U)
    (hD : SheafOfModules.IsCoherent D.obj) :
    (dualPicardChartSymmetricConeAlgebra D hD).B = (gradedSymmetricAlgebra U).obj D := by
  rfl

/-- The vertex of the symmetric cone is the graded relative Spec vertex. -/
theorem dualPicardChartSymmetricCone_vertex {U : Scheme.{u}} (D : QuasicoherentSheaf U)
    (hD : SheafOfModules.IsCoherent D.obj) :
    (dualPicardChartSymmetricCone D hD).vertex =
      gradedRelativeSpecVertex (dualPicardChartSymmetricConeAlgebra D hD).B := by
  rfl

/-- The scaling of the symmetric cone is the scaling of the graded relative spectrum. -/
theorem dualPicardChartSymmetricCone_scaling {U : Scheme.{u}} (D : QuasicoherentSheaf U)
    (hD : SheafOfModules.IsCoherent D.obj) :
    (dualPicardChartSymmetricCone D hD).scaling =
      modObjGradedRelativeSpec (dualPicardChartSymmetricConeAlgebra D hD).B := by
  rfl

end HodgeAtoms
