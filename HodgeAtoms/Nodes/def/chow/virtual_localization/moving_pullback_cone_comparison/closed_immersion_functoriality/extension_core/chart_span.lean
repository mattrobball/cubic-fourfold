module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.realized_comparison
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack

/-- A surjection between quasi-coherent modules on an affine chart carries
a generating family to a generating family in the specified models. -/
theorem coneSpecialization_chartSpan {U : Scheme.{0}} [IsAffine U]
    {A M : DifferentialStackModules (schemeStack U)}
    (ha : A.IsQuasicoherent) (hm : M.IsQuasicoherent) (f : A ⟶ M) [Epi f]
    (A₁ M₁ J : U.Modules) (a : M₁ ≅ J)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bM : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
    {ι : Type} (x : ι → Γ(A₁, ⊤)) (y : ι → Γ(M₁, ⊤))
    (hx : Submodule.span Γ(U, ⊤) (Set.range x) = ⊤) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    (∀ j, (G.map f).val.app V (bA.hom.app (op ⊤) (ULift.up (x j))) =
      bM.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app a.hom ⊤ (y j)))) →
    Submodule.span Γ(U, ⊤) (Set.range y) = ⊤ := by
  intro G V h
  obtain ⟨i⟩ := regularSpecialization_topIso U
  obtain ⟨k,hk⟩ := regularSpecialization_modelSections U i
  obtain ⟨l,hl,sl⟩ := hk A A₁ bA
  obtain ⟨r,hr,sr⟩ := hk M J bM
  let F := f.val.app (op (schemeEtaleObj U (𝟙 U)))
  let u : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(J, ⊤) :=
    { toFun := fun z => r.symm (F (l z))
      map_add' := by intros; simp
      map_smul' := by
        intro c z
        apply r.injective
        rw [RingHom.id_apply, sr, sl, r.apply_symm_apply, r.apply_symm_apply]
        exact F.hom.map_smul (k c) _ }
  have hu := regularSpecialization_realizedArrow i f bA bM u l r hl hr
    (fun z => r.apply_symm_apply _)
  have sur := coneSpecialization_chartEpi ha hm f A₁ J bA bM u hu
  let e := (Scheme.Modules.sectionsFunctor (⊤ : U.Opens)).mapIso a
  let g : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤) := e.inv.hom.comp u
  have hg : Function.Surjective g :=
    (ConcreteCategory.bijective_of_isIso e.inv).surjective.comp sur
  have eq : y = g ∘ x := by
    funext j
    change y j = e.inv (u (x j))
    rw [hu _ _ (h j)]
    exact (ConcreteCategory.congr_hom e.hom_inv_id (y j)).symm
  have hh := congrArg (Submodule.map g) hx
  rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr hg] at hh
  rw [eq]
  exact (congrArg (Submodule.span Γ(U, ⊤)) (Set.range_comp (g := ⇑g) (f := x))).trans hh
end HodgeAtoms.Stack
