module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_value
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.model_sections
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameSectionMaps {U : Scheme.{0}}
    {A B M : DifferentialStackModules (schemeStack U)}
    {V W J : U.Modules}
    (a : uliftModulePresheaf.{1} U.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (b : uliftModulePresheaf.{1} U.ringCatSheaf.obj W.val ≅ schemeEtaleZariskiModulePresheaf U B)
    (m : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (d : A ⟶ B) (f g : A ⟶ M) (k : B ⟶ M) (h : f - g = d ≫ k) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let T := op (AsSmall.up.obj (⊤ : U.Opens))
    ∃ (d' : Γ(V, ⊤) →ₗ[Γ(U, ⊤)] Γ(W, ⊤))
      (f' g' : Γ(V, ⊤) →ₗ[Γ(U, ⊤)] Γ(J, ⊤))
      (k' : Γ(W, ⊤) →ₗ[Γ(U, ⊤)] Γ(J, ⊤)),
      (∀ x y, (G.map d).val.app T (a.hom.app (op ⊤) (ULift.up x)) =
          b.hom.app (op ⊤) (ULift.up y) → d' x = y) ∧
      (∀ x y, (G.map f).val.app T (a.hom.app (op ⊤) (ULift.up x)) =
          m.hom.app (op ⊤) (ULift.up y) → f' x = y) ∧
      (∀ x y, (G.map g).val.app T (a.hom.app (op ⊤) (ULift.up x)) =
          m.hom.app (op ⊤) (ULift.up y) → g' x = y) ∧
      ∀ x, f' x - g' x = k' (d' x) := by
  intro G T
  obtain ⟨i⟩ := regularSpecialization_topIso U
  obtain ⟨r, hr⟩ := regularSpecialization_modelSections U i
  obtain ⟨e, he, se⟩ := hr A V a
  obtain ⟨l, hl, sl⟩ := hr B W b
  obtain ⟨j, hj, sj⟩ := hr M J m
  let Z := op (schemeEtaleObj U (𝟙 U))
  have lift {X Y : DifferentialStackModules (schemeStack U)}
      {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] [Module Γ(U, ⊤) X'] [Module Γ(U, ⊤) Y']
      (u : X' ≃+ X.val.obj Z) (v : Y' ≃+ Y.val.obj Z)
      (hu : ∀ (c : Γ(U, ⊤)) x, u (c • x) = r c • u x)
      (hv : ∀ (c : Γ(U, ⊤)) x, v (c • x) = r c • v x)
      (p : X ⟶ Y) : ∃ p' : X' →ₗ[Γ(U, ⊤)] Y', ∀ x, v (p' x) = p.val.app Z (u x) := by
    refine ⟨{ toFun := fun x => v.symm ((p.val.app Z).hom (u x))
              map_add' := fun x y => by simp
              map_smul' := fun c x => v.injective ?_ }, fun _ => v.apply_symm_apply _⟩
    simp [hu, hv]
  obtain ⟨d', hd⟩ := lift e l se sl d
  obtain ⟨f', hf⟩ := lift e j se sj f
  obtain ⟨g', hg⟩ := lift e j se sj g
  obtain ⟨k', hk⟩ := lift l j sl sj k
  refine ⟨d', f', g', k', ?_, ?_, ?_, ?_⟩
  · intro x y eq
    apply l.injective
    rw [hd, he, hl]
    exact regularSpecialization_modelNaturality U i d _ _ eq
  · intro x y eq
    apply j.injective
    rw [hf, he, hj]
    exact regularSpecialization_modelNaturality U i f _ _ eq
  · intro x y eq
    apply j.injective
    rw [hg, he, hj]
    exact regularSpecialization_modelNaturality U i g _ _ eq
  · intro x
    apply j.injective
    rw [map_sub, hf, hg, hk, hd]
    exact congrArg (fun t => t.val.app Z (e x)) h

end HodgeAtoms.Stack
