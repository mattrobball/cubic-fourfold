module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_gradedFunctional {U P T : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (r : T ⟶ U) :
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    ∀ w : I.AssociatedGraded →+* Γ(T, ⊤),
      w.comp (algebraMap Γ(P, ⊤) _) = (r ≫ i).appTop.hom →
      ∃ u : Γ(i.conormal.obj, ⊤) →ₛₗ[r.appTop.hom] Γ(T, ⊤),
        ∀ x : I, u (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x
            ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤,isAffineOpen_top P⟩).ge x.property)))) =
          w (Ideal.AssociatedGraded.mk I 1 ⟨x,by simp⟩) := by
  intro I w hw
  obtain ⟨e,sc,ev⟩ := regularSpecialization_conormalSections i
  let v := (w.toAddMonoidHom.comp (Ideal.AssociatedGraded.ofCotangent I).toAddMonoidHom).comp
    e.symm.toAddMonoidHom
  have hs (s : Γ(U, ⊤)) (y : Γ(i.conormal.obj, ⊤)) : v (s • y) = r.appTop s * v y := by
    obtain ⟨a,rfl⟩ := i.app_surjective ⊤ (isAffineOpen_top P) s
    obtain ⟨z,rfl⟩ := e.surjective y
    change v (i.appTop a • e z) = _
    rw [← sc a z]
    change w (Ideal.AssociatedGraded.ofCotangent I (e.symm (e (a • z)))) =
      r.appTop (i.appTop a) * w (Ideal.AssociatedGraded.ofCotangent I (e.symm (e z)))
    rw [e.symm_apply_apply,e.symm_apply_apply,← IsScalarTower.algebraMap_smul (Γ(P, ⊤) ⧸ I),
      map_smul,Algebra.smul_def,IsScalarTower.algebraMap_apply Γ(P, ⊤) (Γ(P, ⊤) ⧸ I)
        I.AssociatedGraded a |>.symm,map_mul]
    exact congrArg (· * _) (DFunLike.congr_fun hw a)
  refine ⟨{ v with map_smul' := hs },fun x => ?_⟩
  rw [← ev]
  change w (Ideal.AssociatedGraded.ofCotangent I (e.symm (e (I.toCotangent x)))) = _
  rw [e.symm_apply_apply,Ideal.AssociatedGraded.ofCotangent_toCotangent]
end HodgeAtoms.Stack
