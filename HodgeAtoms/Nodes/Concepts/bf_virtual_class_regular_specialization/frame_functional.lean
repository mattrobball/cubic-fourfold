module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameFunctional {U P T : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (r : T ⟶ U) :
    let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
    let R := Γ(P, ⊤) ⧸ I
    ∀ (k : R ≃+* Γ(U, ⊤)) (e : I.Cotangent ≃+ Γ(i.conormal.obj, ⊤)),
      (∀ a, k (Ideal.Quotient.mk I a) = i.appTop a) →
      (∀ x : I, e (I.toCotangent x) =
          Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
            (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x
              ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤,isAffineOpen_top P⟩).ge x.property)))) →
      (∀ (a : R) (x : I.Cotangent), e (a • x) = k a • e x) ∧
      letI := (r.appTop.hom.comp k.toRingHom).toAlgebra
      ∀ β : I.Cotangent →ₗ[R] Γ(T, ⊤),
        ∃ c : Γ(i.conormal.obj, ⊤) →ₛₗ[r.appTop.hom] Γ(T, ⊤),
          (∀ x, c (e x) = β x) ∧
          ∀ x : Γ(i.ker.sheaf, ⊤),
            ∃ hx : (show Γ(P, ⊤) from i.ker.sheafι.app ⊤ x) ∈ I,
            e (I.toCotangent ⟨_,hx⟩) =
              Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
                (i.pullbackSections i.ker.sheaf ⊤ x) := by
  intro I R k e hk he
  obtain ⟨f,hf,ef⟩ := regularSpecialization_conormalSections i
  have eq : e = f := by
    ext x
    obtain ⟨x,rfl⟩ := I.toCotangent_surjective x
    exact (he x).trans (ef x).symm
  have sc (a : R) (x : I.Cotangent) : e (a • x) = k a • e x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hk,eq]
    exact hf a x
  refine ⟨sc,?_⟩
  let := (r.appTop.hom.comp k.toRingHom).toAlgebra
  intro β
  let c : Γ(i.conormal.obj, ⊤) →ₛₗ[r.appTop.hom] Γ(T, ⊤) :=
    { toFun := fun x => β (e.symm x)
      map_add' := by intros; simp
      map_smul' := fun a x => by
        obtain ⟨a,rfl⟩ := k.surjective a
        obtain ⟨x,rfl⟩ := e.surjective x
        rw [← sc,e.symm_apply_apply,e.symm_apply_apply,map_smul]
        rfl }
  refine ⟨c,fun x => congrArg β (e.symm_apply_apply x),?_⟩
  intro x
  have hx : (show Γ(P, ⊤) from i.ker.sheafι.app ⊤ x) ∈ I :=
    (i.ker.sections_eq_ideal ⟨⊤,isAffineOpen_top P⟩).le (i.ker.sheafι_app_mem ⊤ x)
  refine ⟨hx,(he ⟨_,hx⟩).trans ?_⟩
  exact congrArg (fun y => Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
    (i.pullbackSections i.ker.sheaf ⊤ y)) (i.ker.sectionMk_sheafι_app x)
end HodgeAtoms.Stack
