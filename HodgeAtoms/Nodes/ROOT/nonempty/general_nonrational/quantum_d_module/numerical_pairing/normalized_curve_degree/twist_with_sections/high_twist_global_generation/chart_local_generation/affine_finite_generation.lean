module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_local_stalk_generators

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.localized_sections_finite_transfer"]
lemma affine_finite_generation_localized_sections_finite_transfer
    {X : Scheme} (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] (f : Γ(X, U))
    (hD : Module.Finite Γ(X, X.basicOpen f) Γ(F, X.basicOpen f)) :
    Module.Finite (Localization.Away f)
      (LocalizedModule.Away f (Γ(F, U))) := by
  classical
  rcases (affine_quasicoherent_sections U hU F).1 f with
    ⟨_, ⟨eR, _, _, _, eM, _⟩⟩
  let R := Γ(X, X.basicOpen f)
  let A := Localization.Away f
  let M := Γ(F, X.basicOpen f)
  let alg : Algebra R A := eR.symm.toRingHom.toAlgebra
  let moduleR : Module R M := inferInstance
  let moduleA : Module A M := Module.compHom M eR.toRingHom
  let tower : @IsScalarTower R A M alg.toSMul
      moduleA.toDistribMulAction.toSMul moduleR.toDistribMulAction.toSMul :=
    @IsScalarTower.of_algebraMap_smul R A M
      (inferInstance : CommSemiring R)
      (inferInstance : Semiring A)
      alg
      moduleA.toDistribMulAction.toMulAction
      moduleR.toDistribMulAction.toSMul
      (by
        intro a m
        change eR (eR.symm a) • m = a • m
        rw [eR.apply_symm_apply])
  have hFinite : Module.Finite A M :=
    @Module.Finite.of_restrictScalars_finite R A M
      (inferInstance : Semiring R)
      (inferInstance : Semiring A)
      (inferInstance : AddCommMonoid M)
      moduleR
      moduleA
      alg.toSMul
      tower
      hD
  have hModuleEq :
      (LocalizedModule.moduleOfIsLocalization :
        Module (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))) =
      (inferInstance : Module (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))) := by
    refine Module.ext' LocalizedModule.moduleOfIsLocalization inferInstance ?_
    intro a z
    induction z using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨⟨r, t⟩, ht⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers f) a
      calc
        @SMul.smul _ _ (LocalizedModule.smulOfIsLocalization (Localization.Away f)) a
            (LocalizedModule.mk m s) = LocalizedModule.mk (r • m) (t * s) := by
          rw [← ht]
          exact LocalizedModule.mk'_smul_mk (Localization.Away f) r m t s
        _ = @SMul.smul _ _ OreLocalization.instSMul a (LocalizedModule.mk m s) := by
          rw [← ht, ← Localization.mk_eq_mk']
          exact (LocalizedModule.mk_smul_mk r m t s).symm
  have hLocalized : @Module.Finite (Localization.Away f)
      (LocalizedModule (Submonoid.powers f) (Γ(F, U)))
      (inferInstance : Semiring (Localization.Away f))
      (inferInstance : AddCommMonoid (LocalizedModule (Submonoid.powers f) (Γ(F, U))))
      LocalizedModule.moduleOfIsLocalization := by
    exact (@Module.Finite.equiv_iff (Localization.Away f)
      (Γ(F, X.basicOpen f))
      (LocalizedModule (Submonoid.powers f) (Γ(F, U)))
      (inferInstance : Semiring (Localization.Away f))
      (inferInstance : AddCommMonoid (Γ(F, X.basicOpen f)))
      moduleA
      (inferInstance : AddCommMonoid
        (LocalizedModule (Submonoid.powers f) (Γ(F, U))))
      LocalizedModule.moduleOfIsLocalization
      eM.symm).1 hFinite
  have hFiniteInstanceEq :
      @Module.Finite (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))
          (inferInstance : Semiring (Localization.Away f))
          (inferInstance : AddCommMonoid (LocalizedModule.Away f (Γ(F, U))))
          LocalizedModule.moduleOfIsLocalization =
        @Module.Finite (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))
          (inferInstance : Semiring (Localization.Away f))
          (inferInstance : AddCommMonoid (LocalizedModule.Away f (Γ(F, U))))
          (inferInstance : Module (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))) :=
    congrArg
      (fun inst : Module (Localization.Away f) (LocalizedModule.Away f (Γ(F, U))) =>
        @Module.Finite (Localization.Away f) (LocalizedModule.Away f (Γ(F, U)))
          (inferInstance : Semiring (Localization.Away f))
          (inferInstance : AddCommMonoid (LocalizedModule.Away f (Γ(F, U))))
          inst)
      hModuleEq
  exact hFiniteInstanceEq.mp hLocalized


@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.stalk_germs_generate"]
lemma affine_finite_generation_stalk_germs_generate
    {X : Scheme} (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] :
    ∀ x : U,
      letI : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val (x : X)
      Submodule.span (R := ↑(X.presheaf.stalk (x : X)))
        (Set.range (F.presheaf.germ U (x : X) x.property)) = ⊤ := by
  intro x
  obtain ⟨eR, -, -, eM, -, hFraction⟩ := (affine_quasicoherent_sections U hU F).2 x
  let : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (x : X)
  refine Submodule.eq_top_iff'.mpr ?_
  intro z
  obtain ⟨w, rfl⟩ := eM.surjective z
  induction w using LocalizedModule.induction_on with
  | h m s =>
    rw [hFraction m s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation"]
theorem affine_finite_generation
    {X : Scheme} (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules)
    (hF : SheafOfModules.IsCoherent F ∨ (F.IsQuasicoherent ∧ F.IsFiniteType)) :
    Module.Finite Γ(X, U) Γ(F, U) ∧
      ∀ x : U,
        letI : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) F.val (x : X)
        Submodule.span (R := ↑(X.presheaf.stalk (x : X)))
          (Set.range (F.presheaf.germ U (x : X) x.property)) = ⊤ := by
  classical
  have hQuasicoherent : F.IsQuasicoherent := hF.elim
    (fun hCoherent => by
      letI : SheafOfModules.IsCoherent F := hCoherent
      exact SheafOfModules.IsCoherent.isQuasicoherent F)
    (fun hFiniteType => hFiniteType.1)
  let hFinite : F.IsFiniteType := hF.elim
    (fun hCoherent => hCoherent.1)
    (fun hFiniteType => hFiniteType.2)
  have hCover := @finite_type_basic_cover X U hU F hQuasicoherent
    (@affine_finite_generation_finite_type_local_stalk_generators
      X F hQuasicoherent hFinite)
  obtain ⟨n, f, hspan, hlocal⟩ := hCover
  obtain ⟨s, hs_subset, hs_span⟩ :=
    (Ideal.span_eq_top_iff_finite (Set.range f)).mp hspan
  have hFinite : Module.Finite Γ(X, U) Γ(F, U) := by
    refine Module.Finite.of_localizationSpan_finite s hs_span ?_
    intro g
    obtain ⟨i, hi⟩ := hs_subset g.property
    have hfi : f i ∈ s := by simp [hi]
    have hg : (⟨f i, hfi⟩ : s) = g := Subtype.ext hi
    subst g
    let D := X.basicOpen (f i)
    have hD : Module.Finite Γ(X, D) Γ(F, D) := hlocal i
    exact @affine_finite_generation_localized_sections_finite_transfer
      X U hU F hQuasicoherent (f i) hD
  refine ⟨hFinite, ?_⟩
  exact @affine_finite_generation_stalk_germs_generate X U hU F hQuasicoherent

end HodgeAtoms
