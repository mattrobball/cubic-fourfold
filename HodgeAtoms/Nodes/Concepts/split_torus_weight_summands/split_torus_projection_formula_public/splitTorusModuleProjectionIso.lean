module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalIsIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalMap

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- For every quasi-coherent module `H` on `Y` there is a natural projection isomorphism
`p_*(p^*H) ≅ 𝒪_Y[ℤ^r] ⊗ H` for the split torus projection
`p : 𝔾_{m,S}^r ×_S Y ⟶ Y`, and its inverse matches Laurent monomial multiplication on
every character summand. -/
@[blueprint "split_torus_module_projection_iso"]
theorem splitTorusModuleProjectionIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let L := dmModulePullback p hY hP
    let R := Sheaf.moduleDirectImage φ
    let a : L ⊣ R := dmModulePullbackAdj p hY hP
    ∃ e : ∀ (H : DifferentialStackModules Y.X),
        (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H →
        (R.obj (L.obj H) ≅ groupAlgebraSheaf Y.X r ⊗ H),
      (∀ {H₁ H₂ : DifferentialStackModules Y.X}
        (h₁ : (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H₁)
        (h₂ : (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H₂)
        (f : H₁ ⟶ H₂),
        R.map (L.map f) ≫ (e H₂ h₂).hom =
          (e H₁ h₁).hom ≫ (𝟙 (groupAlgebraSheaf Y.X r) ⊗ₘ f)) ∧
      ∀ (H : DifferentialStackModules Y.X)
          (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H)
          (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        let LH := L.obj H
        let t : LH ⟶ LH :=
          (λ_ LH).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ LH) ≫ (λ_ LH).hom
        let inclusion : H ⟶ R.obj LH :=
          (λ_ H).inv ≫ (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ (e H hH).inv
        inclusion = a.homEquiv H LH t := by
  obtain ⟨m, hcomp, hnat, _huniq⟩ := splitTorusModuleProjectionCanonicalMap_exists r Y hY
  refine ⟨fun H hH => ?_, ?_, ?_⟩
  · haveI hI := splitTorusModuleProjectionCanonicalIsIso r Y hY m hcomp H hH
    exact ⟨CategoryTheory.inv (m H), m H, IsIso.inv_hom_id _, IsIso.hom_inv_id _⟩
  · intro H₁ H₂ h₁ h₂ f
    dsimp only []
    rw [MonoidalCategory.id_tensorHom]
    haveI hI₂ := splitTorusModuleProjectionCanonicalIsIso r Y hY m hcomp H₂ h₂
    refine (cancel_mono (m H₂)).mp ?_
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hnat f, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · intro H hH χ
    dsimp only []
    rw [hcomp H χ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HodgeAtoms
