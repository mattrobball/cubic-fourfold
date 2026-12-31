module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal

public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso
set_option backward.isDefEq.respectTransparency false

local notation "L(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "M(" f "," hX "," hY ")" =>
  pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hX hY)

/-- Monoidality of the pullback square whose mate defines DM base change. -/
theorem dmPullbackSquare_isMonoidal
    {X S Y T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (k : StackInGroupoids.Hom Y X)
    (p : StackInGroupoids.Hom Y T)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (k.vcomp f) (p.vcomp g))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) :
    letI : L(f,hS,hX).Braided := M(f,hS,hX)
    letI : L(g,hS,hT).Braided := M(g,hS,hT)
    letI : L(k,hX,hY).Braided := M(k,hX,hY)
    letI : L(p,hT,hY).Braided := M(p,hT,hY)
    let gComp := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hY g p
    let fComp := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hY f k
    NatTrans.IsMonoidal
      (gComp.symm ≪≫ (dmEtaleDerivedTwoMorphism hS hY cell).symm ≪≫ fComp).hom := by
  have comp : ∀ {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
      (a : StackInGroupoids.Hom Z S) (b : StackInGroupoids.Hom Y Z),
      letI : L(a,hS,hZ).Braided := M(a,hS,hZ)
      letI : L(b,hZ,hY).Braided := M(b,hZ,hY)
      letI : L(b.vcomp a,hS,hY).Braided := M(b.vcomp a,hS,hY)
      NatTrans.IsMonoidal
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hZ hY a b).hom := by
    intro Z hZ a b
    obtain ⟨i, hi⟩ := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec.2.1 hS hZ hY a b
    rw [hi, Iso.trans_hom]
    let φ := inducedEtaleRingedToposMorphism a hS hZ
    let ψ := inducedEtaleRingedToposMorphism b hZ hY
    let ma : L(a,hS,hZ).Braided := M(a,hS,hZ)
    let mb : L(b,hZ,hY).Braided := M(b,hZ,hY)
    let mc : L(b.vcomp a,hS,hY).Braided := M(b.vcomp a,hS,hY)
    let md : (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp φ ψ)).Braided :=
      pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp φ ψ)
    have h₁ := totalPullbackTwoMorphismComparison_monoidal_naturality i
    have h₂ := totalPullbackCompositionComparison_monoidal_naturality φ ψ
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ L(b.vcomp a,hS,hY)
      (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp φ ψ))
      (L(a,hS,hZ) ⋙ L(b,hZ,hY)) _ mc.toLaxMonoidal md.toLaxMonoidal
      (inferInstanceAs (L(a,hS,hZ) ⋙ L(b,hZ,hY)).LaxMonoidal) _ h₁ h₂
  let mf : L(f,hS,hX).Braided := M(f,hS,hX)
  let mg : L(g,hS,hT).Braided := M(g,hS,hT)
  let mk : L(k,hX,hY).Braided := M(k,hX,hY)
  let mp : L(p,hT,hY).Braided := M(p,hT,hY)
  let mkf : L(k.vcomp f,hS,hY).Braided := M(k.vcomp f,hS,hY)
  let mpg : L(p.vcomp g,hS,hY).Braided := M(p.vcomp g,hS,hY)
  have hc : NatTrans.IsMonoidal (dmEtaleDerivedTwoMorphism hS hY cell).hom := by
    rw [dmEtaleDerivedTwoMorphism_eq]
    exact totalPullbackTwoMorphismComparison_monoidal_naturality (etaleRingedToposTwoCellIso hS hY cell)
  have hg := comp hT g p
  have hf := comp hX f k
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end HodgeAtoms.Stack
