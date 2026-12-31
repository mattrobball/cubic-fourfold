module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftTensorSquare

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- On flat-term K-flat complexes, the tensorator of any canonical monoidal structure on
`nativeZariskiDerivedLift T` agrees with the tensorator of `descendedMonoidal T`. -/
theorem canonical_μ_eq_descended_μ (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T)
    (hCanon : IsCanonicalNativeZariskiLiftMonoidal T m)
    (K M : CochainComplex T.Modules ℤ)
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat.{0} T.sheaf (K.X i))
    (hM : M.IsKFlat ∧ ∀ i, _root_.Flat.{0} T.sheaf (M.X i)) :
    letI := zariskiHasDerivedCategory T
    let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    @Functor.LaxMonoidal.μ _ _ (schemeDerivedMonoidal T) _ _ (derived_monoidal_structure R)
        (nativeZariskiDerivedLift T) m.toLaxMonoidal
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) =
      @Functor.LaxMonoidal.μ _ _ (schemeDerivedMonoidal T) _ _ (derived_monoidal_structure R)
        (nativeZariskiDerivedLift T) (NativeZariskiLiftAssembly.descendedMonoidal T).toLaxMonoidal
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) := by
  letI := zariskiHasDerivedCategory T
  let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
  let Mz := SheafOfModules.{1} (ringCatSheaf R)
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory Mz) := derived_monoidal_structure R
  let hExact := nativeZariskiModuleLift_exact T
  letI := hExact.1
  letI := hExact.2.1
  letI := hExact.2.2
  let F := nativeZariskiModuleLift T
  let P : CochainComplex T.Modules ℤ ⥤ CochainComplex Mz ℤ :=
    F.mapHomologicalComplex (ComplexShape.up ℤ)
  have hExp := (isCanonicalNativeZariskiLiftTensor_iff T m).mp
    (((isCanonicalNativeZariskiLiftMonoidal_iff T m).mp hCanon).2)
  obtain ⟨hFlat, hTensor, _⟩ := hExp
  obtain ⟨μKM, hμKM_sum, hμKM_der⟩ := hTensor K M hK hM
  obtain ⟨μKM', hμKM'_sum, hμKM'_der⟩ :=
    NativeZariskiLiftAssembly.descendedMonoidal_μ_μKM T K M hK hM
  have hμeq : μKM = μKM' := by
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext
      (K₁ := P.obj K) (K₂ := P.obj M)
      (F := curriedTensor Mz) (c := ComplexShape.up ℤ)
      (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ)
      (fun p q (hpq : p + q = n) => ?_)
    exact (hμKM_sum p q n hpq).trans (hμKM'_sum p q n hpq).symm
  have heq :
      (@Functor.LaxMonoidal.μ _ _ (schemeDerivedMonoidal T) _ _ (derived_monoidal_structure R)
          (nativeZariskiDerivedLift T) m.toLaxMonoidal
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M)) ≫
        ((nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
          F.mapDerivedCategoryFactors.hom.app (HomologicalComplex.tensorObj K M)) =
      (@Functor.LaxMonoidal.μ _ _ (schemeDerivedMonoidal T) _ _ (derived_monoidal_structure R)
          (nativeZariskiDerivedLift T) (NativeZariskiLiftAssembly.descendedMonoidal T).toLaxMonoidal
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M)) ≫
        ((nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
          F.mapDerivedCategoryFactors.hom.app (HomologicalComplex.tensorObj K M)) := by
    rw [hμKM_der, hμeq]
    exact hμKM'_der.symm
  haveI : IsIso ((nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
      F.mapDerivedCategoryFactors.hom.app (HomologicalComplex.tensorObj K M)) := inferInstance
  exact (cancel_mono _).mp heq

end HodgeAtoms
