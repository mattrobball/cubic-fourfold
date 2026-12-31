module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.stacks_kflat_of_isKFlat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.MonoidalLocalizationFunctors
import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentCompactDualizable
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LeftDualIsPerfect
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure
import StacksFrontier.Homology.MapHomologicalComplexMonoidal

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory

universe u w

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- On a scheme, the identity functor is monoidal from the sheafified presheaf tensor product of
module sheaves to the tensor product of Stacks. -/
private theorem moduleSheafTensor_identity_monoidal (X : Scheme.{0}) :
    Nonempty (@Functor.Monoidal
      (SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) _
      (TauCeti.SheafOfModules.monoidalCategory X.sheaf)
      (SheafOfModules.{0} (Stacks.SheafOfModules.Tensor.ringSheaf X.sheaf)) _
      (Stacks.SheafOfModules.monoidalCategorySheafTensor.{0, 0} X.sheaf) (𝟭 _)) := by
  let R := X.sheaf
  let A := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)
  let B := SheafOfModules.{0} (Stacks.SheafOfModules.Tensor.ringSheaf R)
  let P := PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R).obj
  let L : P ⥤ A := PresheafOfModules.sheafification
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  let W : MorphismProperty P :=
    ((Opens.grothendieckTopology X).W (A := AddCommGrpCat.{0})).inverseImage
      (PresheafOfModules.toPresheaf (TauCeti.SheafOfModules.ringCatSheaf R).obj)
  haveI : L.IsLocalization W := inferInstance
  let G : P ⥤ B := L
  have hG : @Functor.Monoidal P _ _ B _ (Stacks.Root.SheafOfModules.monoidalCategory R) G :=
    Stacks.SheafOfModules.sheafification_monoidal R
  letI : Localization.Lifting L W G (𝟭 A) := ⟨L.rightUnitor⟩
  have h1 : @Functor.Monoidal A _ (TauCeti.SheafOfModules.monoidalCategory R) B _
      (Stacks.Root.SheafOfModules.monoidalCategory R) (𝟭 A) :=
    @Localization.Monoidal.functorMonoidalOfComp P A B _ _ _ _
      (TauCeti.SheafOfModules.monoidalCategory R)
      (Stacks.Root.SheafOfModules.monoidalCategory R) L W _
      (TauCeti.SheafOfModules.sheafificationMonoidal R) (𝟭 A) G hG _ _
  have h2 : @Functor.Monoidal B _ (Stacks.Root.SheafOfModules.monoidalCategory R) B _
      (Stacks.SheafOfModules.monoidalCategorySheafTensor.{0, 0} R) (𝟭 B) :=
    @CategoryTheory.Equivalence.inverseMonoidal B _
      (Stacks.SheafOfModules.monoidalCategorySheafTensor.{0, 0} R) B _
      (Stacks.Root.SheafOfModules.monoidalCategory R) CategoryTheory.Equivalence.refl
      (@Stacks.CategoryTheory.MonoidalCategory.reseatMonoidal B _
        (Stacks.Root.SheafOfModules.monoidalCategory R) _ _
        (Stacks.SheafOfModules.sheafTensorNatIso R) (Stacks.SheafOfModules.unitIso R))
  exact ⟨@Functor.Monoidal.instComp A _ (TauCeti.SheafOfModules.monoidalCategory R) B _
    (Stacks.Root.SheafOfModules.monoidalCategory R) B _
    (Stacks.SheafOfModules.monoidalCategorySheafTensor.{0, 0} R) (𝟭 A) (𝟭 B) h1 h2⟩

section

open Stacks.SheafOfModules.DerivedMonoidal Stacks.CochainComplex.KFlatBifunctor

attribute [local instance] monoidalCategoryMod symmetricCategoryMod monoidalPreadditiveMod
  monoidalClosedMod hasTensorMod monoidalComplexes

attribute [local instance] Stacks.CochainComplex.KFlatMonoidal.homotopyMonoidal
  Stacks.SheafOfModules.DerivedMonoidal.kFlatQ_isLocalization derivedMonoidal

/-- A monoidal structure on `D(Mod(O))` for which a localization of K-flat complexes is
monoidal is identified, by the identity functor, with the derived tensor structure. -/
private theorem derivedMonoidal_identity_of_localization
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w} (Mod R)]
    {S : Type*} [Category S] [MonoidalCategory S]
    (M : MonoidalCategory (DerivedModules R))
    (L : S ⥤ DerivedModules R) (W : MorphismProperty S) [L.IsLocalization W]
    [W.ContainsIdentities]
    (hL : Nonempty (@Functor.Monoidal S _ _ (DerivedModules R) _ M L))
    (G : S ⥤ Complexes R) (hG : Nonempty G.Monoidal)
    (hK : ∀ X, KFlatComplexes R (G.obj X))
    (e : L ≅ G ⋙ DerivedCategory.Q) :
    Nonempty (@Functor.Monoidal (DerivedModules R) _ M (DerivedModules R) _
      (derivedMonoidal R) (𝟭 _)) := by
  obtain ⟨hL⟩ := hL
  obtain ⟨hG⟩ := hG
  letI hQ := homQMonoidal R
  letI hK' := kFlatQMonoidal R
  let H : S ⥤ (kFlatObjects (curriedTensor (Mod R))).FullSubcategory :=
    (kFlatObjects (curriedTensor (Mod R))).lift (G ⋙ homQ R) (fun X => hK X)
  let F : S ⥤ DerivedModules R := H ⋙ kFlatQ (curriedTensor (Mod R))
  letI : Localization.Lifting L W F (𝟭 (DerivedModules R)) :=
    ⟨L.rightUnitor ≪≫ e ≪≫
      Functor.isoWhiskerLeft G (DerivedCategory.quotientCompQhIso (Mod R)).symm⟩
  have h2 : H.Monoidal :=
    Stacks.CategoryTheory.ObjectProperty.liftMonoidal
      (kFlatObjects (curriedTensor (Mod R))) (G ⋙ homQ R) (fun X => hK X)
  have hF : @Functor.Monoidal S _ _ (DerivedModules R) _ (derivedMonoidal R) F :=
    @Functor.Monoidal.instComp S _ _ _ _ _ (DerivedModules R) _ (derivedMonoidal R)
      H (kFlatQ (curriedTensor (Mod R))) h2 (kFlatQMonoidal R)
  exact ⟨@Localization.Monoidal.functorMonoidalOfComp S (DerivedModules R) (DerivedModules R)
    _ _ _ _ M (derivedMonoidal R) L W _ hL (𝟭 _) F hF _ _⟩

/-- On a scheme, the identity functor is monoidal from the project's derived tensor structure
to the Stacks derived tensor structure. -/
private theorem schemeDerivedMonoidal_identity_stacks (X : Scheme.{0}) :
    Nonempty (@Functor.Monoidal (DerivedCategory X.Modules) _ (schemeDerivedMonoidal X)
      (DerivedCategory X.Modules) _
      (Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) (𝟭 _)) := by
  let R := X.sheaf
  let A := SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)
  letI hd : HasDerivedCategory.{1} A := HasDerivedCategory.standard A
  letI hd' : HasDerivedCategory.{1} (Mod R) := hd
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (CochainComplex A ℤ) := (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure R
  let data := SchemeFlatCochain.localizationData.{0, 1} R
  let q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  let eQ : data.functor ≅ q :=
    Functor.isoWhiskerLeft S.ι (DerivedCategory.quotientCompQhIso A)
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  haveI hloc : q.IsLocalization data.weakEquivalences :=
    Functor.IsLocalization.of_iso data.weakEquivalences eQ
  haveI hid : data.weakEquivalences.ContainsIdentities := by
    change ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage
      S.ι).ContainsIdentities
    infer_instance
  have hq : Nonempty (@Functor.Monoidal S.FullSubcategory _ _ (DerivedCategory A) _
      (derived_monoidal_structure R) q) :=
    ⟨SchemeFlatCochain.quotientMonoidal.{0, 1} R⟩
  let F : A ⥤ Mod R := 𝟭 A
  haveI : F.Additive := inferInstanceAs (𝟭 A).Additive
  haveI : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        ⁻¹' {n})) F :=
    fun _ => inferInstanceAs (PreservesColimitsOfShape _ (𝟭 A))
  obtain ⟨hF⟩ := moduleSheafTensor_identity_monoidal X
  letI : F.Monoidal := hF
  let G : S.FullSubcategory ⥤ Complexes R := S.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)
  have hG : Nonempty G.Monoidal := ⟨inferInstance⟩
  let e : q ≅ G ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm)
  exact @derivedMonoidal_identity_of_localization.{0, 1} _ _ _ R _ _ hd' S.FullSubcategory _ _
    (derived_monoidal_structure R) q data.weakEquivalences hloc hid hq G hG
    (fun Y => stacksIsKFlat_of_isKFlat R Y.obj Y.property.1) e

end

/-- On a scheme, a perfect object of the derived category has a perfect dual for the derived
tensor product. -/
theorem schemeDerivedIsPerfect_exists_exactPairing (X : Scheme.{0})
    (Z : DerivedCategory X.Modules) (hZ : Nodes.Concepts.schemeDerivedIsPerfect Z) :
    ∃ D : DerivedCategory X.Modules, Nodes.Concepts.schemeDerivedIsPerfect D ∧
      Nonempty (@ExactPairing (DerivedCategory X.Modules) _ (schemeDerivedMonoidal X) Z D) := by
  obtain ⟨hid⟩ := schemeDerivedMonoidal_identity_stacks X
  obtain ⟨D, hD, ⟨p⟩⟩ :=
    Stacks.Duality.exists_isPerfect_exactPairing_derivedMonoidal X.toRingedSpace Z
      ((Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks Z).mp hZ)
  refine ⟨D, (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks D).mpr hD, ⟨?_⟩⟩
  exact @CategoryTheory.ExactPairing.ofFullyFaithful (DerivedCategory X.Modules)
    (DerivedCategory X.Modules) _ _ (schemeDerivedMonoidal X)
    (Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) (𝟭 _) hid
    (Functor.FullyFaithful.id _).full (Functor.FullyFaithful.id _).faithful Z D p

/-- On a scheme, an object of the derived category with a dual for the derived tensor product
is perfect. -/
theorem schemeDerivedIsPerfect_of_exactPairing (X : Scheme.{0})
    (Z D : DerivedCategory X.Modules)
    (p : @ExactPairing (DerivedCategory X.Modules) _ (schemeDerivedMonoidal X) Z D) :
    Nodes.Concepts.schemeDerivedIsPerfect Z := by
  obtain ⟨hid⟩ := schemeDerivedMonoidal_identity_stacks X
  have p' : @ExactPairing (DerivedCategory X.Modules) _
      (Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) Z D := by
    letI := schemeDerivedMonoidal X
    exact @Stacks.CategoryTheory.ExactPairing.map (DerivedCategory X.Modules)
      (DerivedCategory X.Modules) _ _ (schemeDerivedMonoidal X)
      (Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) (𝟭 _) hid Z D p
  exact (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks Z).mpr
    (Stacks.Cohomology.LeftDualPerfect.isPerfect_of_exactPairing X.toRingedSpace Z D p')

end HodgeAtoms
