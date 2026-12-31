module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.cochain_internal_hom_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_left_adjoint_of_chain_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import StacksFrontier.Algebra.Homology.InternalHomComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w

/-- Sealed choice of the resolution data at an object `X` of the derived category: a flat
K-flat resolution `S` of a representative of `X`, together with the model isomorphism
identifying derived tensor by `Q.obj S.P` with `CochainComplex.kFlatTensor S.P`. This is
the one place where the existential statements `FlatKResolution.exists` and
`derivedTensorKFlatModel` are turned into data. The choice is harmless:
`derivedClosedAtRightAdjointUniq` shows the right adjoint built from any two such
resolution data at `X` are canonically naturally isomorphic. -/
@[no_expose]
def derivedClosedResolutionData
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
    letI := derived_monoidal_structure R
    Σ' S : FlatKResolution R (DerivedCategory.Q.objPreimage X),
      (letI := S.kFlat
       tensorLeft (DerivedCategory.Q.obj S.P) ≅ CochainComplex.kFlatTensor S.P) := by
  classical
  let S := Classical.choice ((FlatKResolution.exists R).1 (DerivedCategory.Q.objPreimage X))
  haveI : S.P.IsKFlat := S.kFlat
  exact ⟨S, Classical.choice (derivedTensorKFlatModel R S.P S.flat_terms)⟩

/-- Explicit right-adjoint data at one object `X`, from explicitly given resolution
data `d`: a flat K-flat resolution `S` of a representative of `X` and the model
isomorphism identifying derived tensor by `Q.obj S.P` with `kFlatTensor S.P`. The
functor and adjunction are built below (the StacksFrontier tensor-Hom adjunction on cochain
complexes and `derivedAdjunctionOfChainAdjunction`'s K-injective universal arrows,
transported along the model and resolution isomorphisms) and returned directly,
as the explicit pair `⟨G, adjX⟩`, with no choice. -/
@[no_expose]
def derivedClosedAt
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (d : letI := derived_monoidal_structure R
      Σ' S : FlatKResolution R (DerivedCategory.Q.objPreimage X),
        (letI := S.kFlat
         tensorLeft (DerivedCategory.Q.obj S.P) ≅ CochainComplex.kFlatTensor S.P)) :
    letI := derived_monoidal_structure R
    Σ' G : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)), tensorLeft X ⊣ G := by
  let := derived_monoidal_structure R
  obtain ⟨S, m⟩ := d
  have := S.kFlat
  have := S.quasi_iso
  let eX : DerivedCategory.Q.obj S.P ≅ X :=
    asIso (DerivedCategory.Q.map S.toK) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  let adj := Stacks.CochainComplex.internalHomAdjunction S.P
  let T := (curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).map₂CochainComplex.obj S.P
  let isoT : tensorLeft S.P ≅ T := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Z Z' g
    simp [T]
    rfl)
  let adjT := adj.ofNatIsoLeft isoT
  haveI : (tensorLeft S.P).Additive := by
    constructor
    intro Y Z f g
    ext n : 1
    let F := curriedTensor (SheafOfModules.{u} (ringCatSheaf R))
    let c := ComplexShape.up ℤ
    change (HomologicalComplex.mapBifunctorMap (𝟙 S.P) (f + g) F c).f n =
      (HomologicalComplex.mapBifunctorMap (𝟙 S.P) f F c +
        HomologicalComplex.mapBifunctorMap (𝟙 S.P) g F c).f n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    simp [HomologicalComplex.add_f_apply, Preadditive.comp_add, Preadditive.add_comp,
      HomologicalComplex.ι_mapBifunctorMap, F]
  haveI := adj.right_adjoint_additive
  obtain ⟨G, adjG⟩ := derivedAdjunctionOfChainAdjunction adjT
    (CochainComplex.kFlatTensor S.P) S.P.kFlatTensorModelIso
    (fun K hK => CochainComplex.IsKFlat.acyclic_tensor K hK)
    (fun f h => cochainInternalHomHomotopy R S.P adj f h)
  let adjX : tensorLeft X ⊣ G :=
    (adjG.ofNatIsoLeft m.symm).ofNatIsoLeft ((curriedTensor _).mapIso eX)
  exact ⟨G, adjX⟩

/-- Canonical isomorphism of the right adjoints built from two resolution data
`d₁` and `d₂` at the same object `X`: the functors `(derivedClosedAt R X d₁).1`
and `(derivedClosedAt R X d₂).1` are naturally isomorphic via
`Adjunction.rightAdjointUniq` of the two adjunctions, hence compatible with
their units and counits by Mathlib's `Adjunction.unit_rightAdjointUniq_hom` and
`Adjunction.rightAdjointUniq_hom_counit`. So the right adjoint at `X` is
independent, up to canonical isomorphism, of the flat K-flat resolution and
model isomorphism chosen. -/
@[no_expose]
def derivedClosedAtRightAdjointUniq
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (d₁ d₂ : letI := derived_monoidal_structure R
      Σ' S : FlatKResolution R (DerivedCategory.Q.objPreimage X),
        (letI := S.kFlat
         tensorLeft (DerivedCategory.Q.obj S.P) ≅ CochainComplex.kFlatTensor S.P)) :
    letI := derived_monoidal_structure R
    (derivedClosedAt R X d₁).1 ≅ (derivedClosedAt R X d₂).1 :=
  Adjunction.rightAdjointUniq (derivedClosedAt R X d₁).2 (derivedClosedAt R X d₂).2

set_option warn.classDefReducibility false in
/-- The derived monoidal category's closed structure, constructed from right adjoints to
tensor, from explicitly given resolution data: for every object `X`, a flat K-flat
resolution of a representative of `X` together with the model isomorphism. At each
object the right adjoint is `derivedClosedAt R X (d X)`, returned directly, with no
choice anywhere in this construction. -/
@[no_expose]
def derivedSheafMonoidalClosedDataOfResolutions
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (d : ∀ X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)),
      letI := derived_monoidal_structure R
      Σ' S : FlatKResolution R (DerivedCategory.Q.objPreimage X),
        (letI := S.kFlat
         tensorLeft (DerivedCategory.Q.obj S.P) ≅ CochainComplex.kFlatTensor S.P)) :
    letI := derived_monoidal_structure R
    MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := by
  let := derived_monoidal_structure R
  refine ⟨fun X => ?_⟩
  obtain ⟨G, adjX⟩ := derivedClosedAt R X (d X)
  exact ⟨G, adjX⟩

set_option warn.classDefReducibility false in
/-- The derived monoidal category's closed structure, constructed from right adjoints to
tensor. At each object the right adjoint is `derivedClosedAt` applied to the sealed
resolution data `derivedClosedResolutionData`, i.e. this is
`derivedSheafMonoidalClosedDataOfResolutions` at that sealed family.
`derivedClosedAtRightAdjointUniq` shows the right adjoint at each object is
independent, up to canonical natural isomorphism compatible with units and counits,
of the flat K-flat resolution and model isomorphism chosen, so the sealed pick does
not affect the resulting right adjoints up to that canonical isomorphism. -/
@[blueprint "derived_sheaf_monoidal_closed_data"]
def derivedSheafMonoidalClosedData
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI := derived_monoidal_structure R
    MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
  derivedSheafMonoidalClosedDataOfResolutions R
    (fun X => derivedClosedResolutionData R X)


end HodgeAtoms
