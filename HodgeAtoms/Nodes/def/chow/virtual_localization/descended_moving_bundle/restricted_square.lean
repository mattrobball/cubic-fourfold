module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.degree_zero_uniqueness


/-!
# The restricted differentials and the descent of a moving resolution
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Transport of a compatible square along an equality of the source. -/
theorem square_of_source_eq {C D : Type*} [Category* C] [Category* D] (p a : C ⥤ D) {K K' M : C}
    (hK : K = K') (δ : p.obj K ≅ a.obj K) (φ : K' ⟶ M) {s : D} (z : p.obj M ⟶ s)
    (z' : a.obj M ⟶ s)
    (h : p.map φ ≫ z = (hK ▸ δ : p.obj K' ≅ a.obj K').hom ≫ a.map φ ≫ z') :
    p.map ((eqToIso hK).hom ≫ φ) ≫ z = δ.hom ≫ a.map ((eqToIso hK).hom ≫ φ) ≫ z' := by
  subst hK
  simpa using h

/-- Transport of a unit law along an equality of the object. -/
theorem mapIso_eq_of_source_eq {C D : Type*} [Category* C] [Category* D] (p a : C ⥤ D) (w : D ⥤ C)
    (e : ∀ K, w.obj (p.obj K) ≅ w.obj (a.obj K)) {K K' : C} (hK : K = K')
    (δ : p.obj K ≅ a.obj K) (h : w.mapIso δ = e K) :
    w.mapIso (hK ▸ δ : p.obj K' ≅ a.obj K') = e K' := by
  subst hK
  exact h

/-- The degree-zero square for a restricted descent isomorphism, transported to an
equal model of the source and with identity transports on the target. -/
theorem MovingBundleResolution.restrictedToDifferentials_square
    {F X TF TX A U : StackInGroupoids.{u}} {g : StackInGroupoids.Hom TX A}
    {i : StackInGroupoids.Hom F X} {coord : StackInGroupoids.Hom U A}
    {g' : StackInGroupoids.Hom TF U} {p a : StackInGroupoids.Hom TX X}
    {p' a' : StackInGroupoids.Hom TF F} {w : StackInGroupoids.Hom F TF}
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hTX : IsDeligneMumford TX} {hTF : IsDeligneMumford TF}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δ₁ : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)}
    (h₁ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ δ₁)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (hs : a' = p')
    (Ep : w.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : w.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (rigid : ∀ α β : Cell(TF, X; a'.vcomp i, a'.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w β → α = β)
    {K' : DerivedCategory (DifferentialStackModules F)}
    (hK : K' = (dmStackDerivedPullback i hX hF).obj K)
    (δ' : (dmStackDerivedPullback p' hF hTF).obj K' ≅
      (dmStackDerivedPullback a' hF hTF).obj K')
    (hδ : δ₁ = hK ▸ δ')
    (hu : (dmStackDerivedPullback w hTF hF).mapIso δ' =
      dmDerivedUnitIso hF hTF inferInstance inferInstance Ep Ea _)
    (m₂ : StackInGroupoids.Hom TF TX) (e₂ : m₂.vcomp g = g'.vcomp coord)
    (b₂ : Cell(TF, X; p'.vcomp i, m₂.vcomp p)) (c₂ : Cell(TF, X; a'.vcomp i, m₂.vcomp a))
    {N : DifferentialStackModules F}
    (κ : (dmStackDerivedPullback i hX hF).obj K ⟶ dmDegreeZero N)
    (β : (dmModulePullback p' hF hTF).obj N ⟶ (dmModulePullback a' hF hTF).obj N)
    (hβ : (dmModulePullback w hTF hF).map
      (β ≫ (dmModulePullbackCongr hF hTF hs).hom.app N) = 𝟙 _)
    (h₂ : (dmStackDerivedPullback p' hF hTF).map κ ≫ dmDegreeZeroPullback p' hF hTF N ≫
        (DerivedCategory.singleFunctor _ 0).map β =
      (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map κ ≫ dmDegreeZeroPullback a' hF hTF N)
    (φ : K' ⟶ dmDegreeZero N)
    (hφ : φ = eqToHom hK ≫ κ) :
    let betaAux := (dmModulePullback p' hF hTF).map (eqToHom (rfl : N = N).symm) ≫ β ≫
      (dmModulePullback a' hF hTF).map (eqToHom (rfl : N = N))
    (dmStackDerivedPullback p' hF hTF).map φ ≫ dmDegreeZeroPullback p' hF hTF N ≫
        (DerivedCategory.singleFunctor _ 0).map betaAux =
      δ'.hom ≫ (dmStackDerivedPullback a' hF hTF).map φ ≫ dmDegreeZeroPullback a' hF hTF N := by
  intro betaAux
  have hbetaAux : betaAux = β := by
    simp only [betaAux, eqToHom_refl]
    erw [(dmModulePullback p' hF hTF).map_id N, (dmModulePullback a' hF hTF).map_id N,
      Category.id_comp, Category.comp_id]
  rw [hbetaAux, hφ]
  subst δ₁
  refine square_of_source_eq _ _ hK δ' κ _ _ ?_
  exact IsRestrictedActionGroupoidIso.degreeZero_square lift hs Ep Ea rigid h₁
    (mapIso_eq_of_source_eq _ _ _ (fun M => dmDerivedUnitIso hF hTF inferInstance inferInstance
      Ep Ea M) hK δ' hu) m₂ e₂ b₂ c₂ κ β hβ h₂

end HodgeAtoms
