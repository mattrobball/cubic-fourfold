module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.intertwine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

theorem tensorLineFace_comp
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F G : C ⥤ D) [F.Monoidal] [G.Monoidal]
    {A H : C} {H' : D} (x : F.obj A ⟶ G.obj A) (y : F.obj H ⟶ G.obj H)
    (z : F.obj (A ⊗ H) ⟶ G.obj (A ⊗ H)) (p : F.obj H ⟶ H') (a : G.obj H ⟶ H')
    (hz : μ F A H ≫ z = (x ⊗ₘ y) ≫ μ G A H) (hy : y ≫ a = p) :
    z ≫ δ G A H ≫ (G.obj A ◁ a) = (δ F A H ≫ (F.obj A ◁ p)) ≫ (x ▷ H') := by
  apply (cancel_epi (μ F A H)).mp
  rw [← Category.assoc, hz]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.comp_id, hy]


namespace Stack
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

universe u

theorem universalCotangentBaseMate
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    {T V : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom T M) (k : StackInGroupoids.Hom V U)
    (π' : StackInGroupoids.Hom V T) (sq : Square[V.toSchPseudofunctor; k, π'; π, g])
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V) :
    hasAffineNodalSchemeCharts π' ∧ IsIso (nodalCartesianDerivedComparison sq hU hM hV hT
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line)) := by
  have base := (universalCotangentMorphismBaseChange_iff π hU hM p q p₀ e₀ hB hC
    P P₀ system hc A d c φ).mp hφ (T := T) (V := V)
  obtain ⟨hp, _, _, hb, _⟩ := base g k π' sq hT hV
  exact ⟨hp, hb⟩

theorem universalCotangentPairFaces
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    {T V : StackInGroupoids.{u}}
    (g₀ g₁ : StackInGroupoids.Hom T M) (k₀ k₁ : StackInGroupoids.Hom V U)
    (π' : StackInGroupoids.Hom V T)
    (s₀ : Square[V.toSchPseudofunctor; k₀, π'; π, g₀])
    (s₁ : Square[V.toSchPseudofunctor; k₁, π'; π, g₁])
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (hp : hasAffineNodalSchemeCharts π') :
    let F₀ := dmStackDerivedPullback g₀ hM hT
    let F₁ := dmStackDerivedPullback g₁ hM hT
    let R := unboundedTotalDirectImage E[π',hT,hV]
    let Jp := dmStackDerivedPullback k₀ hU hV
    let Ja := dmStackDerivedPullback k₁ hU hV
    letI : Jp.Braided := pullback_symmetric_monoidal _ _ E[k₀,hU,hV]
    letI : Ja.Braided := pullback_symmetric_monoidal _ _ E[k₁,hU,hV]
    ∀ (α : Jp.obj A ≅ Ja.obj A)
    (l : Jp.obj (P₀.cotangentObject hU hC) ≅ Ja.obj (P₀.cotangentObject hU hC))
    (m' : F₀.obj (P.cotangentObject hM hB) ≅ F₁.obj (P.cotangentObject hM hB))
    (hd : α.hom ≫ Ja.map d = Jp.map d ≫ l.hom),
    let K := P.cotangentObject hM hB
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
      (system.descent π hU hM hc).data.line
    let L := dmStackDerivedPullback π' hT hV
    let c₀ : L.obj (F₀.obj K) ⟶ Jp.obj (P₀.cotangentObject hU hC) := ((dmDerivedPullbackCompIso g₀ π' hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV (cartesianSquareCell s₀)).symm ≪≫
      dmDerivedPullbackCompIso π k₀ hM hU hV).hom.app K ≫ Jp.map c
    let c₁ : L.obj (F₁.obj K) ⟶ Ja.obj (P₀.cotangentObject hU hC) := ((dmDerivedPullbackCompIso g₁ π' hM hT hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hV (cartesianSquareCell s₁)).symm ≪≫
      dmDerivedPullbackCompIso π k₁ hM hU hV).hom.app K ≫ Ja.map c
    let ℓ₀ := shiftedLinePullback E[k₀,hU,hV] _ _
      (system.lineBaseChange s₀ hU hM hV hT hc hp).hom
    let ℓ₁ := shiftedLinePullback E[k₁,hU,hV] _ _
      (system.lineBaseChange s₁ hU hM hV hT hc hp).hom

    ∀ (w : Jp.obj (A ⊗ H) ⟶ Ja.obj (A ⊗ H))
      (y : Jp.obj H ⟶ Ja.obj H)
      (z : F₀.obj ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) ⟶
        F₁.obj ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H))),
      μ Jp A H ≫ w = (α.hom ⊗ₘ y) ≫ μ Ja A H →
      y ≫ ℓ₁ = ℓ₀ →
      L.map m'.hom ≫ c₁ = c₀ ≫ l.hom →
      z ≫ nodalCartesianDerivedComparison s₁ hU hM hV hT (A ⊗ H) =
        nodalCartesianDerivedComparison s₀ hU hM hV hT (A ⊗ H) ≫ R.map w →
      F₀.map φ ≫ m'.hom = z ≫ F₁.map φ := by
  intro F₀ F₁ R Jp Ja α l m' hd K H L c₀ c₁ ℓ₀ ℓ₁ w y z hμ hy hcomp hz
  have base := (universalCotangentMorphismBaseChange_iff π hU hM p q p₀ e₀ hB hC
    P P₀ system hc A d c φ).mp hφ (T := T) (V := V)
  obtain ⟨_, i₀, γ₀, b₀, _, e₀', _⟩ := base g₀ k₀ π' s₀ hT hV
  obtain ⟨_, i₁, γ₁, b₁, _, e₁', _⟩ := base g₁ k₁ π' s₁ hT hV
  let D' := (system.descent π' hV hT hp).data
  let H' := (DerivedCategory.singleFunctor (DifferentialStackModules V) (-1)).obj D'.line
  let trace := @NodalTraceData.trace _ _ π' hV hT tr D' ≫
    (etaleDerivedTensorUnitIso _).inv
  letI : Jp.Braided := pullback_symmetric_monoidal _ _ E[k₀,hU,hV]
  letI : Ja.Braided := pullback_symmetric_monoidal _ _ E[k₁,hU,hV]
  let t₀ := δ Jp A H ≫ (Jp.obj A ◁ ℓ₀)
  let t₁ := δ Ja A H ≫ (Ja.obj A ◁ ℓ₁)
  have ht : w ≫ t₁ = t₀ ≫ (α.hom ▷ H') :=
    tensorLineFace_comp Jp Ja α.hom y w ℓ₀ ℓ₁ hμ hy
  refine universalCotangentMorphismComposite_intertwine π' hV hT _ _ H' _ _ _ _
    α l m' (Jp.map d) (Ja.map d) c₀ c₁ trace hd hcomp
    (nodalCartesianDerivedComparison s₀ hU hM hV hT (A ⊗ H) ≫ R.map t₀)
    (nodalCartesianDerivedComparison s₁ hU hM hV hT (A ⊗ H) ≫ R.map t₁)
    _ _ z ?_ ?_ ?_
  · rw [Category.assoc]; exact e₀'
  · rw [Category.assoc]; exact e₁'
  · rw [← Category.assoc, hz, Category.assoc, Category.assoc, ← Functor.map_comp,
      ht, Functor.map_comp]

end Stack
end HodgeAtoms
