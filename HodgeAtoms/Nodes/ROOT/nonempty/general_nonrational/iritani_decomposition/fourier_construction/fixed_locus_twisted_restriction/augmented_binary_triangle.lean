module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_dual
public import StacksFrontier.CategoryTheory.Triangulated.Elementary

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_node
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_fixed_comparison
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
local notation "dtri(" hY "," hM "," hN "," t "," g "," ε ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε

/-- Postcompose a projected comparison with the map to the cotangent object. -/
theorem Stack.bigJFixed_augmented_compose {C : Type*} [Category* C]
    {A B D E F G : C} {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F} {e : F ⟶ G}
    {m : A ⟶ F} {n : A ⟶ G} (h : a ≫ b ≫ c ≫ d = m) (k : m ≫ e = n) :
    a ≫ (b ≫ c) ≫ d ≫ e = n := by
  rw [← k,← h]
  simp only [Category.assoc]

set_option cleanup.letToHave false
/-- The fixed coincidence triangle and its second evaluation identity,
with the node projector induced by the ambient cotangent splitting. -/
theorem Stack.bigJFixed_augmented_binary_triangle {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ M : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : (E₁ ⊞ E₂) ⊞ M ≅ DerivedCategory.Q.obj E.resolution) (hi : biprod.inl ≫ i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    (u : StackInGroupoids.Hom Q (schemeStack Y))
    (ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)) (ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u))
    (d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)) (d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d))
    (A : RelativeDmCotangentPresentation y) {Ω : DifferentialStackModules (schemeStack Y)}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {Y₀ Y₁ Y₂ G : D[Q]}
    {w₁ : Y₁ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    {w₂ : Y₂ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    {X₁ : D[W]} (Θ₁ : E₁ ≅ complexDual X₁)
    (v₁ : X₁ ⟶ (dmStackDerivedPullback t₁ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₁ : pullbackToDual hW (SDM Y) t₁ _ ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ φ₁ =
      (dmStackDerivedPullback t₁ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₁ d d₁ A E.presentation).val)
    (i₁ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₁) ≅ complexDual Y₁)
    (hw₁ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₁) ≫ i₁.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₁,g,ε₁)).inv.app _) ≫
        complexDualMap w₁)
    {X₂ : D[W]} (Θ₂ : E₂ ≅ complexDual X₂)
    (v₂ : X₂ ⟶ (dmStackDerivedPullback t₂ (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ₂ : pullbackToDual hW (SDM Y) t₂ _ ≫ complexDualMap v₂ ≫ Θ₂.inv ≫ φ₂ =
      (dmStackDerivedPullback t₂ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₂ d d₂ A E.presentation).val)
    (i₂ : (dmStackDerivedPullback g hW hQ).obj (complexDual X₂) ≅ complexDual Y₂)
    (hw₂ : (dmStackDerivedPullback g hW hQ).map (complexDualMap v₂) ≫ i₂.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t₂,g,ε₂)).inv.app _) ≫
        complexDualMap w₂)
    (Θ : G ≅ complexDual Y₀)
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {x : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : StackInGroupoids.Hom Q D}
    (j : (schemeStack Y).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : Cell(schemeStack Y,S; j.vcomp x, y.vcomp (𝟙 S.toSchPseudofunctor)))
    (AX : RelativeDmCotangentPresentation x) (L : RelativeDmCotangentPresentation q)
    {K : D[X]} (φX : K ≅ AX.cotangentObject hX hS)
    (l : (deg(schemeStack Y,0)).obj Ω ⟶ (dmStackDerivedPullback j hX (SDM Y)).obj K)
    (hl : l ≫ (dmStackDerivedPullback j hX (SDM Y)).map φX.hom ≫
      (RelativeDmCotangentDescent hX (SDM Y) hS hS x y j (𝟙 S.toSchPseudofunctor) e AX A).val = φ.hom)
    (hK : IsBundleComplex K)
    {U V₁ V₂ : D[Q]} (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂))
    (r₁ : V₁ ⟶ Y₁) (r₂ : V₂ ⟶ Y₂) (hr : R.r = biprod.map r₁ r₂)
    (a : U ⟶ V₁ ⊞ V₂) (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (z₁ : V₁ ⟶ (dmStackDerivedPullback (u.vcomp j) hX hQ).obj (complexDual K))
    (z₂ : V₂ ⟶ (dmStackDerivedPullback (u.vcomp j) hX hQ).obj (complexDual K))
    {δ : (dmStackDerivedPullback (u.vcomp j) hX hQ).obj (complexDual K) ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a (biprod.desc z₁ (-z₂)) δ ∈ distTriang _)
    (ψ : complexDual U ⟶ L.cotangentObject hQ hD)
    (ψ₀ : G ⟶ L.cotangentObject hQ hD)
    (hψ : Θ.inv ≫ ψ₀ = complexDualMap P.r ≫ ψ)
    (amb : ∀ c : Cell(Q,S; (u.vcomp j).vcomp x, q.vcomp (d.vcomp (𝟙 S.toSchPseudofunctor))),
      pullbackToDual hQ hX (u.vcomp j) K ≫ complexDualMap (a ≫ biprod.snd ≫ z₂) ≫ ψ =
        (dmStackDerivedPullback (u.vcomp j) hX hQ).map φX.hom ≫
          (RelativeDmCotangentDescent hX hQ hS hD x q (u.vcomp j)
            (d.vcomp (𝟙 S.toSchPseudofunctor)) c AX L).val) :
    let c := dmDerivedPullbackCompIso j u hX (SDM Y) hQ
    let H := dmStackDerivedPullback u (SDM Y) hQ
    let m := (RelativeDmCotangentDescent hX (SDM Y) hS hS x y j (𝟙 S.toSchPseudofunctor) e AX A).val
    ∃ N : Retract (H.obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
        ((dmStackDerivedPullback (u.vcomp j) hX hQ).obj (complexDual K)),
      N.r = c.hom.app (complexDual K) ≫ H.map (dualPullback hX (SDM Y) j K ≫ complexDualMap l) ∧
      N.i ≫ c.hom.app (complexDual K) ≫ H.map (dualPullback hX (SDM Y) j K) =
        H.map (complexDualMap ((dmStackDerivedPullback j hX (SDM Y)).map φX.hom ≫ m ≫ φ.inv)) ∧
      ∀ (_ : biprod.desc z₁ (-z₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂))
        (_ : δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ)
        (_ : R.i ≫ biprod.desc z₁ (-z₂) ≫ N.r = biprod.desc w₁ (-w₂)),
      ∃ T : CoincidenceTriangle hQ hS E (G ⊞ (dmStackDerivedPullback g hW hQ).obj M) t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
        T.ω₂ ≫ T.j ≫ biprod.snd = 0 ∧
        ∀ dt : Cell(Q,S; u.vcomp y, q.vcomp d),
          single(u,(SDM Y),hQ,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ biprod.fst ≫ ψ₀ =
            H.map φ.hom ≫ (RelativeDmCotangentDescent (SDM Y) hQ hS hD y q u d dt A L).val := by
  intro c H m
  obtain ⟨N,hN,hn,node⟩ := bigJFixed_binary_node hX (SDM Y) hQ hS hD j u d e AX A L φX φ
    l hl hK P R r₁ r₂ hr a ha z₁ z₂ w₁ w₂ Θ ψ ψ₀ hψ amb
  refine ⟨N,hN,hn,?_⟩
  intro hb hc val
  obtain ⟨T,hs,hT⟩ := bigJFixed_augmented_fixed_comparison_inr hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A hΩ φ
    Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ norm P R N ha hb hc val
  refine ⟨T,hs,?_⟩
  intro dt
  exact bigJFixed_augmented_compose hT (node hb val dt)

end HodgeAtoms
