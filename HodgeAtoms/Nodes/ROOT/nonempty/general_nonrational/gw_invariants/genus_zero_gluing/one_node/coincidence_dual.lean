module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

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

/-- The module of `Y` on `Q` is the dual of the pullback of its dual. -/
private theorem exists_single_pullbackToDual {Q : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hQ : IsDeligneMumford Q) (u : StackInGroupoids.Hom Q (schemeStack Y))
    {Ω : DifferentialStackModules (schemeStack Y)}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω) :
    ∃ (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
        (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))
      (b : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ complexDual
        ((dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))),
      j.hom = single(u,(SDM Y),hQ,0,Ω) ∧ IsIso b ∧ b = j.inv ≫ pullbackToDual hQ (SDM Y) u _ := by
  let j := @asIso _ _ _ _ single(u,(SDM Y),hQ,0,Ω) (singlePullbackIsIsoOfFiniteLocallyFree _ _ _ _ hΩ)
  have hu := pullbackToDual_isIso hQ (SDM Y) u (A := (deg(schemeStack Y,0)).obj Ω)
    ⟨Ω, hΩ, ⟨Iso.refl _⟩⟩
  exact ⟨j, _, rfl, inferInstance, rfl⟩

/-- Two lifts whose difference on `Q` has cone `G` give such a triangle. -/
private theorem coincidenceTriangle_of_lifts {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack S} {p : StackInGroupoids.Hom W D}
    {E : RelativePerfectObstructionTheory p hW hD} {G : D[Q]}
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) S}
    {d : StackInGroupoids.Hom D S} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    {ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)} {ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u)}
    {d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)} {d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d)}
    {A : RelativeDmCotangentPresentation y} {Ω : DifferentialStackModules (schemeStack Y)}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS}
    {σ₁ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₁ Ω) ⟶ DerivedCategory.Q.obj E.resolution}
    {σ₂ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t₂ Ω) ⟶ DerivedCategory.Q.obj E.resolution}
    (a₁ : single(t₁,(SDM Y),hW,0,Ω) ≫ σ₁ ≫ E.morphism =
      (dmStackDerivedPullback t₁ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₁ d d₁ A E.presentation).val)
    (a₂ : single(t₂,(SDM Y),hW,0,Ω) ≫ σ₂ ≫ E.morphism =
      (dmStackDerivedPullback t₂ (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t₂ d d₂ A E.presentation).val)
    {ω₁ ω₂ : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶
      (dmStackDerivedPullback g hW hQ).obj (DerivedCategory.Q.obj E.resolution)}
    (c₁ : single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t₁ Ω)) ≫
      (deg(Q,0)).map tri((SDM Y),hW,hQ,t₁,g,ε₁,Ω) ≫ ω₁ = (dmStackDerivedPullback g hW hQ).map σ₁)
    (c₂ : single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t₂ Ω)) ≫
      (deg(Q,0)).map tri((SDM Y),hW,hQ,t₂,g,ε₂,Ω) ≫ ω₂ = (dmStackDerivedPullback g hW hQ).map σ₂)
    {v : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ G}
    (h : ∃ (z : (dmStackDerivedPullback g hW hQ).obj (DerivedCategory.Q.obj E.resolution) ⟶ G)
      (δ : G ⟶ ((deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))⟦(1 : ℤ)⟧),
      Triangle.mk (ω₁ - ω₂) z δ ∈ distTriang _ ∧ ω₂ ≫ z = v) :
    ∃ T : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ, T.ω₂ ≫ T.j = v := by
  obtain ⟨z, δ, h, hz⟩ := h
  exact ⟨⟨σ₁, σ₂, a₁, a₂, ω₁, ω₂, c₁, c₂, z, δ, h⟩, hz⟩

/-- The triangle with its specified second component, before identifying the single pullback. -/
theorem coincidenceTriangle_of_lifts_inr {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : E₁ ⊞ E₂ ≅ DerivedCategory.Q.obj E.resolution) (hi : i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    (u : StackInGroupoids.Hom Q (schemeStack Y))
    (ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)) (ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u))
    (d₁ : Cell(W, S; t₁.vcomp y, p.vcomp d)) (d₂ : Cell(W, S; t₂.vcomp y, p.vcomp d))
    (A : RelativeDmCotangentPresentation y) {Ω : DifferentialStackModules (schemeStack Y)}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {Y₀ Y₁ Y₂ G : D[Q]}
    {w₁ : Y₁ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    {w₂ : Y₂ ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    (l₁ : DualLift hQ hS E.presentation y d g ε₁ d₁ A φ φ₁ w₁)
    (l₂ : DualLift hQ hS E.presentation y d g ε₂ d₂ A φ φ₂ w₂)
    (Θ : G ≅ complexDual Y₀) (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂)
    (h₀ : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _)
    (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
        (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω))
    (b : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ complexDual
        ((dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))))
    (hj : j.hom = single(u,(SDM Y),hQ,0,Ω)) (hb : IsIso b)
    (hbj : b = j.inv ≫ pullbackToDual hQ (SDM Y) u _) :
    ∃ T : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
      T.ω₂ ≫ T.j = b ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv := by
  have k₁ : (biprod.inl ≫ i.hom) ≫ E.morphism = φ₁ := by rw [Category.assoc, hi, biprod.inl_desc]
  have k₂ : (biprod.inr ≫ i.hom) ≫ E.morphism = φ₂ := by rw [Category.assoc, hi, biprod.inr_desc]
  refine (l₁.exists_lift j hj hbj _ _ k₁).elim fun σ₁ a => a.elim fun ω₁ a => ?_
  refine (l₂.exists_lift j hj hbj _ _ k₂).elim fun σ₂ c => c.elim fun ω₂ c => ?_
  exact coincidenceTriangle_of_lifts a.1 c.1 a.2.1 c.2.1
    (exists_dual_difference_inr hW hQ g i l₁.dual l₂.dual Θ r₁ r₂ w₁ w₂ h₀ hb a.2.2 c.2.2)

/-- Cancel the comparison isomorphism in a composite through the second lift. -/
theorem single_pullback_cancel {C : Type*} [Category* C] {A B D E : C}
    (j : A ≅ B) (f : A ⟶ B) (v : A ⟶ D) (b : B ⟶ D) (k : D ⟶ E) (z : B ⟶ E)
    (hf : j.hom = f) (hb : b = j.inv ≫ v) (hz : z = b ≫ k) : f ≫ z = v ≫ k := by
  rw [hz, hb, ← hf, Category.assoc, Iso.hom_inv_id_assoc]

/-- The coincidence triangle constructed from dual evaluations identifies the composite through the second evaluation with the dual of restriction followed by evaluation. -/
theorem coincidenceTriangle_of_dual_inr {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : E₁ ⊞ E₂ ≅ DerivedCategory.Q.obj E.resolution) (hi : i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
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
    (l₁ : DualLift hQ hS E.presentation y d g ε₁ d₁ A φ φ₁ w₁)
    (l₂ : DualLift hQ hS E.presentation y d g ε₂ d₂ A φ φ₂ w₂)
    (Θ : G ≅ complexDual Y₀) (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂)
    (h₀ : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _) :
    ∃ T : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ,
      single(u,(SDM Y),hQ,0,Ω) ≫ T.ω₂ ≫ T.j =
        pullbackToDual hQ (SDM Y) u _ ≫ complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv := by
  refine (exists_single_pullbackToDual hQ u hΩ).elim fun j h => h.elim fun b h => ?_
  refine (coincidenceTriangle_of_lifts_inr hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A φ l₁ l₂ Θ r₁ r₂ h₀
    j b h.1 h.2.1 h.2.2).elim fun T hz => ⟨T, ?_⟩
  exact single_pullback_cancel j _ (pullbackToDual hQ (SDM Y) u _) b
    (complexDualMap w₂ ≫ complexDualMap r₂ ≫ Θ.inv) (T.ω₂ ≫ T.j) h.1 h.2.2 hz

/-- **A coincidence triangle from duals.** Let the theory `E` of `W` be the sum of two complexes, with
lifts of the differentials of `t₁` and `t₂` that on `Q` are the duals of maps `w₁` and `w₂` to `u^* Ω^∨`.
If `G` is dual to the fibre of `w₁ - w₂`, then `G` is the complex of the coincidence locus of `t₁` and
`t₂`. -/
theorem coincidenceTriangle_of_dual {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D}
    (E : RelativePerfectObstructionTheory p hW hD) {E₁ E₂ : D[W]}
    {φ₁ : E₁ ⟶ E.presentation.cotangentObject hW hD} {φ₂ : E₂ ⟶ E.presentation.cotangentObject hW hD}
    (i : E₁ ⊞ E₂ ≅ DerivedCategory.Q.obj E.resolution) (hi : i.hom ≫ E.morphism = biprod.desc φ₁ φ₂)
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
    (l₁ : DualLift hQ hS E.presentation y d g ε₁ d₁ A φ φ₁ w₁)
    (l₂ : DualLift hQ hS E.presentation y d g ε₂ d₂ A φ φ₂ w₂)
    (Θ : G ≅ complexDual Y₀) (r₁ : Y₀ ⟶ Y₁) (r₂ : Y₀ ⟶ Y₂)
    (h₀ : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc w₁ (-w₂)) δ ∈ distTriang _) :
    Nonempty (CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ) := by
  obtain ⟨T, -⟩ := coincidenceTriangle_of_dual_inr hQ hS E i hi y d g u ε₁ ε₂ d₁ d₂ A hΩ φ
    l₁ l₂ Θ r₁ r₂ h₀
  exact ⟨T⟩

end HodgeAtoms.Stack
