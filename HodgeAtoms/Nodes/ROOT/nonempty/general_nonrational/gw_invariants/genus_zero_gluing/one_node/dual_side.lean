module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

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

/-- **A lift of a differential given by a dual.** Let `φ₁ : E ⟶ L_{W/D}` be a map, `t : W ⟶ Y` a map to a
scheme with cotangent complex `Ω`, and let `u = t g` on `Q`. The differential of `t` lifts to a map `σ`
into `E`, the pullback of `E` to `Q` is the dual of `X`, and there `σ` is the dual of `w : X ⟶ u^* Ω^∨`. -/
structure DualLift {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D} (P : RelativeDmCotangentPresentation p)
    {t : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    {u : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; g.vcomp t, u))
    (dt : Cell(W, S; t.vcomp y, p.vcomp d)) (A : RelativeDmCotangentPresentation y)
    {Ω : DifferentialStackModules (schemeStack Y)}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {E : D[W]}
    (φ₁ : E ⟶ P.cotangentObject hW hD) {X : D[Q]}
    (w : X ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    where
  /-- The lift. -/
  σ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t Ω) ⟶ E
  /-- The complex on `Q` as a dual. -/
  dual : (dmStackDerivedPullback g hW hQ).obj E ≅ complexDual X
  lift : single(t,(SDM Y),hW,0,Ω) ≫ σ ≫ φ₁ = (dmStackDerivedPullback t (SDM Y) hW).map φ.hom ≫
    (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t d dt A P).val
  restrict : ∀ (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
      (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω)), j.hom = single(u,(SDM Y),hQ,0,Ω) →
    ∀ {E' : D[W]} (m : E ⟶ E'), single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t Ω)) ≫
      (deg(Q,0)).map tri((SDM Y),hW,hQ,t,g,ε,Ω) ≫ (j.inv ≫ pullbackToDual hQ (SDM Y) u _) ≫
        complexDualMap w ≫ dual.inv ≫ (dmStackDerivedPullback g hW hQ).map m =
      (dmStackDerivedPullback g hW hQ).map (σ ≫ m)

/-- A complex dual to `X₁`, with a map `v` from `X₁` to the pullback of the dual of `Ω` along `t` whose
dual lifts the differential of `t`, gives such a lift. -/
theorem exists_dualLift {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} (hQ : IsDeligneMumford Q) {hD : IsAlgebraicStack D}
    (hS : IsAlgebraicStack S) {p : StackInGroupoids.Hom W D} (P : RelativeDmCotangentPresentation p)
    {t : StackInGroupoids.Hom W (schemeStack Y)} (y : StackInGroupoids.Hom (schemeStack Y) S)
    (d : StackInGroupoids.Hom D S) (g : StackInGroupoids.Hom Q W)
    {u : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; g.vcomp t, u))
    (dt : Cell(W, S; t.vcomp y, p.vcomp d)) (A : RelativeDmCotangentPresentation y)
    {Ω : DifferentialStackModules (schemeStack Y)}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) {E : D[W]}
    (φ₁ : E ⟶ P.cotangentObject hW hD) {X₁ : D[W]} (Θ : E ≅ complexDual X₁)
    (v : X₁ ⟶ (dmStackDerivedPullback t (SDM Y) hW).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hΘ : pullbackToDual hW (SDM Y) t _ ≫ complexDualMap v ≫ Θ.inv ≫ φ₁ =
      (dmStackDerivedPullback t (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t d dt A P).val)
    {X : D[Q]} (i : (dmStackDerivedPullback g hW hQ).obj (complexDual X₁) ≅ complexDual X)
    (w : X ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (hw : (dmStackDerivedPullback g hW hQ).map (complexDualMap v) ≫ i.hom =
      dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t,g,ε)).inv.app _) ≫
        complexDualMap w) :
    Nonempty (DualLift hQ hS P y d g ε dt A φ φ₁ w) := by
  let j₁ := @asIso _ _ _ _ single(t,(SDM Y),hW,0,Ω) (singlePullbackIsIsoOfFiniteLocallyFree _ _ _ _ hΩ)
  refine ⟨⟨j₁.inv ≫ pullbackToDual hW (SDM Y) t _ ≫ complexDualMap v ≫ Θ.inv,
    (dmStackDerivedPullback g hW hQ).mapIso Θ ≪≫ i, ?_, fun j hj E' m =>
      dualLift_pullback (SDM Y) hW hQ g t ε j₁ rfl j hj (complexDualMap v) (complexDualMap w) i hw Θ m⟩⟩
  rw [← hΘ]
  change j₁.hom ≫ _ = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Followed by a map `m : E ⟶ E'` over the cotangent complex, the lift given by a dual is a lift to `E'`,
and its pullback to `Q` factors through the module on `Q`. -/
theorem DualLift.exists_lift {Q W D S : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack S} {p : StackInGroupoids.Hom W D} {P : RelativeDmCotangentPresentation p}
    {t : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) S}
    {d : StackInGroupoids.Hom D S} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)} {ε : Cell(Q, schemeStack Y; g.vcomp t, u)}
    {dt : Cell(W, S; t.vcomp y, p.vcomp d)} {A : RelativeDmCotangentPresentation y}
    {Ω : DifferentialStackModules (schemeStack Y)}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS} {E : D[W]}
    {φ₁ : E ⟶ P.cotangentObject hW hD} {X : D[Q]}
    {w : X ⟶ (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))}
    (l : DualLift hQ hS P y d g ε dt A φ φ₁ w)
    (j : (dmStackDerivedPullback u (SDM Y) hQ).obj ((deg(schemeStack Y,0)).obj Ω) ≅
      (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω)) (hj : j.hom = single(u,(SDM Y),hQ,0,Ω))
    {b : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶ complexDual
      ((dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))}
    (hb : b = j.inv ≫ pullbackToDual hQ (SDM Y) u _)
    {E' : D[W]} (m : E ⟶ E')
    (ψ : E' ⟶ P.cotangentObject hW hD) (h : m ≫ ψ = φ₁) :
    ∃ (σ : (deg(W,0)).obj (dmModulePullbackObj (SDM Y) hW t Ω) ⟶ E')
      (ω : (deg(Q,0)).obj (dmModulePullbackObj (SDM Y) hQ u Ω) ⟶
        (dmStackDerivedPullback g hW hQ).obj E'),
      single(t,(SDM Y),hW,0,Ω) ≫ σ ≫ ψ = (dmStackDerivedPullback t (SDM Y) hW).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hW hS hD y p t d dt A P).val ∧
      single(g,hW,hQ,0,(dmModulePullbackObj (SDM Y) hW t Ω)) ≫
        (deg(Q,0)).map tri((SDM Y),hW,hQ,t,g,ε,Ω) ≫ ω = (dmStackDerivedPullback g hW hQ).map σ ∧
      ω = b ≫ complexDualMap w ≫ l.dual.inv ≫ (dmStackDerivedPullback g hW hQ).map m := by
  subst hb
  refine ⟨l.σ ≫ m, _, ?_, l.restrict j hj m, rfl⟩
  rw [Category.assoc, h]
  exact l.lift

end HodgeAtoms.Stack
