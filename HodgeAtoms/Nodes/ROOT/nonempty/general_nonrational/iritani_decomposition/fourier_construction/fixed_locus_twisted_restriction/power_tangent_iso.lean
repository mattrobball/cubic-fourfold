module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The prescribed tangent projections of a power determine a unique map
from any source, also after pullback to a test stack. -/
theorem bigJFixed_power_tangent_iso (F : Over SC) [Smooth F.hom] (n : ℕ)
    (PF : RelativeDmCotangentPresentation (sm F.hom))
    (LF : RelativeDmCotangentPresentation (sm (schemePower F n).hom))
    (hKF : IsBundleComplex (PF.cotangentObject (dm F.left) bas))
    {Ω0 : D[schemeStack (schemePower F n).left]}
    (φ : Ω0 ≅ LF.cotangentObject (dm (schemePower F n).left) bas)
    {B : StackInGroupoids.{0}} (hB : IsDeligneMumford B) (u : St B ⟶ rep (schemePower F n).left) :
    let epF := fun k : Fin n => (bigJFixed_cotan_cell pr(F,n,k) F.hom (schemePower F n).hom
      (WidePullback.π_arrow _ _)).some
    let KF := PF.cotangentObject (dm F.left) bas
    let pp : Fin n → (D[schemeStack F.left] ⥤ D[schemeStack (schemePower F n).left]) := fun k : Fin n => dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)
    let uF : ∀ k : Fin n, (pp k).obj KF ⟶ LF.cotangentObject (dm (schemePower F n).left) bas := fun k : Fin n =>
      (RelativeDmCotangentDescent (dm F.left) (dm (schemePower F n).left) bas bas
        (sm F.hom) (sm (schemePower F n).hom) (sm pr(F,n,k)) (𝟙 _) (epF k) PF LF).val
    let pu := dmStackDerivedPullback u (dm (schemePower F n).left) hB
    ∀ pT : ∀ k, complexDual Ω0 ⟶ (pp k).obj (complexDual KF),
      (∀ k, pT k ≫ dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) KF =
        complexDualMap (uF k ≫ φ.inv)) →
    ∀ (X : D[B]) (w : ∀ k, X ⟶ pu.obj ((pp k).obj (complexDual KF))),
      ∃! v : X ⟶ pu.obj (complexDual Ω0), ∀ k, v ≫ pu.map (pT k) = w k := by
  intro epF KF pp uF pu pT h1 X w
  have hF : IsIso (biproduct.desc uF) :=
    bigJFixed_cotan_biproduct uF (fun G a => bigJFixed_cotan_power F PF n LF epF (𝟭 _) G a)
  let ν : ∀ k, (pp k).obj (complexDual KF) ≅ complexDual ((pp k).obj KF) := fun k : Fin n => @asIso _ _ _ _
    (dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) KF)
    (bigJFixed_dualPullback_isIso (dm (schemePower F n).left) (dm F.left) (sm pr(F,n,k)) hKF)
  have iT : IsIso (biproduct.lift pT) := by
    have := bigJFixed_dual_map_isIso φ.inv inferInstance
    have := bigJFixed_dual_desc_lift uF hF
    have key : biproduct.lift pT = complexDualMap φ.inv ≫
        (biproduct.lift fun k => complexDualMap (uF k)) ≫
        (biproduct.mapIso fun k => (ν k).symm).hom := by
      refine biproduct.hom_ext _ _ fun k => ?_
      simp only [biproduct.lift_π, Category.assoc, biproduct.mapIso_hom, biproduct.map_π,
        biproduct.lift_π_assoc, Iso.symm_hom]
      apply (cancel_mono (ν k).hom).mp
      rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,← complexDualMap_comp]
      exact h1 k
    rw [key]
    infer_instance
  have : pu.Additive := dmStackDerivedPullback_additive _ _ _
  have := bigJFixed_map_lift_isIso pu pT iT
  let e := asIso (biproduct.lift fun k => pu.map (pT k))
  refine ExistsUnique.intro (biproduct.lift w ≫ e.inv) (fun k => ?_) (fun v hv => ?_)
  · rw [Category.assoc]
    rw [← show e.hom ≫ biproduct.π _ k = pu.map (pT k) from biproduct.lift_π _ _,
      Iso.inv_hom_id_assoc,biproduct.lift_π]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply biproduct.hom_ext
    intro k
    rw [Category.assoc,show e.hom ≫ biproduct.π _ k = pu.map (pT k) from biproduct.lift_π _ _,
      hv,biproduct.lift_π]
end HodgeAtoms
