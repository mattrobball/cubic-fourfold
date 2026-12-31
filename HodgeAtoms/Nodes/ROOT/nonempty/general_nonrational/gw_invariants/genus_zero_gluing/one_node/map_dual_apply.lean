module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_smooth

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- The recovery equation is invariant under isomorphisms of the original obstruction complex and the differential coefficient. -/
theorem mapDualTransportEquation
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {E E' W Z : C} {T A V N U : D} (i : E ≅ E') (l : E' ≅ W)
    (φ : E ⟶ Z) (ψ : E' ⟶ Z) (hi : i.hom ≫ ψ = φ)
    (j : T ≅ A) (p : T ≅ V) (a : V ⟶ U) (r : U ⟶ L.obj W)
    (d : A ⟶ N) (g : T ⟶ N) (hj : j.hom ≫ d = g) (c : N ⟶ L.obj Z)
    (he : ((j.symm ≪≫ p).hom ≫ a ≫ r ≫ L.map l.inv) ≫ L.map ψ = d ≫ c) :
    p.hom ≫ a ≫ r ≫ L.map ((i ≪≫ l).inv ≫ φ) = g ≫ c := by
  have hi' : (i ≪≫ l).inv ≫ φ = l.inv ≫ ψ := by
    rw [Iso.trans_inv,← hi,Category.assoc,i.inv_hom_id_assoc]
  rw [hi',L.map_comp,← hj,Category.assoc,← he,Iso.trans_hom,Iso.symm_hom]
  simp only [Category.assoc,j.hom_inv_id_assoc]

/-- Two morphisms related by a natural pullback comparison give equal values after restricting a recovery equation to a section. -/
theorem mapDualRecoveredValue
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (L : D ⥤ E) (G : C ⥤ E) (w : F ⋙ L ≅ G)
    {K A : C} {N : D} {Z : E} (φ : K ⟶ A) (u : L.obj N ⟶ Z)
    (x : F.obj K ⟶ N) (y : F.obj A ⟶ N)
    (v : G.obj K ⟶ Z) (z : G.obj A ⟶ Z)
    (hx : x = F.map φ ≫ y)
    (hv : L.map x ≫ u = w.hom.app K ≫ v)
    (hz : L.map y ≫ u = w.hom.app A ≫ z) : v = G.map φ ≫ z := by
  apply (cancel_epi (w.hom.app K)).mp
  rw [← hv,hx,L.map_comp,Category.assoc,hz,← Category.assoc]
  exact congrArg (fun f => f ≫ z) (w.hom.naturality φ) |>.trans (Category.assoc _ _ _)

/-- The obstruction arrow built from a normalized nodal trace has a duality isomorphism recovering the given differential over the whole family of curves. -/
theorem mapDualOnCurve
    {Y : Scheme.{0}} {U M B : StackInGroupoids.{0}} {π : StackInGroupoids.Hom U M}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hπ : IsProperNodalFamily π)
    {p : StackInGroupoids.Hom M B} (P : RelativeDmCotangentPresentation p) (hB : IsAlgebraicStack B)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    {tr : SchemeNodalTraceFamily.{0}} (hnorm : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
    {A N : D[U]} (j : (dmStackDerivedPullback F (SDM Y) hU).obj K ≅ A) (d : A ⟶ N)
    (g : (dmStackDerivedPullback F (SDM Y) hU).obj K ⟶ N) (hj : j.hom ≫ d = g)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶ N) [IsIso c]
    {E : D[M]} (φ : E ⟶ P.cotangentObject hM hB) :
    let traceData := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj traceData.line
    let τ := traceData.trace ≫ (etaleDerivedTensorUnitIso M).inv
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    ∀ [hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (P.cotangentObject hM hB))]
      [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))]
      (i : E ≅ (R*(π,hM,hU)).obj (A ⊗ H)),
      i.hom ≫ universalCotangentMorphismComposite π hU hM A H N (P.cotangentObject hM hB) d c τ = φ →
      ∃ Θ : E ≅ complexDual ((R*(π,hM,hU)).obj V),
        pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
          inv (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) ≫
          (dmStackDerivedPullback π hM hU).map (Θ.inv ≫ φ) = g ≫ inv c := by
  intro traceData H τ V hp hχ i hi
  have hV : IsBundleComplex V := mapDualPulledBundle hU F (complexDual_isBundleComplex hK)
  obtain ⟨T,hT,⟨eT⟩⟩ := hV
  have hv := mapDualProjection π hU hM hc P hB (V := V) ⟨T,hT,⟨eT⟩⟩
  have hb := pullbackToDual_isIso hU (SDM Y) F hK
  let b := asIso (pullbackToDual hU (SDM Y) F K)
  obtain ⟨uc,mc,ud,md,proper,flat,fp,charts⟩ := hπ
  have hd := exists_dual_traceDuality_isIso π hU hM uc mc ud md proper flat fp charts tr hnorm system hc hT eT
  obtain ⟨l,hl⟩ := mapDualTraceRecovery π hU hM (V := V) (H := H) ⟨T,hT,⟨eT⟩⟩
    (j.symm ≪≫ b) d c τ hd
  exact ⟨i ≪≫ l,mapDualTransportEquation (dmStackDerivedPullback π hM hU) i l φ _ hi j b
    (complexDualMap ((adj(π,hM,hU)).counit.app V)) (inv (dualPullback hM hU π ((R*(π,hM,hU)).obj V)))
    d g hj (inv c) hl⟩

end HodgeAtoms.Stack
