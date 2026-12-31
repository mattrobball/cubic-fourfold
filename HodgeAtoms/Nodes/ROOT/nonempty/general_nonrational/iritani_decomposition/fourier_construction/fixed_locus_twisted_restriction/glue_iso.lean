module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Compatible module isomorphisms on a scheme étale cover descend to
an isomorphism having exactly the prescribed pullbacks. -/
theorem bigJFixed_glue_iso {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (L M : Mod[Q]) {I : Type*} (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (e : ∀ i, (P(E[t i,hQ,DM[T i]])).obj L ≅ (P(E[t i,hQ,DM[T i]])).obj M) :
    let r := fun i {U : Scheme.{0}} (f : U ⟶ T i) =>
      let u : StackInGroupoids.Hom (schemeStack U) (schemeStack (T i)) := HodgeAtoms.schemeStackMap f
      let c := etaleModuleCompIso (t i) u hQ DM[T i] DM[U]
      c.app L ≪≫ (P(E[u,DM[T i],DM[U]])).mapIso (e i) ≪≫ (c.app M).symm
    (∀ i j (U : Scheme.{0}) (f : U ⟶ T i) (g : U ⟶ T j), Etale f → Etale g →
      ∀ α : Cell(schemeStack U,Q;(schemeStackMap f).vcomp (t i),(schemeStackMap g).vcomp (t j)),
      r i f ≪≫ (etaleModuleTwoIso α hQ DM[U]).app M =
        (etaleModuleTwoIso α hQ DM[U]).app L ≪≫ r j g) →
    ∃ E : L ≅ M, ∀ i, (P(E[t i,hQ,DM[T i]])).mapIso E = e i := by
  intro r h
  let V : I → AlgebraicSpaceEtaleObject Q.toSchPseudofunctor :=
    fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩
  let φ : ∀ i, L.over (V i) ≅ M.over (V i) := fun i =>
    { hom := etalePullbackHomToOverHom hQ (V i) (e i).hom
      inv := etalePullbackHomToOverHom hQ (V i) (e i).inv
      hom_inv_id := (etalePullbackHomToOverHom_comp hQ (V i) (e i).hom (e i).inv).symm.trans
        ((congrArg (etalePullbackHomToOverHom hQ (V i)) (e i).hom_inv_id).trans
          (etalePullbackHomToOverHom_id hQ (V i) L))
      inv_hom_id := (etalePullbackHomToOverHom_comp hQ (V i) (e i).inv (e i).hom).symm.trans
        ((congrArg (etalePullbackHomToOverHom hQ (V i)) (e i).inv_hom_id).trans
          (etalePullbackHomToOverHom_id hQ (V i) M)) }
  obtain ⟨b,hb⟩ := bigJFixed_glueOver hQ L M V hcov φ (by
    intro i j U v hv W a b
    let f : U ⟶ T i := yoneda.preimage a.φ.hom
    let g : U ⟶ T j := yoneda.preimage b.φ.hom
    have hf : yoneda.map f = a.φ.hom := yoneda.map_preimage a.φ.hom
    have hg : yoneda.map g = b.φ.hom := yoneda.map_preimage b.φ.hom
    have ef : Etale f := by
      apply (MorphismProperty.relative_map_iff (P := @Etale) (F := yoneda)).mp
      rw [hf]
      exact presheafEtale_of_isEtaleSpaceHom_ofScheme a.φ (Stack.etaleSiteHom_isEtale Q hQ a)
    have eg : Etale g := by
      apply (MorphismProperty.relative_map_iff (P := @Etale) (F := yoneda)).mp
      rw [hg]
      exact presheafEtale_of_isEtaleSpaceHom_ofScheme b.φ (Stack.etaleSiteHom_isEtale Q hQ b)
    let u₁ : StackInGroupoids.Hom (schemeStack U) (schemeStack (T i)) := Pseudofunctor.ofPresheafMap a.φ.hom
    let u₂ : StackInGroupoids.Hom (schemeStack U) (schemeStack (T j)) := Pseudofunctor.ofPresheafMap b.φ.hom
    have hu₁ : u₁ = schemeStackMap f := by rw [HodgeAtoms.schemeStackMap_def, hf]
    have hu₂ : u₂ = schemeStackMap g := by rw [HodgeAtoms.schemeStackMap_def, hg]
    have eq := (fun (p : StackInGroupoids.Hom (schemeStack U) (schemeStack (T i)))
        (q : StackInGroupoids.Hom (schemeStack U) (schemeStack (T j)))
        (hp : p = schemeStackMap f) (hq : q = schemeStackMap g)
        (a' : Cell(schemeStack U,Q;v,p.vcomp (t i))) (b' : Cell(schemeStack U,Q;v,q.vcomp (t j))) =>
      bigJFixed_overlapTransport hQ L M (t i) (t j) (e i) (e j) v p q a' b' (by
        subst p q
        exact h i j U f g ef eg (a'.symm ≪≫ b'))) u₁ u₂ hu₁ hu₂ a.iso b.iso
    exact (etalePullbackHomToOverHom_restrict hQ a (e i).hom).trans
      ((congrArg (fun ψ => (L.linearHomObjEquiv M W).symm
        (etalePullbackHomToOverHom hQ W ψ)) eq).trans
        (etalePullbackHomToOverHom_restrict hQ b (e j).hom).symm))
  refine ⟨b,fun i => Iso.ext ?_⟩
  apply etalePullbackHomToOverHom_injective hQ (V i)
  exact (etalePullbackHomToOverHom_map hQ (V i) b.hom).trans (hb i)

end HodgeAtoms
