module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glue_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.Sites.BigZariski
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
set_option backward.isDefEq.respectTransparency false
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
an isomorphism with the prescribed pullbacks. It suffices to compare the
restrictions over spectra of rings. -/
theorem bigJFixed_glue_affine {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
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
    (∀ i j (R : CommRingCat.{0}) (f : Spec R ⟶ T i) (g : Spec R ⟶ T j), Etale f → Etale g →
      ∀ α : Cell(schemeStack (Spec R),Q;(schemeStackMap f).vcomp (t i),(schemeStackMap g).vcomp (t j)),
      r i f ≪≫ (etaleModuleTwoIso α hQ DM[Spec R]).app M =
        (etaleModuleTwoIso α hQ DM[Spec R]).app L ≪≫ r j g) →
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
    intro i j W₀ v₀ hv₀ W₁ a₀ b₀
    let H := L.val.linearHom M
    let xi := (L.linearHomObjEquiv M (V i)).symm (φ i).hom
    let xj := (L.linearHomObjEquiv M (V j)).symm (φ j).hom
    have comp {A B C : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor}
        (a : A ⟶ B) (b : B ⟶ C) (x : H.obj.obj (op C)) :
        H.obj.map (a ≫ b).op x = H.obj.map a.op (H.obj.map b.op x) := by
      rw [op_comp, Functor.map_comp]
      rfl
    let S : Sieve W₁ :=
      { arrows := fun _ q => H.obj.map (q ≫ a₀).op xi = H.obj.map (q ≫ b₀).op xj
        downward_closed := by
          intro Z Z' q hq g
          rw [Category.assoc, Category.assoc, comp g (q ≫ a₀), comp g (q ≫ b₀), hq] }
    suffices hs : S ∈ etaleTopology Q.toSchPseudofunctor W₁ by
      have sep : Presieve.IsSeparatedFor H.obj S.arrows :=
        ((isSheaf_iff_isSheaf_of_type _ _).mp H.property).isSeparated S hs
      apply sep.ext
      intro Z q hq
      exact (comp q a₀ xi).symm.trans (hq.trans (comp q b₀ xj))
    apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
    · intro Z q _
      exact HodgeAtoms.Stack.etaleSiteHom_isEtale Q hQ q
    intro pt
    obtain ⟨A, u, hu⟩ := W₁.V.property.exists_etaleAtlas
    obtain ⟨x, hx⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective u hu pt
    let idx := A.affineCover.idx x
    obtain ⟨R, hR⟩ := A.exists_spec_affineCover_X idx
    let U := Spec R
    let ι : U ⟶ A := eqToHom hR.symm ≫ A.affineCover.f idx
    have hi : Etale ι := by unfold ι; infer_instance
    obtain ⟨s, hs⟩ := A.affineCover.covers x
    obtain ⟨z, hz⟩ := (eqToHom hR.symm).surjective s
    let ψ : yoneda.obj U ⟶ W₁.V.obj := yoneda.map ι ≫ u
    have : (MorphismProperty.presheaf (@Etale :
        MorphismProperty Scheme.{0})).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := (@Etale : MorphismProperty Scheme.{0})) (F := yoneda)
    have hψ : MorphismProperty.presheaf @Etale ψ :=
      MorphismProperty.comp_mem (MorphismProperty.presheaf @Etale) (yoneda.map ι) u
        (MorphismProperty.relative_map (P := @Etale) (F := yoneda) hi) hu.etale
    let v : StackInGroupoids.Hom (schemeStack U) Q := (ofPresheafHom ψ).vcomp W₁.v
    have hv := HodgeAtoms.Stack.compositionRepresentableEtale (ofPresheafHom ψ) W₁.v
      (HodgeAtoms.Stack.isRepresentableEtale_of_presheaf ψ hψ) W₁.isEtale
    let W : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,v,hv⟩
    let q : W ⟶ W₁ := ⟨⟨ψ⟩, @Iso.refl _ Pseudofunctor.StrongTrans.homCategory v⟩
    refine ⟨W, q, ?_, schemePoint U z, ?_⟩
    swap
    · change Points.map (yoneda.map ι ≫ u) (schemePoint U z) = pt
      have hι : ι z = x := (congrArg (A.affineCover.f idx) hz).trans hs
      rw [pointsMap_comp, schemePoint_map, hι]
      exact hx
    let a := q ≫ a₀
    let b := q ≫ b₀
    change H.obj.map a.op xi = H.obj.map b.op xj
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
        exact h i j R f g ef eg (a'.symm ≪≫ b'))) u₁ u₂ hu₁ hu₂ a.iso b.iso
    exact (etalePullbackHomToOverHom_restrict hQ a (e i).hom).trans
      ((congrArg (fun ψ => (L.linearHomObjEquiv M W).symm
        (etalePullbackHomToOverHom hQ W ψ)) eq).trans
        (etalePullbackHomToOverHom_restrict hQ b (e j).hom).symm))
  refine ⟨b,fun i => Iso.ext ?_⟩
  apply etalePullbackHomToOverHom_injective hQ (V i)
  exact (etalePullbackHomToOverHom_map hQ (V i) b.hom).trans (hb i)

end HodgeAtoms
