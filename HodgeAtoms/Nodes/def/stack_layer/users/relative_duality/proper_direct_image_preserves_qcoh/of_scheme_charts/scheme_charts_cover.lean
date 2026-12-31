module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The étale site of `X` is covered by scheme charts: objects whose algebraic space is
literally the algebraic space of a scheme `T`, with any étale chart map `h_T ⟶ X`. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_charts_cover"]
theorem schemeCharts_coversTop (X : SchPseudofunctor.{u}) :
    ∃ (I : Type (u + 1)) (V : I → AlgebraicSpaceEtaleObject X),
      (etaleTopology X).CoversTop V ∧
        ∀ i, ∃ (T : Scheme.{u}) (t : (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.StrongTrans X)
          (ht : IsRepresentableWith (HoldsViaSome @Etale) t),
          V i = ⟨AlgSpace.ofScheme.obj T, t, ht⟩ := by
  let Q : AlgebraicSpaceEtaleObject X → Prop := fun U =>
    ∃ (T : Scheme.{u}) (t : (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor.StrongTrans X)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t), U = ⟨AlgSpace.ofScheme.obj T, t, ht⟩
  refine ⟨{U : AlgebraicSpaceEtaleObject X // Q U}, Subtype.val, fun W => ?_, fun i => i.2⟩
  obtain ⟨S, a, ha⟩ := W.V.property.exists_etaleAtlas
  have hpre : ∀ i : S.affineCover.I₀,
      MorphismProperty.presheaf @Etale (yoneda.map (S.affineCover.f i) ≫ a) := fun i => by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  let φ : ∀ i : S.affineCover.I₀, AlgSpace.ofScheme.obj (S.affineCover.X i) ⟶ W.V := fun i =>
    ObjectProperty.homMk (yoneda.map (S.affineCover.f i) ≫ a)
  have hφ : ∀ i, IsEtaleSpaceHom (φ i) := fun i =>
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ (hpre i))
  let Y : S.affineCover.I₀ → AlgebraicSpaceEtaleObject X := fun i =>
    ⟨AlgSpace.ofScheme.obj (S.affineCover.X i),
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ i).hom ≫
        (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X) :
          (ofAlgSpace (AlgSpace.ofScheme.obj (S.affineCover.X i))).toSchPseudofunctor ⟶ X),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ i)) W.isEtale⟩
  let g : ∀ i, Y i ⟶ W := fun i => (⟨φ i, Iso.refl _⟩ : EtaleSiteHom (Y i) W)
  have hR : Presieve.ofArrows Y g ∈ (etalePrecoverage X) W := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩
      exact hφ i
    · obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
      exact ⟨Y i, g i, ⟨i⟩, y, hy⟩
  have hQ : ∀ i, Q (Y i) := fun i => ⟨S.affineCover.X i, _, _, rfl⟩
  refine (etaleTopology X).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rintro Z f ⟨Y', h, k, hk, rfl⟩
  obtain ⟨i⟩ := hk
  exact ⟨⟨_, hQ i⟩, ⟨h⟩⟩

end HodgeAtoms.Stack
