module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Topology TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Pullback along an identity reflects isomorphisms of sheaves of modules. -/
@[blueprint "scheme_modules_pullback_id_reflects_isIso"]
theorem isIso_of_pullback_id_map_isIso {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hφ : IsIso ((Scheme.Modules.pullback (𝟙 X)).map φ)) : IsIso φ := by
  have hnat := (Scheme.Modules.pullbackId X).hom.naturality φ
  have hφeq : φ = (Scheme.Modules.pullbackId X).inv.app M ≫
        (Scheme.Modules.pullback (𝟙 X)).map φ ≫ (Scheme.Modules.pullbackId X).hom.app N := by
    calc φ = (Scheme.Modules.pullbackId X).inv.app M ≫
          (Scheme.Modules.pullbackId X).hom.app M ≫ φ := by
          simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = (Scheme.Modules.pullbackId X).inv.app M ≫
            (Scheme.Modules.pullback (𝟙 X)).map φ ≫
            (Scheme.Modules.pullbackId X).hom.app N := by
        rw [show (Scheme.Modules.pullbackId X).hom.app M ≫ φ =
          (Scheme.Modules.pullback (𝟙 X)).map φ ≫ (Scheme.Modules.pullbackId X).hom.app N from by
          simpa using hnat.symm]
  rw [hφeq]
  haveI := hφ
  infer_instance

/-- The conormal square map for an open immersion over the identity is an isomorphism: near the
retained open and closed component the two defining ideals agree. -/
@[blueprint "conormal_square_map_isIso_open_immersion"]
theorem conormalSquareMap_isIso_of_openImmersion {U U' T : Scheme.{u}} {a : U' ⟶ U}
    {i : U ⟶ T} {i' : U' ⟶ T} [IsOpenImmersion a] [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ 𝟙 T = a ≫ i) : IsIso (Stack.conormalSquareMap comm) := by
  classical
  set V0 : U.Opens := a.opensRange with hV0
  have hclosed : IsClosed (i '' (V0ᶜ : Set U)) :=
    (IsClosedImmersion.isClosedEmbedding i).isClosed_iff_image_isClosed.mp
      a.opensRange.isOpen.isClosed_compl
  set W : T.Opens := ⟨(i '' (V0ᶜ : Set U))ᶜ, hclosed.isOpen_compl⟩ with hWdef
  have hmemW : ∀ x : U, i x ∈ W ↔ x ∈ V0 := by
    intro x
    constructor
    · intro hx
      by_contra hx0
      exact hx ⟨x, hx0, rfl⟩
    · intro hx himg
      obtain ⟨y, hy, hyx⟩ := himg
      have hyx' : y = x := Scheme.Hom.injective i hyx
      exact hy (hyx' ▸ hx)
  have hi'apply : ∀ x : U', i' x = i (a x) := by
    intro x
    have h := congrArg (fun f : U' ⟶ T => f x) comm
    simpa using h
  have hci : i' = a ≫ i := by
    rw [← comm, Category.comp_id]
  have hrangei' : Set.range (⇑i') ⊆ Set.range (⇑W.ι) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨i' x, ?_⟩, rfl⟩
    rw [hi'apply]
    exact (hmemW (a x)).mpr ⟨x, rfl⟩
  set iW : U' ⟶ W := IsOpenImmersion.lift W.ι i' hrangei' with hiWdef
  have hiWw : iW ≫ W.ι = i' := IsOpenImmersion.lift_fac W.ι i' _
  haveI : IsClosedImmersion iW := {
    isClosedEmbedding := by
      have h := i'.isClosedEmbedding
      rw [← hiWw] at h
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp] at h
      refine .of_continuous_injective_isClosedMap (Scheme.Hom.continuous iW)
        h.injective.of_comp ?_
      intro Z hZ
      have hclosedT : IsClosed (i' '' Z) := by
        have h2 : IsClosed ((⇑(iW ≫ W.ι)) '' Z) := h.isClosedMap Z hZ
        simpa [← hiWw] using h2
      have heq : (⇑iW) '' Z = (⇑W.ι) ⁻¹' (i' '' Z) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by rw [← Scheme.Hom.comp_apply, hiWw]⟩
        · rintro ⟨z, hz, hz2⟩
          refine ⟨z, hz, Scheme.Hom.injective W.ι ?_⟩
          rw [← hz2, ← Scheme.Hom.comp_apply, hiWw]
      rw [heq]
      exact hclosedT.preimage (Scheme.Hom.continuous W.ι)
    stalkMap_surjective := fun x => by
      have h := i'.stalkMap_surjective x
      rw [← hiWw, Scheme.Hom.stalkMap_comp] at h
      exact Function.Surjective.of_comp h }
  have sq1 : IsPullback iW a W.ι i := by
    have hcomm1 : iW ≫ W.ι = a ≫ i := by
      rw [hiWw, ← comm, Category.comp_id]
    have hex : ∀ (s : PullbackCone W.ι i), ∃! γ : s.pt ⟶ U', γ ≫ a = s.snd ∧
        γ ≫ iW = s.fst := by
      intro s
      have hrange : Set.range (⇑s.snd) ⊆ Set.range (⇑a) := by
        rintro _ ⟨x, rfl⟩
        have hx : i (s.snd x) = W.ι (s.fst x) := by
          have h := congrArg (fun f : s.pt ⟶ T => f x) s.condition
          simpa using h.symm
        have hmem : s.snd x ∈ V0 := (hmemW _).mp (by rw [hx]; exact (s.fst x).2)
        exact hmem
      refine ⟨IsOpenImmersion.lift a s.snd hrange,
        ⟨IsOpenImmersion.lift_fac a s.snd _, by
          apply (cancel_mono W.ι).mp
          rw [Category.assoc, hiWw, hci, ← Category.assoc, IsOpenImmersion.lift_fac,
            s.condition]⟩, ?_⟩
      rintro γ ⟨hγ1, -⟩
      exact (cancel_mono a).mp (hγ1.trans (IsOpenImmersion.lift_fac a s.snd _).symm)
    exact ⟨⟨hcomm1⟩, ⟨PullbackCone.IsLimit.mk hcomm1 (fun s => (hex s).choose)
      (fun s => (hex s).choose_spec.1.2) (fun s => (hex s).choose_spec.1.1)
      (fun s m h1 h2 => (hex s).choose_spec.2 m ⟨h2, h1⟩)⟩⟩
  have comm2 : iW ≫ W.ι = 𝟙 U' ≫ i' := by
    rw [hiWw, Category.id_comp]
  have sq2 : IsPullback iW (𝟙 U') W.ι i' :=
    IsOpenImmersion.isPullback_lift_id i' W.ι hrangei'
  haveI : IsIso (Stack.conormalCartesianMap sq1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq1
  haveI : IsIso (Stack.conormalCartesianMap sq2) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq2
  have hCS1 : IsIso (Stack.conormalSquareMap sq1.w) := by
    rw [← Stack.conormalCartesianMap_eq_conormalSquareMap sq1]
    infer_instance
  haveI hCS2 : IsIso (Stack.conormalSquareMap comm2) := by
    show IsIso (Stack.conormalSquareMap sq2.w)
    rw [← Stack.conormalCartesianMap_eq_conormalSquareMap sq2]
    infer_instance
  have comm12 : iW ≫ (W.ι ≫ 𝟙 T) = (𝟙 U' ≫ a) ≫ i := by
    rw [Category.comp_id, Category.id_comp, hiWw, ← comm, Category.comp_id]
  have hCS12 : IsIso (Stack.conormalSquareMap comm12) := by
    have hcong := conormalSquareMap_congr comm12 sq1.w (Category.comp_id W.ι)
      (Category.id_comp a)
    rw [hcong]
    exact IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) hCS1
  have hpaste := conormalSquareMap_pasting comm comm2 comm12
  haveI : IsIso ((Scheme.Modules.pullback (𝟙 U')).map (Stack.conormalSquareMap comm) ≫
      Stack.conormalSquareMap comm2) := by
    rw [hpaste]
    exact IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) hCS12
  haveI : IsIso ((Scheme.Modules.pullback (𝟙 U')).map (Stack.conormalSquareMap comm)) :=
    IsIso.of_isIso_comp_right _ (Stack.conormalSquareMap comm2)
  exact isIso_of_pullback_id_map_isIso _ inferInstance

/-- The conormal square map for an open immersion along an isomorphism of ambient schemes is an
isomorphism. -/
@[blueprint "conormal_square_map_isIso_open_immersion_of_isIso"]
theorem conormalSquareMap_isIso_of_openImmersion_of_isIso {U U' T T' : Scheme.{u}}
    {a : U' ⟶ U} {i : U ⟶ T} {i' : U' ⟶ T'} {q : T' ⟶ T} [IsOpenImmersion a]
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsIso q]
    (comm : i' ≫ q = a ≫ i) : IsIso (Stack.conormalSquareMap comm) := by
  classical
  have comm1 : (i' ≫ q) ≫ 𝟙 T = a ≫ i := by
    rw [Category.comp_id]
    exact comm
  have hCS1 : IsIso (Stack.conormalSquareMap comm1) :=
    conormalSquareMap_isIso_of_openImmersion comm1
  have commB : (i' ≫ q) ≫ inv q = 𝟙 U' ≫ i' := by
    rw [Category.id_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have sqB : IsPullback (i' ≫ q) (𝟙 U') (inv q) i' := by
    refine ⟨⟨commB⟩, ⟨PullbackCone.IsLimit.mk commB (fun s => s.snd)
      (fun s => ?_) (fun s => Category.comp_id _) (fun s m h1 h2 => ?_)⟩⟩
    · apply (cancel_mono (inv q)).mp
      rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      exact s.condition.symm
    · exact (cancel_mono (𝟙 U')).mp (by simpa using h2)
  haveI : IsIso (Stack.conormalCartesianMap sqB) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sqB
  haveI hCSB : IsIso (Stack.conormalSquareMap commB) := by
    show IsIso (Stack.conormalSquareMap sqB.w)
    rw [← Stack.conormalCartesianMap_eq_conormalSquareMap sqB]
    infer_instance
  have comm12 : (i' ≫ q) ≫ (inv q ≫ q) = (𝟙 U' ≫ a) ≫ i := by
    rw [IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    exact comm
  have hCS12 : IsIso (Stack.conormalSquareMap comm12) := by
    have hcong := conormalSquareMap_congr comm12 comm1 (IsIso.inv_hom_id q)
      (Category.id_comp a)
    rw [hcong]
    exact IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) hCS1
  have hpaste := conormalSquareMap_pasting comm commB comm12
  haveI : IsIso ((Scheme.Modules.pullback (𝟙 U')).map (Stack.conormalSquareMap comm) ≫
      Stack.conormalSquareMap commB) := by
    rw [hpaste]
    exact IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) hCS12
  haveI : IsIso ((Scheme.Modules.pullback (𝟙 U')).map (Stack.conormalSquareMap comm)) :=
    IsIso.of_isIso_comp_right _ (Stack.conormalSquareMap commB)
  exact isIso_of_pullback_id_map_isIso _ inferInstance

end HodgeAtoms
