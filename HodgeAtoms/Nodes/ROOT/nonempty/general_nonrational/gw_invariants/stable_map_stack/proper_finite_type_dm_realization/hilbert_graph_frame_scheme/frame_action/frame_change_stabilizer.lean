module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_gl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.iso_conj

public section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GeneralLinear
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1

variable {R : Type u} [CommRing R] {Y : Over (Spec (.of R))}
  {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}
  {D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol}

/-- A group element fixes a point of the framed moduli scheme exactly when an automorphism of the
stable map carries the frame to the changed frame. -/
theorem frameChange_fixes_iff (F : FrameChangeTransformation Y H hH n d hd pol D)
    (S : Over (Spec (.of R))) (g : S ⟶ (groupScheme R (3 * d + n - 1)).X) (p : S ⟶ D.P) :
    F.act S g p = p ↔ ∃ h : D.pullbackObj S p ⟶ D.pullbackObj S p,
      D.pullbackFrame S p ≪≫ markedTransport pol S _ _ h =
        (F.glAut S g).symm ≪≫ D.pullbackFrame S p := by
  constructor
  · intro h
    exact frameChange_pullbackFrame F S g p p h.symm
  · intro h
    exact (framedModuli_existsUnique D S (D.pullbackObj S p) (D.pullback_stable S p)
      (fun K _ _ s => D.pullback_degree S p K s) _).unique
        (frameChange_pullbackFrame F S g p _ rfl) h

/-- The stabilizer of a point of the framed moduli scheme is the image of the automorphism group of
the stable map, acting on the frame by transport of the polarized direct image. -/
theorem frameChange_stabilizer (F : FrameChangeTransformation Y H hH n d hd pol D)
    (S : Over (Spec (.of R))) (p : S ⟶ D.P) :
    ∃ ρ : Aut (D.pullbackObj S p) →* (S ⟶ (groupScheme R (3 * d + n - 1)).X),
      Function.Injective ρ ∧
      (∀ a : Aut (D.pullbackObj S p), F.glAut S (ρ a) = D.pullbackFrame S p ≪≫
        markedTransport pol S _ _ a.asIso.hom ≪≫ (D.pullbackFrame S p).symm) ∧
      ∀ g : S ⟶ (groupScheme R (3 * d + n - 1)).X,
        F.act S g p = p ↔ g ∈ MonoidHom.range ρ := by
  obtain ⟨hmul, -, huniq⟩ := glPoint_freeMatrixHom_action R (3 * d + n - 1)
  have glmul : ∀ g g' : S ⟶ (groupScheme R (3 * d + n - 1)).X,
      F.glAut S (g * g') = F.glAut S g' ≪≫ F.glAut S g := by
    intro g g'
    refine Iso.ext ((F.glAut_matrix S (g * g')).trans ((hmul S g g').trans ?_))
    exact ((congrArg (fun k => k ≫ _) (F.glAut_matrix S g')).trans
      (congrArg (fun k => _ ≫ k) (F.glAut_matrix S g))).symm
  have glex : ∀ α, ∃ g : S ⟶ (groupScheme R (3 * d + n - 1)).X, F.glAut S g = α := by
    intro α
    obtain ⟨g, hg, -⟩ := huniq S α
    exact ⟨g, Iso.ext ((F.glAut_matrix S g).trans hg)⟩
  have glinj : Function.Injective (F.glAut S) := by
    intro g g' h
    obtain ⟨e, he, hu⟩ := huniq S (F.glAut S g)
    exact (hu g (F.glAut_matrix S g).symm).trans
      (hu g' ((F.glAut_matrix S g').symm.trans (congrArg Iso.hom h.symm))).symm
  choose pt hpt using glex
  let ρ : Aut (D.pullbackObj S p) →* (S ⟶ (groupScheme R (3 * d + n - 1)).X) :=
    MonoidHom.mk' (fun a => pt (D.pullbackFrame S p ≪≫
      markedTransport pol S _ _ a.asIso.hom ≪≫ (D.pullbackFrame S p).symm)) (by
        intro a b
        apply glinj
        rw [glmul, hpt, hpt, hpt]
        have h : (a * b).asIso.hom = b.asIso.hom ≫ a.asIso.hom := rfl
        rw [h, markedTransport_comp]
        exact iso_conj_trans _ _ _)
  have hρ : ∀ a : Aut (D.pullbackObj S p), F.glAut S (ρ a) = D.pullbackFrame S p ≪≫
        markedTransport pol S _ _ a.asIso.hom ≪≫ (D.pullbackFrame S p).symm := fun a => hpt _
  refine ⟨ρ, ?_, hρ, ?_⟩
  · intro a b hab
    have h1 := (hρ a).symm.trans ((congrArg (F.glAut S) hab).trans (hρ b))
    have h2 : D.pullbackFrame S p ≪≫ markedTransport pol S _ _ a.asIso.hom =
        D.pullbackFrame S p ≪≫ markedTransport pol S _ _ b.asIso.hom :=
      iso_trans_eq_of_conj_eq h1
    have h4 := framedModuli_hom_ext D S _ (D.pullback_stable S p)
      (fun K _ _ s => D.pullback_degree S p K s) p _ _ h2
    exact Aut.ext (Iso.ext h4)
  · intro g
    rw [frameChange_fixes_iff]
    constructor
    · rintro ⟨h, hh⟩
      let i : D.pullbackObj S p ≅ D.pullbackObj S p :=
        ⟨Groupoid.inv h, h, Groupoid.inv_comp h, Groupoid.comp_inv h⟩
      refine ⟨Aut.of i, glinj ?_⟩
      rw [hρ]
      have h5 : markedTransport pol S _ _ h ≪≫ markedTransport pol S _ _ (Groupoid.inv h) =
          Iso.refl _ := by
        rw [← markedTransport_comp, Groupoid.comp_inv, markedTransport_id]
      exact iso_conj_eq_of_frame_change hh h5
    · rintro ⟨a, rfl⟩
      refine ⟨a.asIso.inv, ?_⟩
      have h5 : markedTransport pol S _ _ a.asIso.hom ≪≫ markedTransport pol S _ _ a.asIso.inv =
          Iso.refl _ := by
        rw [← markedTransport_comp, Iso.hom_inv_id, markedTransport_id]
      exact iso_frame_change_of_conj_eq (hρ a) h5

end HodgeAtoms.Stack
