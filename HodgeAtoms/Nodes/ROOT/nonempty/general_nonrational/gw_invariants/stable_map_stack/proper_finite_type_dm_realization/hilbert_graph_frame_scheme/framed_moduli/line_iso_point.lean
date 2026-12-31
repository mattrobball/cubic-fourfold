module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

/-- An isomorphism between pullbacks along a composite with an isomorphism `κ` is the pullback along
`κ` of an isomorphism. -/
private theorem exists_iso_of_pullback_iso {X D C : Scheme.{0}} (κ : X ⟶ D) [IsIso κ] (f : D ⟶ C)
    (t : X ⟶ C) (hκ : κ ≫ f = t) (N N' : C.Modules)
    (θ : (Scheme.Modules.pullback t).obj N ≅ (Scheme.Modules.pullback t).obj N') :
    ∃ e : (Scheme.Modules.pullback f).obj N ≅ (Scheme.Modules.pullback f).obj N',
      ∀ w : Γ(N, ⊤), cmp(κ, f, hκ, N')
        (κ.pullbackSectionsLE _ ⊤ ⊤ κ.preimage_top.ge (Scheme.Modules.Hom.app e.hom ⊤
          (f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge w))) =
        Scheme.Modules.Hom.app θ.hom ⊤ (t.pullbackSectionsLE N ⊤ ⊤ t.preimage_top.ge w) := by
  let c : ∀ N : C.Modules, (Scheme.Modules.pullback κ).obj
      ((Scheme.Modules.pullback f).obj N) ≅ (Scheme.Modules.pullback t).obj N :=
    fun N => (Scheme.Modules.pullbackComp κ f).app N ≪≫ (Scheme.Modules.pullbackCongr hκ).app N
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Modules.pullback f).obj N ≅ (Scheme.Modules.pullback f).obj N',
      (Scheme.Modules.pullback κ).map e.hom ≫ (c N').hom = (c N).hom ≫ θ.hom :=
    ⟨(Scheme.Modules.pullback κ).preimageIso (c N ≪≫ θ ≪≫ (c N').symm), by simp⟩
  refine ⟨e, fun w => ?_⟩
  have h5 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (κ.pullbackSectionsLE _ ⊤ ⊤ κ.preimage_top.ge
      (f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge w))) he
  have h6 := Scheme.Hom.pullbackSectionsLE_naturality κ _ ⊤ ⊤ κ.preimage_top.ge e.hom
    (f.pullbackSectionsLE N ⊤ ⊤ f.preimage_top.ge w)
  have h7 := pullback_comparison_section κ f t hκ N w
  exact (congrArg (cmp(κ, f, hκ, N')) h6.symm).trans
    (h5.trans (congrArg (Scheme.Modules.Hom.app θ.hom ⊤) h7))

variable {C M : Scheme.{0}} {π : C ⟶ M} {L A : InvertibleSheaf C} {P : Over M}
  (r : (relativeLineIsomorphismFunctor C M π L A).RepresentableBy P)
  (ψ : (Scheme.Modules.pullback (pullback.fst π P.hom)).obj L.obj ≅
    (Scheme.Modules.pullback (pullback.fst π P.hom)).obj A.obj)
  (hψ : ψ = r.homEquiv (𝟙 P))

include hψ

/-- The isomorphism classified by a point is the universal isomorphism reindexed along it. -/
private theorem homEquiv_eq_reindex {T : Over M} (g : T ⟶ P) :
    r.homEquiv g = relativeLineIsomorphismReindex C M π L A g ψ := by
  subst hψ
  exact (congrArg r.homEquiv (Category.comp_id g)).symm.trans
    ((r.homEquiv_comp g (𝟙 P)).trans (relativeLineIsomorphismFunctor_map C M π L A g _))

/-- The isomorphism classified by a point, on sections, is the universal isomorphism pulled back
along the induced map of base-changed curves. -/
private theorem homEquiv_section {T : Over M} (q : T ⟶ P) {X : Scheme.{0}} {t : X ⟶ C}
    (κ : X ⟶ pullback π T.hom) (hκ₁ : κ ≫ pullback.fst π T.hom = t)
    (l : X ⟶ pullback π P.hom) (hl : l ≫ pullback.fst π P.hom = t)
    (hl₂ : l ≫ pullback.snd π P.hom = (κ ≫ pullback.snd π T.hom) ≫ q.left)
    (e : (Scheme.Modules.pullback (pullback.fst π T.hom)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj) (he : e = r.homEquiv q)
    (w : Γ(L.obj, ⊤)) :
    cmp(κ, pullback.fst π T.hom, hκ₁, A.obj)
      (κ.pullbackSectionsLE _ ⊤ ⊤ κ.preimage_top.ge (Scheme.Modules.Hom.app e.hom ⊤
        ((pullback.fst π T.hom).pullbackSectionsLE L.obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge w))) =
    cmp(l, pullback.fst π P.hom, hl, A.obj)
      (l.pullbackSectionsLE _ ⊤ ⊤ l.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
        ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤
          (Scheme.Hom.preimage_top _).ge w))) := by
  let j : pullback π T.hom ⟶ pullback π P.hom :=
    pullback.lift (pullback.fst π T.hom) (pullback.snd π T.hom ≫ q.left)
      (by rw [Category.assoc, Over.w q, pullback.condition])
  have hj₁ : j ≫ pullback.fst π P.hom = pullback.fst π T.hom := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd π P.hom = pullback.snd π T.hom ≫ q.left := pullback.lift_snd _ _ _
  have hκj : κ ≫ j = l := by
    apply pullback.hom_ext
    · rw [Category.assoc, hj₁, hκ₁, hl]
    · rw [Category.assoc, hj₂, ← Category.assoc, hl₂]
  have h1 := relativeLineIsomorphismReindex_hom_app C M π L A q ψ e
    (he.trans (homEquiv_eq_reindex r ψ hψ q)) j hj₁ hj₂
    ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge w)
  have h2 := pullback_comparison_section j (pullback.fst π P.hom) (pullback.fst π T.hom) hj₁
    L.obj w
  have h3 := (congrArg (Scheme.Modules.Hom.app e.hom ⊤) h2).symm.trans h1
  have h4 := pullback_comparison_assoc κ j (pullback.fst π P.hom) (pullback.fst π T.hom)
    l t hj₁ hκj hl hκ₁ A.obj (Scheme.Modules.Hom.app ψ.hom ⊤
      ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge w))
  exact (congrArg (fun y => cmp(κ, pullback.fst π T.hom, hκ₁, A.obj)
    (κ.pullbackSectionsLE _ ⊤ ⊤ κ.preimage_top.ge y)) h3).trans h4

/-- An isomorphism between the pullbacks of two line bundles to a base-changed curve is the pullback
of the universal one along a point of the scheme of isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_point_exists"]
theorem exists_lineIso_point {X S : Scheme.{0}} (πX : X ⟶ S) (a₁ : S ⟶ M) (t : X ⟶ C)
    (h : IsPullback t πX π a₁)
    (θ : (Scheme.Modules.pullback t).obj L.obj ≅ (Scheme.Modules.pullback t).obj A.obj) :
    ∃ (g : S ⟶ P.left) (_ : g ≫ P.hom = a₁) (m : X ⟶ pullback π P.hom)
      (hm : m ≫ pullback.fst π P.hom = t), IsPullback m πX (pullback.snd π P.hom) g ∧
      ∀ w : Γ(L.obj, ⊤), cmp(m, pullback.fst π P.hom, hm, A.obj)
        (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge w))) =
        Scheme.Modules.Hom.app θ.hom ⊤ (t.pullbackSectionsLE L.obj ⊤ ⊤ t.preimage_top.ge w) := by
  let T : Over M := Over.mk a₁
  let κ : X ≅ pullback π T.hom := h.isoPullback
  have hκ₁ : κ.hom ≫ pullback.fst π T.hom = t := h.isoPullback_hom_fst
  have hκ₂ : κ.hom ≫ pullback.snd π T.hom = πX := h.isoPullback_hom_snd
  obtain ⟨e, he⟩ := exists_iso_of_pullback_iso κ.hom (pullback.fst π T.hom) t hκ₁ L.obj A.obj θ
  let g : T ⟶ P := r.homEquiv.symm e
  have hg : e = r.homEquiv g := (r.homEquiv.apply_symm_apply e).symm
  have hgw : g.left ≫ P.hom = a₁ := Over.w g
  let m : X ⟶ pullback π P.hom :=
    pullback.lift t (πX ≫ g.left) (by rw [Category.assoc, hgw]; exact h.w)
  have hm : m ≫ pullback.fst π P.hom = t := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd π P.hom = πX ≫ g.left := pullback.lift_snd _ _ _
  refine ⟨g.left, hgw, m, hm, ?_, fun w => ?_⟩
  · refine IsPullback.of_right ?_ hm₂ (IsPullback.of_hasPullback π P.hom)
    rw [hm, hgw]
    exact h
  · exact (homEquiv_section r ψ hψ g κ.hom hκ₁ m hm
      (hm₂.trans (congrArg (· ≫ g.left) hκ₂.symm)) e hg w).symm.trans (he w)

/-- A point of the scheme of line-bundle isomorphisms is determined by its image in the base and by
the values of the pulled back isomorphism on sections without common zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_point_unique"]
theorem lineIso_point_unique {X S : Scheme.{0}} (πX : X ⟶ S) (t : X ⟶ C) (g g' : S ⟶ P.left)
    (hg : g ≫ P.hom = g' ≫ P.hom) (m m' : X ⟶ pullback π P.hom)
    (hm : m ≫ pullback.fst π P.hom = t) (hm' : m' ≫ pullback.fst π P.hom = t)
    (h : IsPullback m πX (pullback.snd π P.hom) g)
    (h' : IsPullback m' πX (pullback.snd π P.hom) g')
    {I : Type} (x : I → Γ(L.obj, ⊤)) (hx : ⨆ i, L.obj.nonvanishingLocus (x i) = ⊤)
    (heq : ∀ i, cmp(m, pullback.fst π P.hom, hm, A.obj)
        (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge (x i)))) =
      cmp(m', pullback.fst π P.hom, hm', A.obj)
        (m'.pullbackSectionsLE _ ⊤ ⊤ m'.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge (x i))))) : g = g' := by
  let T : Over M := Over.mk (g ≫ P.hom)
  let G : T ⟶ P := Over.homMk g rfl
  let G' : T ⟶ P := Over.homMk g' hg.symm
  have hX : IsPullback t πX π (g ≫ P.hom) := by
    have h1 := h.paste_horiz (IsPullback.of_hasPullback π P.hom)
    rwa [hm] at h1
  let κ : X ≅ pullback π T.hom := hX.isoPullback
  have hκ₁ : κ.hom ≫ pullback.fst π T.hom = t := hX.isoPullback_hom_fst
  have hκ₂ : κ.hom ≫ pullback.snd π T.hom = πX := hX.isoPullback_hom_snd
  have hinj : Function.Injective (fun y => cmp(κ.hom, pullback.fst π T.hom, hκ₁, A.obj)
      (κ.hom.pullbackSectionsLE ((Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj) ⊤ ⊤
        κ.hom.preimage_top.ge y)) := by
    have i1 : Function.Injective
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hκ₁).hom.app A.obj) ⊤) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    have i2 : Function.Injective (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp κ.hom (pullback.fst π T.hom)).hom.app A.obj) ⊤) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    exact fun y y' hy => (bijective_pullbackSectionsLE_top κ.hom _ _).injective (i2 (i1 hy))
  have hGG : G = G' := by
    apply r.homEquiv.injective
    let e : (Scheme.Modules.pullback (pullback.fst π T.hom)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj := r.homEquiv G
    let e' : (Scheme.Modules.pullback (pullback.fst π T.hom)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj := r.homEquiv G'
    have hee : e = e' := by
      apply Iso.ext
      refine pullback_hom_ext_of_cover L x hx (pullback.fst π T.hom) _ _ fun i => hinj ?_
      exact (homEquiv_section r ψ hψ G κ.hom hκ₁ m hm
          (h.w.trans (congrArg (· ≫ g) hκ₂.symm)) e rfl (x i)).trans
        ((heq i).trans (homEquiv_section r ψ hψ G' κ.hom hκ₁ m' hm'
          (h'.w.trans (congrArg (· ≫ g') hκ₂.symm)) e' rfl (x i)).symm)
    exact hee
  exact congrArg (fun q : T ⟶ P => q.left) hGG

end HodgeAtoms.HilbertGraph
