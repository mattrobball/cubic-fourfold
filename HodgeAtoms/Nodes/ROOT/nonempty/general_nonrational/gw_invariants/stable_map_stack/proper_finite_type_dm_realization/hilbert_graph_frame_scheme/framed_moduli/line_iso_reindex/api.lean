module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

universe u

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

/-- A line-bundle isomorphism reindexed along `g` sends the pullback of a section `w` to the
pullback of the image of `w`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_reindex_section"]
theorem relativeLineIsomorphismReindex_hom_app (C S : Scheme.{u}) (π : C ⟶ S)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) {T U : Over S} (g : U ⟶ T)
    (e : (Scheme.Modules.pullback (pullback.fst π T.hom)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst π T.hom)).obj M.obj)
    (e' : (Scheme.Modules.pullback (pullback.fst π U.hom)).obj L.obj ≅
      (Scheme.Modules.pullback (pullback.fst π U.hom)).obj M.obj)
    (he : e' = relativeLineIsomorphismReindex C S π L M g e)
    (j : pullback π U.hom ⟶ pullback π T.hom)
    (h₁ : j ≫ pullback.fst π T.hom = pullback.fst π U.hom)
    (h₂ : j ≫ pullback.snd π T.hom = pullback.snd π U.hom ≫ g.left)
    (w : Γ((Scheme.Modules.pullback (pullback.fst π T.hom)).obj L.obj, ⊤)) :
    Scheme.Modules.Hom.app e'.hom ⊤ (cmp(j, pullback.fst π T.hom, h₁, L.obj)
        (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge w)) =
      cmp(j, pullback.fst π T.hom, h₁, M.obj)
        (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge (Scheme.Modules.Hom.app e.hom ⊤ w)) := by
  obtain rfl : j = pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S) (by simp) (by simp [g.w]) := by
    apply pullback.hom_ext
    · rw [h₁]; simp
    · rw [h₂]; simp
  have key : ∀ {A B D : Scheme.{u}} (j : A ⟶ B) (p : B ⟶ D) (q : A ⟶ D) (h : j ≫ p = q)
      (L M : D.Modules) (e : (Scheme.Modules.pullback p).obj L ≅ (Scheme.Modules.pullback p).obj M)
      (w : Γ((Scheme.Modules.pullback p).obj L, ⊤)),
      Scheme.Modules.Hom.app
        (((Scheme.Modules.pullbackComp j p).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L).symm ≪≫
          (Scheme.Modules.pullback j).mapIso e ≪≫
          ((Scheme.Modules.pullbackComp j p).app M ≪≫
            (Scheme.Modules.pullbackCongr h).app M)).hom ⊤
        (cmp(j, p, h, L) (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge w)) =
      cmp(j, p, h, M) (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge
        (Scheme.Modules.Hom.app e.hom ⊤ w)) := by
    intro A B D j p q h L M e w
    have h1 : ((Scheme.Modules.pullbackComp j p).hom.app L ≫
        (Scheme.Modules.pullbackCongr h).hom.app L) ≫
        (((Scheme.Modules.pullbackComp j p).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L).symm ≪≫
          (Scheme.Modules.pullback j).mapIso e ≪≫
          ((Scheme.Modules.pullbackComp j p).app M ≪≫
            (Scheme.Modules.pullbackCongr h).app M)).hom =
        (Scheme.Modules.pullback j).map e.hom ≫ (Scheme.Modules.pullbackComp j p).hom.app M ≫
          (Scheme.Modules.pullbackCongr h).hom.app M := by
      simp
    have h2 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
      (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge w)) h1
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h2
    refine h2.trans (congrArg (cmp(j, p, h, M)) ?_)
    exact Scheme.Hom.pullbackSectionsLE_naturality j _ ⊤ ⊤ j.preimage_top.ge e.hom w
  subst he
  exact key _ _ _ h₁ L.obj M.obj e w

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
